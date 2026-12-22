#pragma once
#include "duckdb/common/vector/flat_vector.hpp"
#include "duckdb/common/vector/unified_vector_format.hpp"
#include "duckdb/execution/physical_operator.hpp"
#include "duckdb/storage/buffer_manager.hpp"
#include <atomic>
#include <mutex>

namespace summon_duckdb {
struct DenseRange {
    idx_t low = 0, high = 0;
    bool enabled = false;
    idx_t file_scan = DConstants::INVALID_INDEX, file_key = 0, file_value = 0;
};

// Lean supplies an inclusive key domain. Keep a single shared table, including
// one extra slot for the NULL key. Pages are allocated only on first touch.
// Each writer holds at most one page lock, even across unordered input.
class DenseDecimalSum final : public PhysicalOperator {
    // Keep each page inside one standard buffer block. No page contains
    // pointers. An unpinned block can be evicted and reloaded at any address.
    static constexpr idx_t SIZE = 16000;
    static constexpr idx_t BUDGET = idx_t(1) << 30;
    struct Page {
        uint64_t present[SIZE / 64], nonnull[SIZE / 64];
        // DECIMAL(15,2) times at most 2^64 input rows fits signed 128 bits.
        hugeint_t sums[SIZE];
    };
    struct Partition {
        std::mutex lock;
        shared_ptr<BlockHandle> block;
    };
    struct State final : GlobalSinkState {
        BufferManager &manager;
        unique_ptr<Partition[]> parts;
        State(ClientContext &ctx, idx_t count)
            : manager(BufferManager::GetBufferManager(ctx)),
              parts(new Partition[count]) {}
    };
    struct Source final : GlobalSourceState {
        std::atomic<idx_t> next {0};
        idx_t pages;
        explicit Source(idx_t count) : pages(count) {}
        idx_t MaxThreads() override { return (pages + 15) / 16; }
    };
    struct Local final : LocalSourceState {
        idx_t page = 0, offset = SIZE;
    };
    idx_t low, null_slot, pages, key_col, value_col;

public:
    static bool fits(ClientContext &ctx, DenseRange range) {
        if (!range.enabled || range.high < range.low || range.high > INT64_MAX) return false;
        auto &manager = BufferManager::GetBufferManager(ctx);
        auto count = (range.high - range.low + 2 + SIZE - 1) / SIZE;
        auto limit = std::min(BUDGET, manager.GetOperatorMemoryLimit());
        return sizeof(Page) <= manager.GetBlockSize() &&
               count <= limit / (manager.GetBlockAllocSize() + sizeof(Partition));
    }
    DenseDecimalSum(PhysicalPlan &plan, const vector<LogicalType> &types, idx_t rows, DenseRange range,
                    idx_t key, idx_t value)
        : PhysicalOperator(plan, PhysicalOperatorType::EXTENSION, types, rows),
          low(range.low), null_slot(range.high - low + 1), pages((null_slot + SIZE) / SIZE),
          key_col(key), value_col(value) {}
    string GetName() const override { return "DENSE_DECIMAL_SUM"; }
    bool IsSource() const override { return true; }
    bool IsSink() const override { return true; }
    bool ParallelSink() const override { return true; }
    bool ParallelSource() const override { return true; }
    OrderPreservationType SourceOrder() const override { return OrderPreservationType::NO_ORDER; }
    unique_ptr<GlobalSinkState> GetGlobalSinkState(ClientContext &ctx) const override {
        return make_uniq<State>(ctx, pages);
    }
    unique_ptr<GlobalSourceState> GetGlobalSourceState(ClientContext &) const override {
        return make_uniq<Source>(pages);
    }
    unique_ptr<LocalSourceState> GetLocalSourceState(ExecutionContext &, GlobalSourceState &) const override {
        return make_uniq<Local>();
    }
    SinkResultType Sink(ExecutionContext &, DataChunk &in, OperatorSinkInput &input) const override {
        auto &s = input.global_state.Cast<State>();
        UnifiedVectorFormat keys, values;
        in.data[key_col].ToUnifiedFormat(keys);
        in.data[value_col].ToUnifiedFormat(values);
        auto key = keys.GetData<int64_t>();
        auto val = values.GetData<int64_t>();
        std::unique_lock<std::mutex> guard;
        BufferHandle pin;
        Page *page = nullptr;
        idx_t held = pages;
        for (idx_t i = 0; i < in.size(); ++i) {
            auto k = keys.sel->get_index(i);
            idx_t slot = null_slot;
            if (keys.validity.RowIsValid(k)) {
                slot = uint64_t(key[k]) - low;
                if (slot >= null_slot) throw InvalidInputException("dense SUM key outside supplied bounds");
            }
            if (slot / SIZE != held) {
                if (guard.owns_lock()) {
                    pin.Destroy();
                    guard.unlock();
                }
                held = slot / SIZE;
                auto &part = s.parts[held];
                guard = std::unique_lock<std::mutex>(part.lock);
                if (!part.block) {
                    // can_destroy=false preserves data on eviction via DuckDB's
                    // temporary storage instead of discarding an unpinned page.
                    pin = s.manager.Allocate(MemoryTag::HASH_TABLE, s.manager.GetBlockSize(), false);
                    part.block = pin.GetBlockHandle();
                    page = new (pin.GetDataMutable()) Page();
                } else {
                    pin = s.manager.Pin(part.block);
                    page = reinterpret_cast<Page *>(pin.GetDataMutable());
                }
            }
            auto pos = slot % SIZE;
            auto mask = uint64_t(1) << (pos % 64);
            page->present[pos / 64] |= mask;
            auto j = values.sel->get_index(i);
            if (values.validity.RowIsValid(j)) {
                page->nonnull[pos / 64] |= mask;
                page->sums[pos] += hugeint_t(val[j]);
            }
        }
        return SinkResultType::NEED_MORE_INPUT;
    }
    SinkCombineResultType Combine(ExecutionContext &, OperatorSinkCombineInput &) const override {
        return SinkCombineResultType::FINISHED;
    }
    SourceResultType GetDataInternal(ExecutionContext &, DataChunk &out, OperatorSourceInput &input) const override {
        auto &source = input.global_state.Cast<Source>();
        auto &local = input.local_state.Cast<Local>();
        auto &s = sink_state->Cast<State>();
        auto keys = FlatVector::GetDataMutable<int64_t>(out.data[0]);
        auto values = FlatVector::GetDataMutable<hugeint_t>(out.data[1]);
        idx_t n = 0;
        BufferHandle pin;
        while (n < out.GetCapacity()) {
            if (local.offset == SIZE) {
                if (pin.IsValid()) pin.Destroy();
                local.page = source.next.fetch_add(1, std::memory_order_relaxed);
                if (local.page >= pages) break;
                if (!s.parts[local.page].block) continue;
                local.offset = 0;
            }
            if (!pin.IsValid()) pin = s.manager.Pin(s.parts[local.page].block);
            auto &page = *reinterpret_cast<const Page *>(pin.Ptr());
            auto pos = local.offset++;
            auto mask = uint64_t(1) << (pos % 64);
            if (!(page.present[pos / 64] & mask)) continue;
            auto slot = local.page * SIZE + pos;
            if (slot == null_slot) FlatVector::ValidityMutable(out.data[0]).SetInvalid(n);
            else keys[n] = int64_t(low + slot);
            if (!(page.nonnull[pos / 64] & mask))
                FlatVector::ValidityMutable(out.data[1]).SetInvalid(n);
            else values[n] = page.sums[pos];
            ++n;
        }
        out.SetChildCardinality(n);
        return n ? SourceResultType::HAVE_MORE_OUTPUT : SourceResultType::FINISHED;
    }
};
} // namespace summon_duckdb
