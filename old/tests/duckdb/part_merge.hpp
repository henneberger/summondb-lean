// One worker owns three aligned file cursors. The dimension is unique
// on key, the bridge on (key, subkey). Only the fact may repeat a pair.
class AlignedMerge final : public PhysicalOperator {
public:
    using Readers = vector<vector<PhysicalTableScan *>>;
private:
    Readers scans;
    Expr predicate;
    struct Global final : GlobalSourceState {
        std::atomic<idx_t> next{0};
        idx_t count;
        explicit Global(idx_t n) : count(n) {}
        idx_t MaxThreads() override { return count; }
    };
    struct Cursor {
        PhysicalTableScan *scan = nullptr;
        unique_ptr<GlobalSourceState> global;
        unique_ptr<LocalSourceState> local;
        DataChunk batch;
        idx_t pos = 0;
        bool done = false;
        const int64_t *key = nullptr, *sub = nullptr;
        const int64_t *payload[4]{};
        bool valid = false;
        // Skip whole runs rejected by the dimension filter.
        void seek(int64_t target) {
            auto end = key + batch.size();
            pos = std::lower_bound(key + pos + 1, end, target) - key;
        }
        void open(ExecutionContext &ctx, PhysicalTableScan *reader) {
            batch.Reset();
            local.reset();
            scan = reader;
            global = scan->GetGlobalSourceState(ctx.client);
            local = scan->GetLocalSourceState(ctx, *global);
            pos = 0;
            done = false;
        }
        SourceResultType refill(ExecutionContext &ctx, InterruptState &interrupt, ExpressionExecutor *filter) {
            while (!done) {
                batch.Reset();
                OperatorSourceInput subinput{*global, *local, interrupt};
                auto result = scan->GetDataInternal(ctx, batch, subinput);
                if (result == SourceResultType::BLOCKED) return result;
                done = result == SourceResultType::FINISHED;
                if (!batch.size()) continue;
                if (filter) {
                    SelectionVector sel(batch.size());
                    auto n = filter->SelectExpression(batch, sel);
                    if (!n) continue;
                    batch.Slice(sel, n);
                }
                batch.Flatten();
                pos = 0;
                key = FlatVector::GetData<int64_t>(batch.data[0]);
                if (!filter) {
                    sub = FlatVector::GetData<int64_t>(batch.data[1]);
                    valid = true;
                    for (idx_t col = 2; col < batch.ColumnCount(); ++col) {
                        auto &v = batch.data[col];
                        valid &= FlatVector::Validity(v).CannotHaveNull();
                        payload[col-2] = FlatVector::GetData<int64_t>(v);
                    }
                }
                return SourceResultType::HAVE_MORE_OUTPUT;
            }
            return SourceResultType::FINISHED;
        }
    };
    struct Local final : LocalSourceState {
        Cursor readers[3];
        ExpressionExecutor filter;
        bool active = false;
        Local(ExecutionContext &ctx, const Readers &scans, const Expression &pred) : filter(ctx.client, pred) {
            for (idx_t i = 0; i < 3; ++i)
                readers[i].batch.Initialize(Allocator::Get(ctx.client), scans[i].front()->GetTypes());
        }
    };
public:
    AlignedMerge(PhysicalPlan &plan, Types types, idx_t rows, Readers readers, Expr pred)
        : PhysicalOperator(plan, PhysicalOperatorType::EXTENSION, std::move(types), rows),
          scans(std::move(readers)), predicate(std::move(pred)) {}
    string GetName() const override { return "ALIGNED_RANGE_MERGE"; }
    bool IsSource() const override { return true; }
    bool ParallelSource() const override { return true; }
    OrderPreservationType SourceOrder() const override { return OrderPreservationType::NO_ORDER; }
    unique_ptr<GlobalSourceState> GetGlobalSourceState(ClientContext &) const override {
        return make_uniq<Global>(scans.front().size());
    }
    unique_ptr<LocalSourceState> GetLocalSourceState(ExecutionContext &ctx, GlobalSourceState &) const override {
        return make_uniq<Local>(ctx, scans, *predicate);
    }
    SourceResultType GetDataInternal(ExecutionContext &ctx, DataChunk &out, OperatorSourceInput &input) const override {
        auto &g = input.global_state.Cast<Global>();
        auto &s = input.local_state.Cast<Local>();
        auto &f = s.readers[0], &b = s.readers[1], &d = s.readers[2];
        idx_t n = 0;
        int64_t *dst[6];
        for (idx_t i = 0; i < 6; ++i) dst[i] = FlatVector::GetDataMutable<int64_t>(out.data[i]);
        while (n < out.GetCapacity()) {
            if (!s.active) {
                auto file = g.next.fetch_add(1);
                if (file >= g.count) return SourceResultType::FINISHED;
                for (idx_t i = 0; i < 3; ++i) s.readers[i].open(ctx, scans[i][file]);
                s.active = true;
            }
            for (int i = 2; i >= 0; --i) {
                auto &c = s.readers[i];
                if (c.pos < c.batch.size()) continue;
                if (n) {
                    out.SetChildCardinality(n);
                    return SourceResultType::HAVE_MORE_OUTPUT;
                }
                auto status = c.refill(ctx, input.interrupt_state, i == 2 ? &s.filter : nullptr);
                if (status == SourceResultType::BLOCKED) return status;
                if (status == SourceResultType::FINISHED) {
                    s.active = false;
                    break;
                }
            }
            if (!s.active) continue;
            while (f.pos < f.batch.size() && b.pos < b.batch.size() &&
                   d.pos < d.batch.size() && n < out.GetCapacity()) {
                auto k = d.key[d.pos];
                if (f.key[f.pos] < k) { f.seek(k); continue; }
                if (b.key[b.pos] < k) { b.seek(k); continue; }
                if (f.key[f.pos] > k || b.key[b.pos] > k) { ++d.pos; continue; }
                if (f.sub[f.pos] < b.sub[b.pos]) { ++f.pos; continue; }
                if (f.sub[f.pos] > b.sub[b.pos]) { ++b.pos; continue; }
#if defined(__aarch64__)
                // Sorted composite keys make equal endpoints a proof for
                // the whole run. Copy four matching rows with two NEON
                // loads per payload, broadcasting the unique bridge cost.
                if (f.batch.size() - f.pos >= 4 && out.GetCapacity() - n >= 4 &&
                    f.key[f.pos+3] == k && f.sub[f.pos+3] == b.sub[b.pos] &&
                    f.valid && b.valid) {
                    for (idx_t j = 0; j < 4; j += 2) {
                        vst1q_s64(dst[1] + n + j, vdupq_n_s64(b.sub[b.pos]));
                        vst1q_s64(dst[5] + n + j, vdupq_n_s64(b.payload[0][b.pos]));
                        vst1q_s64(dst[0] + n + j, vld1q_s64(f.payload[0] + f.pos + j));
                        for (idx_t col = 1; col < 4; ++col)
                            vst1q_s64(dst[col+1] + n + j, vld1q_s64(f.payload[col] + f.pos + j));
                    }
                    n += 4;
                    f.pos += 4;
                    continue;
                }
#endif
                dst[1][n] = f.sub[f.pos];
                auto copy = [&](idx_t col, Cursor &src, idx_t index) {
                    auto &v = src.batch.data[index];
                    if (FlatVector::Validity(v).RowIsValid(src.pos))
                        dst[col][n] = FlatVector::GetData<int64_t>(v)[src.pos];
                    else FlatVector::ValidityMutable(out.data[col]).SetInvalid(n);
                };
                copy(0, f, 2);
                for (idx_t j = 3; j < 6; ++j) copy(j-1, f, j);
                copy(5, b, 2);
                ++n;
                ++f.pos;
            }
        }
        out.SetChildCardinality(n);
        return SourceResultType::HAVE_MORE_OUTPUT;
    }
};
