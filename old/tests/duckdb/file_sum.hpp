// Each worker reads one whole certified file at a time. There is no
// inter-worker output ordering and no partial group to combine across files.
class FileDecimalSum final : public PhysicalOperator {
    struct Global final : GlobalSourceState {
        std::atomic<idx_t> next{0};
        idx_t files;
        explicit Global(idx_t files) : files(files) {}
        idx_t MaxThreads() override { return files; }
    };
    struct Local final : LocalSourceState {
        unique_ptr<GlobalSourceState> global;
        unique_ptr<LocalSourceState> local;
        DataChunk chunk;
        idx_t index = 0, seen = 0;
        int64_t key = 0;
        hugeint_t total = 0;
        bool valid = false, finished = false;
    };
    vector<FileRange> files;
    vector<PhysicalTableScan *> scans;

public:
    FileDecimalSum(PhysicalPlan &plan, const Types &types, idx_t rows, const vector<FileRange> &files,
                   vector<PhysicalTableScan *> scans)
        : PhysicalOperator(plan, PhysicalOperatorType::EXTENSION, types, rows),
          files(files), scans(std::move(scans)) {}
    string GetName() const override { return "FILE_DECIMAL_SUM"; }
    bool IsSource() const override { return true; }
    bool ParallelSource() const override { return true; }
    OrderPreservationType SourceOrder() const override { return OrderPreservationType::NO_ORDER; }
    unique_ptr<GlobalSourceState> GetGlobalSourceState(ClientContext &) const override {
        return make_uniq<Global>(files.size());
    }
    unique_ptr<LocalSourceState> GetLocalSourceState(ExecutionContext &ctx, GlobalSourceState &) const override {
        auto s = make_uniq<Local>();
        s->chunk.Initialize(Allocator::Get(ctx.client), scans.front()->GetTypes());
        return s;
    }
    SourceResultType GetDataInternal(ExecutionContext &ctx, DataChunk &out, OperatorSourceInput &input) const override {
        auto &g = input.global_state.Cast<Global>();
        auto &s = input.local_state.Cast<Local>();
        auto keys = FlatVector::GetDataMutable<int64_t>(out.data[0]);
        auto totals = FlatVector::GetDataMutable<hugeint_t>(out.data[1]);
        idx_t n = 0;
        auto emit = [&] {
            keys[n] = s.key;
            if (s.valid) totals[n] = s.total;
            else FlatVector::ValidityMutable(out.data[1]).SetInvalid(n);
            ++n;
            s.valid = false;
            s.total = 0;
        };
        while (!n) {
            if (!s.global) {
                s.index = g.next.fetch_add(1);
                if (s.index >= files.size()) return SourceResultType::FINISHED;
                auto &scan = *scans[s.index];
                s.global = scan.GetGlobalSourceState(ctx.client);
                s.local = scan.GetLocalSourceState(ctx, *s.global);
                s.seen = 0;
                s.finished = false;
            }
            auto &file = files[s.index];
            auto &batch = s.chunk;
            batch.Reset();
            if (!s.finished) {
                OperatorSourceInput sub{*s.global, *s.local, input.interrupt_state};
                auto status = scans[s.index]->GetDataInternal(ctx, batch, sub);
                if (status == SourceResultType::BLOCKED) return status;
                s.finished = status == SourceResultType::FINISHED;
            }
            if (!batch.size()) {
                if (!s.finished) continue;
                if (s.seen != file.rows || s.key != file.hi)
                    throw InvalidInputException("incomplete certified file");
                emit();
                s.local.reset();
                s.global.reset();
                break;
            }
            // At most one output per input, including the carried group.
            if (batch.size() > out.GetCapacity()) throw InternalException("file SUM capacity");
            UnifiedVectorFormat k, v;
            batch.data[0].ToUnifiedFormat(k);
            batch.data[1].ToUnifiedFormat(v);
            auto key = k.GetData<int64_t>();
            auto val = v.GetData<int64_t>();
            for (idx_t i = 0; i < batch.size(); ++i) {
                auto j = k.sel->get_index(i);
                if (!k.validity.RowIsValid(j) || (!s.seen && key[j] != file.lo) ||
                    (s.seen && key[j] < s.key) || key[j] > file.hi)
                    throw InvalidInputException("invalid certified order");
                if (s.seen && key[j] != s.key) emit();
                s.key = key[j];
                ++s.seen;
                auto p = v.sel->get_index(i);
                if (v.validity.RowIsValid(p)) {
                    s.total += hugeint_t(val[p]);
                    s.valid = true;
                }
            }
        }
        out.SetChildCardinality(n);
        return SourceResultType::HAVE_MORE_OUTPUT;
    }
};
