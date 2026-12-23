struct Domain {
    I low, high, threshold;
    idx_t budget;
};

// A distinct validity bit per sum keeps absent and all-NULL groups out of
// SUM > threshold and SUM = MAX(SUM). Reserve the last slot for the NULL key.
struct DenseSums {
    Domain spec;
    idx_t slots, cursor = 0;
    AllocatedData storage;
    I *sums;
    uint64_t *valid;

    DenseSums(ClientContext &ctx, Domain domain) : spec(domain) {
        auto &manager = BufferManager::GetBufferManager(ctx);
        auto budget = std::min(spec.budget, manager.GetOperatorMemoryLimit());
        auto span = uint64_t(spec.high) - uint64_t(spec.low);
        if (spec.high < spec.low || span >= budget / sizeof(I))
            throw InvalidInputException("invalid or oversized dense key range");
        slots = span + 2;
        idx_t bytes = slots * sizeof(I) + ((slots + 63) / 64) * sizeof(uint64_t);
        if (bytes > budget) throw InvalidInputException("dense sum exceeds memory budget");
        storage = manager.GetBufferAllocator().Allocate(bytes);
        sums = new (storage.get()) I[slots]();
        valid = new (storage.get() + slots * sizeof(I)) uint64_t[(slots + 63) / 64]();
    }

    bool seen(idx_t k) const { return (valid[k / 64] >> (k % 64)) & 1; }

    void add(idx_t k, I value) {
        if (__builtin_add_overflow(sums[k], value, &sums[k]))
            throw OutOfRangeException("dense sum exceeds signed 64-bit range");
        valid[k / 64] |= uint64_t(1) << (k % 64);
    }

    template<class Amount>
    void consume(Column<I> &keys, idx_t n, Amount amount) {
        for (idx_t i = 0; i < n; ++i) {
            auto j = keys.f.sel->get_index(i);
            idx_t k = slots - 1;
            if (keys.f.validity.RowIsValid(j)) {
                k = uint64_t(keys.values[j]) - uint64_t(spec.low);
                if (k >= slots - 1) throw InvalidInputException("key outside supplied domain");
            }
            I value;
            if (amount(i, value)) add(k, value);
        }
    }

    idx_t emit(DataChunk &out, bool ties) {
        if (!cursor && ties) {
            spec.threshold = std::numeric_limits<I>::min();
            for (idx_t k = 0; k < slots; ++k)
                if (seen(k)) spec.threshold = std::max(spec.threshold, sums[k]);
        }
        auto keys = FlatVector::GetDataMutable<I>(out.data[0]);
        auto amounts = FlatVector::GetDataMutable<I>(out.data[1]);
        idx_t n = 0;
        while (cursor < slots && n < out.GetCapacity()) {
            auto k = cursor++;
            if (ties ? sums[k] != spec.threshold : sums[k] <= spec.threshold) continue;
            if (!seen(k)) continue;
            if (k == slots - 1) FlatVector::ValidityMutable(out.data[0]).SetInvalid(n);
            else keys[n] = spec.low + I(k);
            amounts[n++] = sums[k];
        }
        return n;
    }
};
