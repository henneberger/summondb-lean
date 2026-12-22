// Included in the adapter's evidence reader. Only the trusted local fixture
// catalog certifies common provenance. Similar statistics are never a proof.
struct IcebergLayout {
    string table, label, uuid, hint, path;
    idx_t snapshot, rows, width, groups;
    Code stats;

    bool current() const {
        auto dir = path + "/metadata/";
        std::ifstream version(dir + "version-hint.text");
        string active;
        if (!(version >> active) || active != hint) return false;
        std::ifstream metadata(dir + hint + ".metadata.json");
        if (!metadata) return false;
        std::ostringstream buffer;
        buffer << metadata.rdbuf();
        auto text = buffer.str();
        JsonCursor cursor{text};
        if (!cursor.consume('{')) return false;
        string id;
        idx_t snap = 0;
        do {
            auto field = cursor.parseString();
            if (!cursor.consume(':')) return false;
            if (field == "table-uuid") id = cursor.parseString();
            else if (field == "current-snapshot-id") snap = cursor.parseUintOrNull();
            else cursor.skipValue();
        } while (cursor.consume(','));
        return cursor.consume('}') && id == uuid && snapshot && snap == snapshot;
    }
};

struct FileRange {
    string path;
    int64_t lo, hi;
    idx_t rows;
};

struct IcebergLayouts {
    unordered_map<idx_t, vector<FileRange>> ordered;
    IcebergLayout certified{};
    // Trusted, immutable, unpartitioned fixture only. Require an exact
    // snapshot match and strict separation on the first key alone.
    void emitRanges(LogicalGet &get, idx_t id, const IcebergEvidence &ev, Program &profiles) {
        auto file = std::getenv("SUMMON_ORDER_CERTIFICATE");
        if (!file || !*file || ev.format_version != 3 || !tables.empty()) return;
        auto path = std::filesystem::absolute(file).parent_path() / ev.table_name;
        if (path.string() != get.parameters[0].GetValue<string>()) return;
        std::ifstream in(file);
        IcebergLayout l{};
        l.path = path.string();
        idx_t key, count;
        if (!(in >> l.uuid >> l.snapshot >> l.hint >> key >> count) ||
            l.uuid != ev.table_uuid || l.snapshot != ev.snapshot_id ||
            l.hint.find_first_not_of("0123456789abcdef-") != string::npos ||
            !l.current() || count < 2 || count > ev.total_records) return;
        vector<FileRange> ranges;
        idx_t remaining = ev.total_records;
        for (idx_t i = 0; i < count; ++i) {
            FileRange f;
            if (!(in >> f.path >> f.lo >> f.hi >> f.rows) || f.lo > f.hi ||
                !f.rows || f.rows > remaining || (i && ranges.back().hi >= f.lo) ||
                std::filesystem::path(f.path).filename() != f.path) return;
            f.path = (path / "data" / f.path).string();
            if (!std::filesystem::is_regular_file(f.path)) return;
            remaining -= f.rows;
            ranges.push_back(std::move(f));
        }
        string extra;
        if (remaining || in >> extra) return;
        auto &ids = get.GetColumnIds();
        for (idx_t i = 0; i < ids.size(); ++i) {
            if (ids[i].GetPrimaryIndex() != key) continue;
            profiles.push_back({88,id,i,count});
            ordered.emplace(id, std::move(ranges));
            certified = std::move(l);
            return;
        }
    }

    unordered_map<string, vector<IcebergLayout>> tables;
    unordered_map<idx_t, vector<const IcebergLayout *>> scans;

    struct Aligned {
        IcebergLayout layout{};
        vector<FileRange> files;
    };
    vector<Aligned> aligned;

    // Only the local full-row fixture writer may issue this certificate.
    void loadAligned(const string &file) {
        std::ifstream in(file);
        auto root = std::filesystem::absolute(file).parent_path();
        vector<Aligned> group;
        for (auto table : {"lineitem", "partsupp", "part"}) {
            Aligned entry;
            auto &l = entry.layout;
            idx_t count;
            if (!(in >> l.table >> l.uuid >> l.snapshot >> l.hint >> count) || l.table != table ||
                l.hint.find_first_not_of("0123456789abcdef-") != string::npos || count < 2 ||
                (!group.empty() && count != group.front().files.size())) return;
            l.path = (root / table).string();
            if (!l.current()) return;
            for (idx_t i = 0; i < count; ++i) {
                FileRange f;
                if (!(in >> f.path >> f.lo >> f.hi >> f.rows) || !f.rows || f.lo > f.hi ||
                    std::filesystem::path(f.path).filename() != f.path ||
                    f.rows > DConstants::INVALID_INDEX - l.rows) return;
                f.path = (root / table / "data" / f.path).string();
                if (!std::filesystem::is_regular_file(f.path)) return;
                l.rows += f.rows;
                entry.files.push_back(std::move(f));
            }
            group.push_back(std::move(entry));
        }
        string extra;
        if (in >> extra) return;
        for (idx_t i = 1; i < group.front().files.size(); ++i)
            for (auto &a : group)
                for (auto &b : group)
                    if (a.files[i-1].hi >= b.files[i].lo) return;
        aligned = std::move(group);
    }

    void emitAligned(LogicalGet &get, idx_t id, const IcebergEvidence &ev, Program &profiles) {
        if (ev.format_version != 3 || get.GetColumnIds().size() != get.returned_types.size()) return;
        for (idx_t i = 0; i < get.GetColumnIds().size(); ++i)
            if (get.GetColumnIds()[i].GetPrimaryIndex() != i) return;
        for (idx_t i = 0; i < aligned.size(); ++i) {
            auto &l = aligned[i].layout;
            if (l.table == ev.table_name && l.path == get.parameters[0].GetValue<string>() &&
                l.uuid == ev.table_uuid && l.snapshot == ev.snapshot_id && l.rows == ev.total_records)
                profiles.push_back({87,id,i});
        }
    }

    IcebergLayouts() {
        auto file = std::getenv("SUMMON_ICEBERG_PERSPECTIVES");
        if (!file || !*file) {
            if (auto ranges = std::getenv("SUMMON_PART_RANGES")) loadAligned(ranges);
            return;
        }
        std::ifstream input(file);
        if (!input) throw std::runtime_error("cannot open Iceberg perspective catalog");
        auto root = std::filesystem::absolute(file).parent_path();
        auto name = [](const string &s) {
            return !s.empty() && s.find_first_not_of(
                "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789_-") == string::npos;
        };
        string line;
        while (std::getline(input, line)) {
            IcebergLayout l;
            std::istringstream row(line);
            if (!(row >> l.table >> l.label >> l.uuid >> l.snapshot >> l.hint >>
                  l.rows >> l.width >> l.groups) || !name(l.table) || !name(l.label) ||
                !name(l.hint) || !l.width || !l.groups || l.groups > line.size() ||
                l.width > line.size() / l.groups)
                throw InvalidInputException("invalid Iceberg layout header");
            l.path = (root / l.label / l.table).string();
            idx_t remaining = l.rows;
            for (idx_t g = 0; g < l.groups; ++g) {
                idx_t n;
                if (!(row >> n) || !n || n > remaining)
                    throw InvalidInputException("invalid layout row count");
                remaining -= n;
                for (idx_t i = 0; i < l.width; ++i) {
                    idx_t bytes, lo, hi;
                    if (!(row >> bytes >> lo >> hi))
                        throw InvalidInputException("incomplete layout statistics");
                    l.stats.insert(l.stats.end(), {bytes, lo, hi});
                }
            }
            string trailing;
            if (remaining || row >> trailing)
                throw InvalidInputException("inconsistent layout statistics");
            tables[l.table].push_back(std::move(l));
        }
    }

    void emit(LogicalGet &get, idx_t id, const IcebergEvidence &ev, Program &profiles) {
        auto found = tables.find(ev.table_name);
        if (ev.delete_files || ev.equality_deletes || ev.position_deletes ||
            !get.function.HasBindCallback() || get.parameters.size() != 1 ||
            !get.named_parameters.empty() || get.at_clause || get.extra_info.sample_options ||
            get.table_filters.HasFilters() || !get.projection_ids.empty() ||
            get.ordinality_idx.IsValid() || !get.scan_partition_indices.empty() ||
            !get.input_table_types.empty() || get.has_pushed_projection) return;
        for (auto &c : get.GetColumnIds())
            if (!c.HasPrimaryIndex() || c.IsVirtualColumn() || c.HasChildren() ||
                c.IsPushdownExtract() || c.GetPrimaryIndex() >= get.returned_types.size()) return;
        emitRanges(get, id, ev, profiles);
        if (!aligned.empty()) emitAligned(get, id, ev, profiles);
        if (found == tables.end() || found->second.size() < 2) return;
        auto &base = found->second.front();
        if (base.label != "iceberg" || base.path != get.parameters[0].GetValue<string>() ||
            base.width != get.returned_types.size() || base.rows != ev.total_records ||
            base.uuid != ev.table_uuid || base.snapshot != ev.snapshot_id) return;
        const auto &ids = get.GetColumnIds();
        if (ids.empty() || !base.current()) return;
        auto &choices = scans[id];
        for (auto &l : found->second) {
            if (l.rows != base.rows || l.width != base.width || (&l != &base && !l.current())) continue;
            Code record{89, id, choices.size(), ids.size(), l.groups};
            choices.push_back(&l);
            for (idx_t g = 0; g < l.groups; ++g) {
                for (auto &c : ids) {
                    auto offset = 3 * (g * l.width + c.GetPrimaryIndex());
                    record.insert(record.end(), l.stats.begin() + offset, l.stats.begin() + offset + 3);
                }
            }
            profiles.push_back(std::move(record));
        }
    }
};
