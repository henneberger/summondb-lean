// Paired layout comparison. The original dimension tables are shared.
void layouts(const string &root, const string &sorted) {
    DBConfig config;
    config.options.maximum_threads = 1;
    DuckDB db(nullptr, &config);
    Connection con(db);
    auto query = [&](const string &sql) {
        auto r = con.Query(sql);
        if (r->HasError()) throw std::runtime_error(r->GetError());
        return r;
    };
    query("load iceberg");
    query("load tpch");
    for (string schema : {"original", "clustered"}) {
        query("create schema " + schema);
        for (string table : {"orders","lineitem","part","customer","partsupp","supplier","nation","region"}) {
            bool changed = schema == "clustered" && (table == "orders" || table == "lineitem");
            auto path = (changed ? sorted : root + "/iceberg") + "/" + table;
            query("create view " + schema + "." + table + " as select * from iceberg_scan(" +
                  SQLString::ToString(path) + ")");
        }
    }
    auto queries = query("select query_nr,query from tpch_queries() order by 1");
    std::cout << "query,rows,original1_ms,sorted1_ms,original2_ms,sorted2_ms" << std::endl;
    using Records = std::vector<std::vector<string>>;
    for (auto &q : *queries) {
        auto nr = q.GetValue<int>(0);
        auto sql = q.GetValue<string>(1);
        double times[3][2];
        size_t count = 0;
        for (int rep = 0; rep < 3; ++rep) {
            Records records[2];
            for (int step = 0; step < 2; ++step) {
                int i = step ^ (rep == 2);
                query(i ? "set schema='clustered'" : "set schema='original'");
                auto r = timedPlan(con, sql, Mode::SQL, 0, times[rep][i]);
                for (auto &row : *r) {
                    auto &rec = records[i].emplace_back();
                    for (idx_t j = 0; j < r->ColumnCount(); ++j) {
                        auto val = row.GetBaseValue(j);
                        rec.push_back(val.IsNull() ? "-" : "+" + val.ToString());
                    }
                }
                std::sort(records[i].begin(), records[i].end());
            }
            if (records[0] != records[1]) throw std::runtime_error("layout mismatch Q" + std::to_string(nr));
            count = records[0].size();
        }
        std::cout << "Q" << nr << "," << count;
        for (int rep : {1,2}) for (int i : {0,1}) std::cout << "," << times[rep][i];
        std::cout << std::endl;
    }
}
