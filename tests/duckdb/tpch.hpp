void benchmark(lean_object *rewrite, const string &path) {
    DBConfig config;
    config.options.maximum_threads = 1;
    config.options.access_mode = AccessMode::READ_ONLY;
    DuckDB db(path, &config);
    installHook(db);
    Connection con(db), reference(db);
    query(reference, "LOAD tpch");
    configure(con, reference);
    auto queries = query(reference, "SELECT query_nr,query FROM tpch_queries() ORDER BY 1");
    auto repeats = std::getenv("SUMMON_RUNS");
    auto runs = repeats ? std::stoi(repeats) : 3;
    if (runs < 1) throw std::runtime_error("SUMMON_RUNS must be positive");
    string dir = ".lake/build/duckdb-test/";
    std::ofstream report(dir + "direct-results.csv");
    report << "query,run,duckdb_us,direct_us,bind_us,plan_us,lower_us,execute_us,imported,selected,cost,"
              "hashes,loops,averages\n";
    idx_t passed = 0;
    for (auto &row : *queries) {
        auto nr = row.GetValue<int>(0);
        auto sql = row.GetValue<string>(1);
        try {
            // Prepare DuckDB's physical plan once outside the timer for apples-to-apples execution timing.
            auto prepared = reference.Prepare(sql);
            if (prepared->HasError()) throw std::runtime_error(sql + ": " + prepared->GetError());
            // Untimed diagnostic pass (run == 0) also warms up the cached physical plan.
            for (int run = 0; run <= runs; ++run) {
                TestInfo state{rewrite, run ? "" : dir + "direct-q" + std::to_string(nr)};
                unique_ptr<QueryResult> actual, expected;
                idx_t baseline = 0, direct = 0;
                auto oracle = [&] {
                    auto start = Clock::now();
                    expected = prepared->Execute();
                    if (expected->HasError()) throw std::runtime_error(sql + ": " + expected->GetError());
                    baseline = micros(start);
                };
                auto measure = [&] {
                    std::promise<void> done;
                    auto signal = done.get_future();
                    std::thread timer([&] {
                        if (signal.wait_for(std::chrono::seconds(10)) == std::future_status::timeout)
                            con.Interrupt();
                    });
                    auto finish = [&] {
                        done.set_value();
                        timer.join();
                        con.context->ClearInterrupt();
                    };
                    try {
                        auto start = Clock::now();
                        actual = candidate(con, sql, state);
                        direct = micros(start);
                    } catch (...) {
                        finish();
                        throw;
                    }
                    finish();
                };
                if ((run + nr) % 2) {
                    oracle();
                    measure();
                } else {
                    measure();
                    oracle();
                }
                if (actual->GetNames() != expected->GetNames() ||
                    actual->GetTypes() != expected->GetTypes() || !actual->Equals(*expected))
                    throw std::runtime_error("result mismatch");
                if (run)
                    report << nr << "," << run << "," << baseline << "," << direct << "," << state.binding
                           << "," << state.planning << "," << state.lowering << "," << state.execution << ","
                           << state.imported << "," << state.selected << "," << state.metrics.at(2) << ","
                           << state.hashes << "," << state.loops << "," << state.averages << std::endl;
            }
            ++passed;
            std::cout << "Q" << nr << " OK" << std::endl;
        } catch (const std::exception &e) {
            std::cerr << "Q" << nr << " " << e.what() << std::endl;
        }
    }
    if (passed != 22 || !report)
        throw std::runtime_error(std::to_string(passed) + "/22 direct, check results file");
}
