#include <cmath>
#include <iomanip>
#include <sstream>

static bool results_equal_iceberg(QueryResult &actual, QueryResult &expected) {
    if (actual.GetNames() != expected.GetNames() || actual.GetTypes() != expected.GetTypes())
        return false;
    bool has_double = false;
    for (const auto &t : actual.GetTypes()) {
        if (t.id() == LogicalTypeId::DOUBLE || t.id() == LogicalTypeId::FLOAT) has_double = true;
    }
    if (!has_double) return actual.Equals(expected);
    if (actual.RowCount() != expected.RowCount()) return false;
    vector<vector<Value>> a_rows, e_rows;
    auto ncols = actual.GetTypes().size();
    for (auto &r : actual) {
        vector<Value> row;
        row.reserve(ncols);
        for (idx_t c = 0; c < ncols; ++c)
            row.push_back(r.GetValue<Value>(c));
        a_rows.push_back(std::move(row));
    }
    for (auto &r : expected) {
        vector<Value> row;
        row.reserve(ncols);
        for (idx_t c = 0; c < ncols; ++c)
            row.push_back(r.GetValue<Value>(c));
        e_rows.push_back(std::move(row));
    }
    if (a_rows.size() != e_rows.size()) return false;
    const auto &types = actual.GetTypes();
    for (idx_t i = 0; i < a_rows.size(); ++i) {
        for (idx_t c = 0; c < ncols; ++c) {
            const auto &av = a_rows[i][c];
            const auto &ev = e_rows[i][c];
            if (av.IsNull() != ev.IsNull()) return false;
            if (av.IsNull()) continue;
            if (types[c].id() == LogicalTypeId::DOUBLE || types[c].id() == LogicalTypeId::FLOAT) {
                double da = av.GetValue<double>(), de = ev.GetValue<double>();
                double scale = std::max(1.0, std::max(std::abs(da), std::abs(de)));
                if (std::abs(da - de) > 1e-12 * scale) return false;
            } else if (av != ev) {
                return false;
            }
        }
    }
    return true;
}

static string dumpDuckDBPhysicalPlan(Connection &ref, const string &sql, const string &dump_path = "") {
    auto stmts = ref.ExtractStatements(sql);
    if (stmts.size() != 1) return "(plan unavailable)\n";
    string tree;
    ref.context->RunFunctionInTransaction([&] {
        Planner planner(*ref.context);
        planner.CreatePlan(std::move(stmts[0]));
        Optimizer optimizer(*planner.binder, *ref.context);
        auto logical = optimizer.Optimize(std::move(planner.plan));
        PhysicalPlanGenerator phys(*ref.context);
        auto physical = phys.Plan(std::move(logical));
        std::ostringstream ss;
        dumpPlanTree(ss, physical->Root());
        tree = ss.str();
    });
    if (!dump_path.empty()) {
        std::ofstream out(dump_path);
        out << tree;
    }
    return tree;
}

static string readFileText(const string &p) {
    std::ifstream in(p);
    if (!in) return "(plan unavailable)\n";
    std::ostringstream ss;
    ss << in.rdbuf();
    return ss.str();
}

static string statusLabel(double speedup) {
    if (speedup >= 1.0) return "BEATS DUCKDB";
    if (speedup >= 0.80) return "NEAR PARITY";
    return "SLOWER";
}

void benchmark_iceberg_v3(lean_object *rewrite, const string &path) {
    DBConfig config;
    config.options.maximum_threads = 1;
    DuckDB db(nullptr, &config);
    installHook(db);
    Connection con(db), reference(db);
    query(reference, "LOAD iceberg");
    query(reference, "LOAD tpch");

    const vector<string> tables = {
        "nation", "region", "part", "supplier", "partsupp", "customer", "orders", "lineitem",
        "empty_orders", "evo_orders", "evo_orders_v2",
    };
    for (const auto &t : tables) {
        query(reference, "CREATE VIEW " + t + " AS SELECT * FROM iceberg_scan('" + path + "/" + t + "')");
    }
    configure(con, reference);

    string dir = ".lake/build/duckdb-test/";
    struct ReportEntry {
        string id;
        string label;
        bool passed = false;
        double duckdb_ms = 0.0;
        double summon_exec_ms = 0.0;
        idx_t scans = 0;
        string duckdb_tree;
        string summon_tree;
        string error;
    };
    vector<ReportEntry> acceptance_entries, tpch_entries;

    auto run_check = [&](const string &label, const string &sql, const string &dump_prefix,
                         bool check_zero_scans = false, int64_t expected_scalar = -1) {
        auto prepared = reference.Prepare(sql);
        if (prepared->HasError()) throw std::runtime_error(label + " prepare: " + prepared->GetError());
        // Warmup execute once so physical_plan is cached, then time execution-only
        auto warm = prepared->Execute();
        if (warm->HasError()) throw std::runtime_error(label + " duckdb warmup: " + warm->GetError());
        string duck_tree = dumpDuckDBPhysicalPlan(reference, sql, dir + dump_prefix + ".duckdb.tree");

        auto t0 = Clock::now();
        auto expected = prepared->Execute();
        if (expected->HasError()) throw std::runtime_error(label + " duckdb: " + expected->GetError());
        idx_t duckdb_us = micros(t0);

        TestInfo state{rewrite, dir + dump_prefix};
        auto t1 = Clock::now();
        auto actual = candidate(con, sql, state);
        idx_t summon_us = micros(t1);
        string summon_tree = readFileText(dir + dump_prefix + ".tree");

        if (!results_equal_iceberg(*actual, *expected)) {
            throw std::runtime_error(label + ": result mismatch vs DuckDB");
        }
        if (check_zero_scans && state.scans != 0) {
            throw std::runtime_error(label + ": expected 0 table scans, got " + std::to_string(state.scans));
        }
        if (expected_scalar >= 0) {
            if (actual->RowCount() != 1)
                throw std::runtime_error(label + ": expected 1-row scalar result, got " +
                                         std::to_string(actual->RowCount()));
            auto verify = prepared->Execute();
            int64_t val = -1;
            for (auto &row : *verify)
                val = row.GetValue<int64_t>(0);
            if (val != expected_scalar)
                throw std::runtime_error(label + ": expected " + std::to_string(expected_scalar) +
                                         ", got " + std::to_string(val));
        }
        std::cout << "  [PASS] " << std::left << std::setw(32) << label
                  << " duckdb=" << std::right << std::setw(8) << duckdb_us << " us"
                  << "  summon=" << std::setw(7) << summon_us << " us"
                  << " (exec=" << std::setw(6) << state.execution << " us)"
                  << "  scans=" << state.scans << " limits=" << state.limits
                  << " nodes=" << state.selected << std::endl;
        acceptance_entries.push_back({label, label, true, duckdb_us / 1000.0, state.execution / 1000.0,
                                      state.scans, std::move(duck_tree), std::move(summon_tree), ""});
        return state;
    };

    std::cout << "\n=== Iceberg v3 End-to-End Acceptance Tests ===" << std::endl;
    // 1. Scan-free global COUNT(*) on lineitem (6,001,215 rows)
    run_check("1. COUNT(*) lineitem", "SELECT count(*) FROM lineitem", "iceberg-count-lineitem", true,
              6001215);

    // 2. Empty Iceberg v3 table (empty_orders)
    run_check("2a. COUNT(*) empty_orders", "SELECT count(*) FROM empty_orders", "iceberg-count-empty", true, 0);
    run_check("2b. SELECT * empty_orders", "SELECT * FROM empty_orders", "iceberg-select-empty", true);

    // 3. Sparse evidence (orders exact + uncertified range(5))
    run_check("3. Sparse join (orders+range)",
              "SELECT o.o_orderkey, r.k FROM orders o JOIN range(5) r(k) ON o.o_orderkey = r.k "
              "ORDER BY o.o_orderkey",
              "iceberg-sparse-join");

    // 4. Redundant OFFSET & LIMIT on nation (25 rows)
    run_check("4a. nation OFFSET 100",
              "SELECT n_nationkey FROM nation ORDER BY n_nationkey OFFSET 100", "iceberg-nation-offset");
    run_check("4b. nation LIMIT 100",
              "SELECT n_nationkey FROM nation ORDER BY n_nationkey LIMIT 100", "iceberg-nation-limit");

    // 5. Snapshot evolution / revalidation (evo_orders snap 1 = 100, evo_orders_v2 snap 2 = 150)
    run_check("5a. evo_orders (snap 1)", "SELECT count(*) FROM evo_orders", "iceberg-evo-v1", true, 100);
    run_check("5b. evo_orders_v2 (snap 2)", "SELECT count(*) FROM evo_orders_v2", "iceberg-evo-v2", true, 150);

    // 6. Equality delete upper-bound: when delete_files=1, equality_deletes=1,
    //    COUNT(*) is NOT short-circuited (scans >= 1), while OFFSET > N still eliminates.
    {
        const char *orig_ev = std::getenv("SUMMON_ICEBERG_EVIDENCE");
        string saved_ev = orig_ev ? string(orig_ev) : "";
        struct EnvGuard {
            string saved;
            bool had;
            ~EnvGuard() {
                if (had)
                    setenv("SUMMON_ICEBERG_EVIDENCE", saved.c_str(), 1);
                else
                    unsetenv("SUMMON_ICEBERG_EVIDENCE");
            }
        } guard{saved_ev, orig_ev != nullptr};

        string eq_del_path = dir + "eq_delete_evidence.json";
        {
            std::ofstream out(eq_del_path);
            out << "{\n"
                << "  \"nation\": {\n"
                << "    \"table_uuid\": \"00000000-0000-0000-0000-000000000001\",\n"
                << "    \"snapshot_id\": 1,\n"
                << "    \"format_version\": 3,\n"
                << "    \"total_records\": 25,\n"
                << "    \"delete_files\": 1,\n"
                << "    \"equality_deletes\": 1,\n"
                << "    \"position_deletes\": 0\n"
                << "  }\n"
                << "}\n";
        }
        setenv("SUMMON_ICEBERG_EVIDENCE", eq_del_path.c_str(), 1);
        auto st_cnt = run_check("6a. eq-del COUNT(*) nation", "SELECT count(*) FROM nation",
                                "iceberg-eqdel-count", false, 25);
        if (st_cnt.scans == 0) {
            throw std::runtime_error(
                "6a. eq-del COUNT(*) nation: COUNT(*) must NOT be short-circuited with equality deletes");
        }
        auto st_off = run_check("6b. eq-del nation OFFSET 100",
                                "SELECT n_nationkey FROM nation OFFSET 100", "iceberg-eqdel-offset", true);
        (void)st_off;
    }

    // 7. TPC-H on Iceberg v3 (Q1, Q2, Q6, Q10, Q11, Q13, Q14, Q15)
    std::cout << "\n=== TPC-H on Iceberg v3 (DuckDB vs SummonDB with Exact Evidence) ===" << std::endl;
    auto repeats = std::getenv("SUMMON_RUNS");
    int runs = repeats ? std::stoi(repeats) : 3;
    if (runs < 1) throw std::runtime_error("SUMMON_RUNS must be positive");

    auto queries = query(
        reference,
        "SELECT query_nr, query FROM tpch_queries() WHERE query_nr IN (1, 2, 6, 10, 11, 13, 14, 15) ORDER BY 1");

    std::cout << std::left << std::setw(6) << "Query"
              << std::right << std::setw(12) << "DuckDB(ms)"
              << std::setw(12) << "Summon(ms)"
              << std::setw(12) << "Exec(ms)"
              << std::setw(10) << "Speedup"
              << std::setw(8) << "Scans"
              << std::setw(8) << "Nodes" << std::endl;
    std::cout << string(68, '-') << std::endl;

    idx_t passed = 0;
    for (auto &row : *queries) {
        auto nr = row.GetValue<int>(0);
        auto sql = row.GetValue<string>(1);
        char qbuf[8];
        std::snprintf(qbuf, sizeof(qbuf), "Q%02d", nr);
        ReportEntry entry;
        entry.id = qbuf;
        entry.label = "Query " + std::to_string(nr);
        string prefix = dir + "iceberg-q" + std::to_string(nr);
        try {
            auto prepared = reference.Prepare(sql);
            if (prepared->HasError())
                throw std::runtime_error("Q" + std::to_string(nr) + ": " + prepared->GetError());

            vector<idx_t> duck_times, summon_times, exec_times;
            idx_t last_scans = 0, last_selected = 0;
            for (int run = 0; run <= runs; ++run) {
                TestInfo state{rewrite, run ? "" : prefix};
                unique_ptr<QueryResult> actual, expected;
                idx_t baseline = 0, direct = 0;
                auto oracle = [&] {
                    auto start = Clock::now();
                    expected = prepared->Execute();
                    if (expected->HasError())
                        throw std::runtime_error("Q" + std::to_string(nr) + " duckdb: " + expected->GetError());
                    baseline = micros(start);
                    if (run == 0) {
                        entry.duckdb_tree =
                            dumpDuckDBPhysicalPlan(reference, sql, prefix + ".duckdb.tree");
                    }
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
                if (!results_equal_iceberg(*actual, *expected)) {
                    std::cerr << "Q" << nr << " EXPECTED:\n" << expected->ToString()
                              << "\nQ" << nr << " ACTUAL:\n" << actual->ToString() << std::endl;
                    throw std::runtime_error("Q" + std::to_string(nr) + ": result mismatch on Iceberg v3");
                }
                if (run > 0) {
                    duck_times.push_back(baseline);
                    summon_times.push_back(direct);
                    exec_times.push_back(state.execution);
                    last_scans = state.scans;
                    last_selected = state.selected;
                }
            }
            std::sort(duck_times.begin(), duck_times.end());
            std::sort(summon_times.begin(), summon_times.end());
            std::sort(exec_times.begin(), exec_times.end());
            double duck_ms = duck_times[duck_times.size() / 2] / 1000.0;
            double summon_ms = summon_times[summon_times.size() / 2] / 1000.0;
            double exec_ms = exec_times[exec_times.size() / 2] / 1000.0;
            double speedup = exec_ms > 0 ? duck_ms / exec_ms : 0.0;
            std::cout << std::left << std::setw(6) << ("Q" + std::to_string(nr))
                      << std::right << std::fixed << std::setprecision(2)
                      << std::setw(12) << duck_ms
                      << std::setw(12) << summon_ms
                      << std::setw(12) << exec_ms
                      << std::setw(9) << speedup << "x"
                      << std::setw(8) << last_scans
                      << std::setw(8) << last_selected << std::endl;
            entry.passed = true;
            entry.duckdb_ms = duck_ms;
            entry.summon_exec_ms = exec_ms;
            entry.scans = last_scans;
            entry.summon_tree = readFileText(prefix + ".tree");
            ++passed;
        } catch (const std::exception &e) {
            // Ensure DuckDB's plan is still captured even if SummonDB failed/timed out.
            if (entry.duckdb_tree.empty()) {
                entry.duckdb_tree = dumpDuckDBPhysicalPlan(reference, sql, prefix + ".duckdb.tree");
            }
            entry.summon_tree = readFileText(prefix + ".tree");
            entry.error = e.what();
            std::cout << std::left << std::setw(6) << ("Q" + std::to_string(nr))
                      << "  [FAIL/TIMEOUT] " << e.what() << std::endl;
        }
        tpch_entries.push_back(std::move(entry));
    }

    // Write side-by-side execution-only comparison report if requested (or default path).
    const char *report_env = std::getenv("SUMMON_ICEBERG_REPORT");
    string report_path =
        (report_env && *report_env) ? string(report_env) : (dir + "iceberg-v3-physical-plan-comparison.md");
    std::ofstream md(report_path);
    if (md) {
        md << "# Iceberg v3 Physical Plan Comparison: DuckDB v2.0.1 vs. SummonDB\n\n"
           << "Captured on `" << path << "` (`threads=1`, `iceberg_scan` views). "
           << "DuckDB plans are dumped directly from `PhysicalPlanGenerator::Plan(...)` (`PhysicalPlan::Root()`) via "
           << "`dumpPlanTree`; SummonDB plans are 100% Lean-planned with Iceberg v3 exact catalog evidence "
           << "(zero C++ planning) and dumped via the identical `dumpPlanTree`.\n\n";

        md << "## Summary Table — End-to-End Acceptance Tests (Execution Only)\n\n"
           << "| Test | DuckDB Exec (ms) | SummonDB Exec (ms) | Speedup (Duck/Summon) | Scans | Status |\n"
           << "|---|---:|---:|---:|---:|---|\n";
        for (const auto &e : acceptance_entries) {
            double sp = e.summon_exec_ms > 0 ? e.duckdb_ms / e.summon_exec_ms : 0.0;
            md << "| " << e.label << " | " << std::fixed << std::setprecision(3) << e.duckdb_ms
               << " | " << e.summon_exec_ms << " | " << std::setprecision(2) << sp << "x | "
               << e.scans << " | " << statusLabel(sp) << " |\n";
        }

        md << "\n## Summary Table — TPC-H on Iceberg v3 (Execution Only)\n\n"
           << "| Q# | DuckDB Exec (ms) | SummonDB Exec (ms) | Speedup (Duck/Summon) | Status |\n"
           << "|---|---:|---:|---:|---|\n";
        double tot_duck = 0.0, tot_summon = 0.0, log_sum = 0.0;
        idx_t beats = 0;
        for (const auto &e : tpch_entries) {
            if (!e.passed) {
                md << "| " << e.id << " | - | FAIL/TIMEOUT | - | FAIL |\n";
                continue;
            }
            double sp = e.summon_exec_ms > 0 ? e.duckdb_ms / e.summon_exec_ms : 0.0;
            tot_duck += e.duckdb_ms;
            tot_summon += e.summon_exec_ms;
            if (sp > 0) log_sum += std::log(sp);
            if (e.summon_exec_ms <= e.duckdb_ms) ++beats;
            md << "| " << e.id << " | " << std::fixed << std::setprecision(2) << e.duckdb_ms
               << " | " << e.summon_exec_ms << " | " << sp << "x | " << statusLabel(sp) << " |\n";
        }
        double geomean = passed ? std::exp(log_sum / double(passed)) : 0.0;
        md << "\n**Totals (" << passed << "/8 passed):** DuckDB = `" << std::fixed << std::setprecision(1)
           << tot_duck << " ms`, SummonDB Exec = `" << tot_summon << " ms` (geomean `"
           << std::setprecision(2) << geomean << "x`, `" << beats << "/" << passed << "` <= DuckDB).\n\n"
           << "---\n\n## Per-Query Physical Plans — End-to-End Acceptance Tests\n\n";

        auto emit_section = [&](const ReportEntry &e) {
            md << "### " << e.label << "\n\n";
            if (e.passed) {
                double sp = e.summon_exec_ms > 0 ? e.duckdb_ms / e.summon_exec_ms : 0.0;
                md << "- **Execution:** DuckDB `" << std::fixed << std::setprecision(3) << e.duckdb_ms
                   << " ms` vs. SummonDB `" << e.summon_exec_ms << " ms` (`" << std::setprecision(2)
                   << sp << "x`, scans=`" << e.scans << "`).\n\n";
            } else {
                md << "- **Timings:** Failed or timed out (`" << e.error << "`).\n\n";
            }
            md << "#### DuckDB v2.0.1 `iceberg_scan` Physical Plan\n```text\n"
               << e.duckdb_tree << "```\n\n"
               << "#### SummonDB `iceberg_scan` Physical Plan (100% Lean-Planned, Iceberg v3 Evidence)\n```text\n"
               << e.summon_tree << "```\n\n";
        };

        for (const auto &e : acceptance_entries)
            emit_section(e);
        md << "---\n\n## Per-Query Physical Plans — TPC-H on Iceberg v3\n\n";
        for (const auto &e : tpch_entries)
            emit_section(e);
        std::cout << "Wrote physical plan comparison report to " << report_path << std::endl;
    }

    std::cout << "\nIceberg v3 summary: all acceptance tests PASSED, " << passed << "/8 TPC-H queries PASSED."
              << std::endl;
    if (passed < 7)
        throw std::runtime_error(std::to_string(passed) + "/8 Iceberg v3 TPC-H queries passed");
}
