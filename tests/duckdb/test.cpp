#include "candidate.hpp"
#include <iostream>
#include <fstream>
#include <algorithm>
#include <future>
#include <thread>
#include "duckdb/main/client_context.hpp"
#include "duckdb/main/client_data.hpp"
#include "duckdb/main/prepared_statement_data.hpp"
#include "duckdb/planner/planner.hpp"
#include "duckdb/optimizer/optimizer.hpp"
#include "duckdb/execution/physical_plan_generator.hpp"
using namespace summon_duckdb;
namespace {
auto query(Connection &con, const string &sql) {
    auto result = con.Query(sql);
    if (result->HasError()) throw std::runtime_error(sql + ": " + result->GetError());
    return result;
}

void configure(Connection &con, Connection &reference) {
    query(con, "SET SESSION enable_optimizer=false");
    auto enabled = [](Connection &c) {
        return query(c, "SELECT current_setting('enable_optimizer')")
            ->Fetch()
            ->GetValue(0, 0)
            .GetValue<bool>();
    };
    if (enabled(con) || !enabled(reference)) throw std::runtime_error("unexpected optimizer settings");
}

static string dumpDuckDBPhysicalPlan(Connection &ref, const string &sql, const string &dump_path = "",
                                         idx_t *elapsed = nullptr, unique_ptr<QueryResult> *result = nullptr) {
    auto stmts = ref.ExtractStatements(sql);
    if (stmts.size() != 1) return "(plan unavailable)\n";
    string tree;
    PlanTransaction txn(ref);
    auto prepared = make_shared_ptr<PreparedStatementData>(StatementType::SELECT_STATEMENT);
    prepared->unbound_statement = stmts[0]->Copy();
    ref.context->RunFunctionInTransaction([&] {
        Planner planner(*ref.context);
        planner.CreatePlan(std::move(stmts[0]));
        Optimizer optimizer(*planner.binder, *ref.context);
        auto logical = optimizer.Optimize(std::move(planner.plan));
        PhysicalPlanGenerator phys(*ref.context);
        auto &data = *prepared;
        data.names = planner.names;
        data.types = planner.types;
        data.physical_plan = phys.Plan(std::move(logical));
        if (!dump_path.empty() || !result) {
            std::ostringstream ss;
            dumpPlanTree(ss, data.physical_plan->Root());
            tree = ss.str();
        }
    });
    if (result) *result = execute(ref, prepared, *elapsed);
    txn.finish();
    if (!dump_path.empty()) {
        std::ofstream out(dump_path);
        out << tree;
    }
    return tree;
}

// The baseline and candidate share the physical executor and result sink.
// Both construct a fresh plan before starting the execution timer.
static unique_ptr<QueryResult> executeReference(Connection &ref, const string &sql, idx_t &elapsed,
                                                 const string &path, string *dump = nullptr) {
    unique_ptr<QueryResult> result;
    auto tree = dumpDuckDBPhysicalPlan(ref, sql, path, &elapsed, &result);
    if (dump) *dump = std::move(tree);
    if (!result || result->HasError()) throw std::runtime_error(result ? result->GetError() : "missing physical plan");
    return result;
}

idx_t benchmarkThreads() {
    auto setting = std::getenv("SUMMON_THREADS");
    if (!setting) return 1;
    auto n = std::stoi(setting);
    if (n < 1) throw std::runtime_error("SUMMON_THREADS must be positive");
    return idx_t(n);
}
#include "tpch.hpp"
#include "iceberg_v3.hpp"

void populate(Connection &con) {
    query(con, "SET threads=1");
    query(con, "CREATE TABLE decimals(k INTEGER,v DECIMAL(12,2), w DECIMAL(12,2))");
    query(con, "INSERT INTO decimals VALUES (1,1.23,0.05),(1,NULL,0.06),(2,NULL,NULL)");
    query(con, "CREATE TABLE wide(a INTEGER, b INTEGER, c INTEGER, d INTEGER, e INTEGER, f INTEGER)");
    query(con, "INSERT INTO wide VALUES (1,1,2,0,0,0),(1,1,2,1,1,1),(3,3,1,0,0,0),(NULL,1,2,0,0,0)");
    query(con, "CREATE TABLE t(a INTEGER, b VARCHAR)");
    query(con, "INSERT INTO t VALUES (1,'x'),(NULL,'y'),(1,'x'),(3,NULL)");
}

void test(lean_object *rewrite) {

    DuckDB db(nullptr), baseline(nullptr);
    installHook(db);
    Connection con(db), reference(baseline);
    populate(con);
    populate(reference);
    configure(con, reference);
    struct Case {
        string sql;
        idx_t nodes;
        idx_t hashes = 0, loops = 0, products = 0, averages = 0, scales = 0;
        bool expect_order_dp = false;
    };
    const Case cases[] = {
        {"SELECT y AS label,x,y AS again FROM (SELECT a AS x,b AS y FROM t)", 3},
        {"SELECT x,y,x FROM (SELECT y,x FROM (SELECT a AS x,b AS y FROM t))", 4},
        {"SELECT x,y FROM (SELECT a AS x,b AS y FROM t)", 3},
        {"SELECT y,x,y FROM (SELECT a AS x,b AS y FROM t WHERE a = length(b))", 4},
        {"SELECT y,x,y FROM (SELECT a AS x,b AS y FROM t WHERE a = length(b) OR a IS NULL) LIMIT 2 OFFSET 1",
         5},
        {"SELECT y,x,y FROM (SELECT a AS x,b AS y FROM t WHERE false)", 4},
        {"SELECT y,x,y FROM (SELECT l.a AS x,r.b AS y FROM t l JOIN t r ON l.a=r.a)", 5, 1},
        {"SELECT y,x,y FROM (SELECT i AS x, -i AS y FROM range(8193) r(i))", 3},
        {"SELECT y,x,y FROM (SELECT i AS x,i AS y FROM range(8193) r(i))", 3},
        {"SELECT y,x,y FROM (SELECT sum(a) AS x,count(*) AS y FROM t)", 4},
        {"SELECT x FROM (SELECT a+1 AS x FROM t)", 3},
        {"SELECT x+1 FROM (SELECT a AS x FROM t)", 3},
        {"SELECT a,b FROM t WHERE a > 0", 3},
        {"SELECT a FROM t WHERE a < 3 ORDER BY a", 4},
        {"SELECT a FROM t WHERE a >= 3 ORDER BY a", 4},
        {"SELECT a FROM t WHERE 1 <= a AND a <> 3 ORDER BY a", 4},
        {"SELECT a FROM t WHERE a IS DISTINCT FROM 1 ORDER BY a", 4},
        {"SELECT a FROM t WHERE a IS NOT DISTINCT FROM 1 ORDER BY a", 4},
        {"SELECT a FROM t WHERE a IS NOT NULL AND a IN (1,2,NULL) ORDER BY a", 4},
        {"SELECT a FROM t WHERE a NOT IN (1,2,NULL) ORDER BY a", 4},
        {"SELECT a,a=1,a<>1 FROM t ORDER BY a", 3},
        {"SELECT l.a,r.a FROM t l JOIN t r ON l.a<r.a ORDER BY l.a,r.a", 5, 0, 1},
        {"SELECT length(b),b FROM t WHERE b='x' OR b IS NULL", 3},
        {"SELECT length('é🌿'),length(b) FROM t", 2},
        {"SELECT l.a,m.b,r.a FROM t l JOIN t m ON l.a=m.a JOIN t r ON m.a=r.a ORDER BY l.a,m.b,r.a", 7, 2},
        {"SELECT l.a,m.b,r.a FROM t l,t m,t r WHERE m.a=r.a AND l.a=m.a ORDER BY l.a,m.b,r.a", 8, 2},
        {"SELECT l.a,r.b FROM t l JOIN t r ON l.a=r.a AND l.b=r.b ORDER BY l.a,r.b", 5, 1},
        {"SELECT a FROM t INTERSECT SELECT a FROM t", 6},
        {"SELECT a FROM t EXCEPT SELECT a FROM t", 6},
        {"SELECT count(DISTINCT a),min(a),max(a) FROM t", 3},
        {"SELECT b,a FROM t WHERE a=1 OR a IS NULL ORDER BY a DESC NULLS FIRST,b LIMIT 2 OFFSET 1", 5},
        {"SELECT a,count(*),sum(a) FROM t GROUP BY a ORDER BY a", 4},
        {"SELECT a FROM t UNION ALL SELECT a FROM t", 5},
        {"SELECT sum(a) FROM t UNION ALL SELECT sum(a) FROM t", 7},
        {"SELECT l.a,count(*) FROM t l JOIN t r ON l.a=r.a WHERE r.a>0 GROUP BY l.a ORDER BY l.a LIMIT 1", 8,
         1},
        {"SELECT l.a,r.b FROM t l JOIN t r ON l.a IS NOT DISTINCT FROM r.a ORDER BY l.a,r.b", 5, 0, 1},
        {"SELECT count(*) FROM t l CROSS JOIN t r", 5, 0, 0, 1},
        {"SELECT count(DISTINCT l.a) FROM t l CROSS JOIN t r", 5},
        {"SELECT k,avg(v),sum(v),avg(w) FROM decimals GROUP BY k ORDER BY k", 4, 0, 0, 0, 2},
        {"SELECT count(*) FROM range(10000) l CROSS JOIN range(10000) r", 5, 0, 0, 1},
        {"SELECT sum(a * 7) FROM t", 3, 0, 0, 0, 0, 1},
        {"SELECT sum(DISTINCT a * 7) FROM t", 3},
        {"SELECT sum(a * 7) FROM t WHERE a IS NULL", 4},
        {"SELECT a FROM t WHERE EXISTS (SELECT * FROM wide r WHERE r.a=t.a AND r.b<r.c) ORDER BY a", 8, 1},
        {"SELECT a FROM t WHERE NOT EXISTS (SELECT * FROM wide r WHERE r.a=t.a AND r.b<r.c) ORDER BY a", 8,
         1},
        {"SELECT a FROM t WHERE EXISTS (SELECT * FROM wide r WHERE r.a=t.a AND r.b<r.c) "
         "AND NOT EXISTS (SELECT * FROM wide s WHERE s.a=t.a AND s.b>s.c) ORDER BY a",
         12, 2, 0},
        {"SELECT a FROM t WHERE a NOT IN (SELECT a FROM wide) ORDER BY a", 7, 0, 1},
        {"SELECT lower(b) FROM t", 2},
        {"SELECT starts_with(lower(b),'x'),prefix(b,''),prefix('école','é') FROM t", 2},
        {"SELECT a FROM t WHERE starts_with(b,'x') ORDER BY a", 4},
        {"SELECT lower('ÉCOLE Σ'),upper('école σ'),upper(b) FROM t", 2},
        {"SELECT lower(b) FROM (SELECT a,b FROM t WHERE a>0)", 4},
        {"SELECT l.a,r.a FROM t l JOIN t r ON l.a+2=r.a ORDER BY l.a,r.a", 5, 0, 1},
        {"SELECT a,rank() OVER (ORDER BY a),dense_rank() OVER (ORDER BY a) FROM t ORDER BY a", 4},
        {"SELECT a,row_number() OVER (PARTITION BY b ORDER BY a) FROM t ORDER BY a,2", 4},
        {"SELECT l.a,r.a FROM t l FULL JOIN t r ON l.a=r.a ORDER BY l.a,r.a", 5, 0, 1},
        {"SELECT l.a,r.a FROM t l RIGHT JOIN t r ON l.a=r.a ORDER BY l.a,r.a", 5, 0, 1},
        {"SELECT DISTINCT a FROM t ORDER BY a", 4},
        {"WITH counts AS MATERIALIZED (SELECT a,count(*) n FROM t GROUP BY a) "
         "SELECT l.a,l.n,r.n FROM counts l JOIN counts r ON l.a=r.a ORDER BY l.a",
         9, 1},
        {"SELECT l.a,r.b FROM t l LEFT JOIN t r ON l.a=r.a ORDER BY l.a,r.b", 5, 1},
        {"SELECT l.a,r.b FROM t l LEFT JOIN t r ON l.a=r.a AND r.b='missing' ORDER BY l.a,r.b", 6, 1},
        {"SELECT l.a FROM t l SEMI JOIN t r ON l.a=r.a ORDER BY l.a", 5, 1},
        {"SELECT l.a FROM t l ANTI JOIN t r ON l.a=r.a ORDER BY l.a", 5, 1},
        {"SELECT l.a,r.a FROM t l JOIN t r ON l.a>r.a ORDER BY l.a,r.a", 5, 0, 1},
        {"SELECT l.a,r.a FROM t l CROSS JOIN t r ORDER BY l.a,r.a", 5},
        {"SELECT l.i,m.j,r.k FROM range(100) l(i) CROSS JOIN range(3) m(j) CROSS JOIN range(2) r(k) ORDER BY "
         "l.i,m.j,r.k",
         7, 0, 0, 0, 0, 0, true},
        {"SELECT l.a,r.b FROM t l JOIN t r ON l.a=r.a WHERE l.a>0 ORDER BY l.a,r.b LIMIT 2", 7, 1},
    };
    for (auto &c : cases) {
        TestInfo state{rewrite};
        auto info = &state;
        auto expected = query(reference, c.sql);
        unique_ptr<QueryResult> actual;
        try {
            actual = candidate(con, c.sql, state);
        } catch (const std::exception &e) {
            throw std::runtime_error(c.sql + " failed with " + e.what());
        }
        if (info->hooks != 1 || info->imported != c.nodes || !info->selected ||
            info->executed != info->selected || info->metrics.at(4) != c.hashes || info->hashes != c.hashes ||
            info->loops != c.loops || info->products != c.products || info->averages != c.averages ||
            info->scales != c.scales || (c.expect_order_dp && !info->metrics.at(6)) ||
            (c.hashes && !info->metrics.at(7))) {
            throw std::runtime_error(
                "unexpected path for " + c.sql + " " + " scales=" + std::to_string(info->scales) +
                " products=" + std::to_string(info->products) + " avg=" + std::to_string(info->averages) +
                " order_dp=" + std::to_string(info->metrics.at(6)) +
                " nodes=" + std::to_string(info->imported) +
                " hashes=" + std::to_string(info->metrics.empty() ? 0 : info->metrics.at(4)));
        }
        if (c.expect_order_dp || c.hashes == 2 || c.scales || c.products || c.averages) {
            std::cout << c.sql << "\n  rules=" << info->metrics[0] << " scheduled=" << info->metrics[1]
                      << " input=" << info->imported << " selected=" << info->selected
                      << " cost=" << info->metrics[2] << " eligible=" << info->metrics[3]
                      << " steps=" << info->metrics.at(5) << " order_dp=" << info->metrics.at(6)
                      << " physical=" << info->metrics.at(7) << " complete=" << info->metrics.at(8)
                      << " native_hash_joins=" << info->hashes << " count_products=" << info->products
                      << " scaled_sums=" << info->scales << " decimal_averages=" << info->averages
                      << std::endl;
        }
        if (actual->GetNames() != expected->GetNames() || actual->GetTypes() != expected->GetTypes() ||
            !actual->Equals(*expected))
            throw std::runtime_error("result mismatch for " + c.sql);
    }
    TestInfo rejected{rewrite};
    bool refused = false;
    try {
        candidate(con, "SELECT random() FROM t", rejected);
    } catch (const std::runtime_error &e) {
        refused = string(e.what()) == "volatile expression";
    }
    if (!refused || rejected.executed)
        throw std::runtime_error("volatile query should fail before execution");
    std::cout << DuckDB::LibraryVersion() << " " << std::size(cases) << " direct plans" << std::endl;
}
} // namespace

extern "C" lean_obj_res l_runDuckDB(lean_obj_arg rewrite, lean_obj_arg) {
    try {
        if (string(DuckDB::LibraryVersion()) != "v2.0.1") throw std::runtime_error("expected DuckDB v2.0.1");
        if (auto path = std::getenv("SUMMON_ICEBERG_V3"))
            benchmark_iceberg_v3(rewrite, path);
        else if (auto path = std::getenv("SUMMON_TPCH"))
            benchmark(rewrite, path);
        else
            test(rewrite);
        lean_dec(rewrite);
        return lean_io_result_mk_ok(lean_box(0));
    } catch (const std::exception &e) {
        lean_dec(rewrite);
        return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string(e.what())));
    }
}
