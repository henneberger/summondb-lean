#pragma once
#include "duckdb.hpp"
#include <lean/lean.h>
#include <chrono>

namespace summon_duckdb {
using namespace duckdb;
using Code = vector<idx_t>;
struct TestInfo {
    lean_object *rewrite;
    string path;
    idx_t binding = 0, planning = 0, lowering = 0, execution = 0;
    Code metrics;
    vector<std::pair<string, string>> layouts;
    idx_t imported = 0, selected = 0, hashes = 0, loops = 0, executed = 0, products = 0, averages = 0,
          scales = 0, pruned = 0, hooks = 0, scans = 0, limits = 0;
};

using Clock = std::chrono::steady_clock;
inline idx_t micros(Clock::time_point start) {
    return std::chrono::duration_cast<std::chrono::microseconds>(Clock::now() - start).count();
}

// Keep the catalog snapshot alive from binding through physical execution.
struct PlanTransaction {
    Connection &con;
    bool owned;
    explicit PlanTransaction(Connection &c) : con(c), owned(!c.context->HasActiveTransaction()) {
        if (owned) con.BeginTransaction();
    }
    ~PlanTransaction() {
        if (owned) {
            try { con.Rollback(); } catch (...) {}
        }
    }
    void finish() {
        if (owned) con.Commit();
        owned = false;
    }
};
unique_ptr<QueryResult> execute(Connection &con, shared_ptr<PreparedStatementData> data, idx_t &elapsed);
void installHook(DuckDB &db);
void dumpPlanTree(std::ostream &out, const PhysicalOperator &op, int indent = 0);
unique_ptr<QueryResult> candidate(Connection &con, const string &sql, TestInfo &info);
} // namespace summon_duckdb
