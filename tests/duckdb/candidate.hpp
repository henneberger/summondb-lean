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
    idx_t imported = 0, selected = 0, hashes = 0, loops = 0, executed = 0, products = 0, averages = 0,
          scales = 0, pruned = 0, hooks = 0, scans = 0, limits = 0;
};

using Clock = std::chrono::steady_clock;
inline idx_t micros(Clock::time_point start) {
    return std::chrono::duration_cast<std::chrono::microseconds>(Clock::now() - start).count();
}

unique_ptr<QueryResult> execute(ClientContext &ctx, PreparedStatementData &data);
void installHook(DuckDB &db);
void dumpPlanTree(std::ostream &out, const PhysicalOperator &op, int indent = 0);
unique_ptr<QueryResult> candidate(Connection &con, const string &sql, TestInfo &info);
} // namespace summon_duckdb
