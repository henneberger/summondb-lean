#include "candidate.hpp"
#if defined(__aarch64__)
#include <arm_neon.h>
#endif
#include "duckdb/catalog/catalog_entry/table_function_catalog_entry.hpp"
#include "duckdb/execution/execution_context.hpp"
#include <filesystem>
#include "duckdb/parser/tableref/table_function_ref.hpp"
#include "dense_sum.hpp"
#include "ordered_match.hpp"
#include "duckdb/storage/statistics/string_stats.hpp"
#include "duckdb/storage/statistics/node_statistics.hpp"
#include "duckdb/function/scalar/compressed_materialization_utils.hpp"
#include "duckdb/execution/expression_executor.hpp"
#include "duckdb/execution/operator/aggregate/physical_perfecthash_aggregate.hpp"
#include "duckdb/catalog/catalog_entry/aggregate_function_catalog_entry.hpp"
#include "duckdb/function/aggregate/distributive_functions.hpp"
#include "duckdb/planner/operator/logical_filter.hpp"
#include "duckdb/planner/operator/logical_materialized_cte.hpp"
#include "duckdb/planner/operator/logical_cteref.hpp"

#include "duckdb/planner/operator/logical_dependent_join.hpp"
#include "duckdb/execution/operator/join/physical_blockwise_nl_join.hpp"
#include "duckdb/planner/expression/bound_case_expression.hpp"
#include "duckdb/catalog/catalog_entry/table_catalog_entry.hpp"
#include "duckdb/parser/constraints/foreign_key_constraint.hpp"
#include "duckdb/parser/constraints/not_null_constraint.hpp"
#include "duckdb/parser/constraints/unique_constraint.hpp"
#include "duckdb/execution/reservoir_sample.hpp"
#include "duckdb/storage/statistics/numeric_stats.hpp"
#include "duckdb/planner/planner.hpp"
#include "duckdb/planner/planner_extension.hpp"
#include "duckdb/planner/operator/logical_get.hpp"
#include "duckdb/main/client_data.hpp"
#include "duckdb/main/client_context_state.hpp"
#include "duckdb/execution/operator/helper/physical_execute.hpp"
#include "duckdb/execution/operator/helper/physical_result_sink.hpp"
#include "duckdb/execution/operator/scan/physical_table_scan.hpp"
#include "duckdb/execution/operator/scan/physical_dummy_scan.hpp"
#include "duckdb/execution/operator/aggregate/physical_window.hpp"
#include "duckdb/execution/operator/aggregate/physical_ungrouped_aggregate.hpp"
#include "duckdb/execution/operator/aggregate/physical_hash_aggregate.hpp"
#include "duckdb/execution/operator/set/physical_union.hpp"
#include "duckdb/execution/operator/set/physical_cte.hpp"
#include "duckdb/execution/operator/scan/physical_column_data_scan.hpp"
#include "duckdb/main/prepared_statement_data.hpp"
#include "duckdb/main/buffered_data/simple_buffered_data.hpp"
#include <chrono>
#include <fstream>
#include "duckdb/planner/expression_iterator.hpp"
#include "duckdb/function/window_function.hpp"
#include "duckdb/planner/expression/bound_window_expression.hpp"
#include "duckdb/planner/operator/logical_projection.hpp"
#include "duckdb/planner/operator/logical_aggregate.hpp"
#include "duckdb/planner/operator/logical_comparison_join.hpp"
#include "duckdb/planner/operator/logical_limit.hpp"
#include "duckdb/planner/operator/logical_order.hpp"
#include "duckdb/planner/operator/logical_set_operation.hpp"
#include "duckdb/planner/operator/logical_distinct.hpp"
#include "duckdb/planner/expression/bound_aggregate_expression.hpp"
#include "duckdb/planner/expression/bound_cast_expression.hpp"
#include "duckdb/planner/expression/bound_columnref_expression.hpp"
#include "duckdb/planner/expression/bound_comparison_expression.hpp"
#include "duckdb/planner/expression/bound_conjunction_expression.hpp"
#include "duckdb/planner/expression/bound_constant_expression.hpp"
#include "duckdb/planner/expression/bound_operator_expression.hpp"
#include "duckdb/planner/expression/bound_reference_expression.hpp"
#include "duckdb/execution/column_binding_resolver.hpp"
// PhysicalPlan owns the operator arena. Only its allocation API is used.
#include "duckdb/execution/physical_plan_generator.hpp"
#include "duckdb/execution/operator/filter/physical_filter.hpp"
#include "duckdb/execution/operator/projection/physical_projection.hpp"
#include "duckdb/execution/operator/helper/physical_streaming_limit.hpp"
#include "duckdb/execution/operator/join/physical_hash_join.hpp"
#include "duckdb/execution/operator/join/physical_nested_loop_join.hpp"
#include "duckdb/execution/operator/join/physical_cross_product.hpp"
#include "duckdb/execution/operator/order/physical_order.hpp"
#include "duckdb/execution/operator/order/physical_top_n.hpp"
#include "duckdb/execution/operator/join/join_filter_pushdown.hpp"
#include "duckdb/planner/table_filter_set.hpp"
#include "duckdb/planner/filter/expression_filter.hpp"
#include "duckdb/planner/filter/table_filter_functions.hpp"
#include "duckdb/execution/operator/scan/physical_empty_result.hpp"
#include "duckdb/function/function_binder.hpp"
#include "duckdb/function/scalar/generic_common.hpp"
#include <lean/lean.h>
#include <algorithm>
#include <cstdlib>
#include <iostream>
#include <sstream>

namespace summon_duckdb {
using Program = vector<Code>;
using Bindings = vector<ColumnBinding>;
using Types = vector<LogicalType>;
using Expr = unique_ptr<Expression>;
using Op = LogicalOperatorType;
using E = ExpressionType;
using C = ExpressionClass;

struct Unsupported {
    string reason;
};

struct IcebergColumnEvidence {
    idx_t index = 0;
    idx_t distinct = 0;
    idx_t null_count = 0;
    bool has_lower = false;
    int64_t lower_num = 0;
    int64_t lower_den = 1;
    bool has_upper = false;
    int64_t upper_num = 0;
    int64_t upper_den = 1;
    idx_t avg_bytes = 0;
    bool is_unique = false;
};

struct IcebergForeignKeyEvidence {
    string child_table;
    idx_t child_col = 0;
    string parent_table;
    idx_t parent_col = 0;
};

struct IcebergEvidence {
    string table_name;
    string table_uuid;
    uint64_t snapshot_id = 0;
    idx_t format_version = 0;
    idx_t total_records = 0;
    idx_t delete_files = 0;
    idx_t equality_deletes = 0;
    idx_t position_deletes = 0;
    vector<IcebergColumnEvidence> columns;
    vector<vector<idx_t>> primary_keys;
    vector<IcebergForeignKeyEvidence> foreign_keys;
};

namespace {
struct JsonCursor {
    const string &s;
    size_t pos = 0;

    void ws() {
        while (pos < s.size() && (s[pos] == ' ' || s[pos] == '\t' || s[pos] == '\r' || s[pos] == '\n'))
            ++pos;
    }
    bool consume(char c) {
        ws();
        if (pos < s.size() && s[pos] == c) {
            ++pos;
            return true;
        }
        return false;
    }
    string parseString() {
        ws();
        if (pos >= s.size() || s[pos] != '"') throw std::runtime_error("invalid evidence JSON string");
        ++pos;
        string out;
        while (pos < s.size() && s[pos] != '"') {
            if (s[pos] == '\\' && pos + 1 < s.size()) {
                ++pos;
            }
            out.push_back(s[pos++]);
        }
        if (pos >= s.size()) throw std::runtime_error("unterminated evidence JSON string");
        ++pos;
        return out;
    }
    uint64_t parseUintOrNull() {
        ws();
        if (pos + 4 <= s.size() && s.compare(pos, 4, "null") == 0) {
            pos += 4;
            return 0;
        }
        if (pos < s.size() && s[pos] == '-') {
            ++pos;
            while (pos < s.size() && s[pos] >= '0' && s[pos] <= '9')
                ++pos;
            return 0;
        }
        uint64_t val = 0;
        bool any = false;
        while (pos < s.size() && s[pos] >= '0' && s[pos] <= '9') {
            val = val * 10 + uint64_t(s[pos++] - '0');
            any = true;
        }
        if (!any) throw std::runtime_error("invalid evidence JSON integer");
        return val;
    }
    bool parseIntOrNull(int64_t &out) {
        ws();
        if (pos + 4 <= s.size() && s.compare(pos, 4, "null") == 0) {
            pos += 4;
            out = 0;
            return false;
        }
        bool neg = false;
        if (pos < s.size() && s[pos] == '-') {
            neg = true;
            ++pos;
        }
        uint64_t val = 0;
        bool any = false;
        while (pos < s.size() && s[pos] >= '0' && s[pos] <= '9') {
            val = val * 10 + uint64_t(s[pos++] - '0');
            any = true;
        }
        if (!any) throw std::runtime_error("invalid evidence JSON signed integer");
        out = neg ? -int64_t(val) : int64_t(val);
        return true;
    }
    bool parseBool() {
        ws();
        if (pos + 4 <= s.size() && s.compare(pos, 4, "true") == 0) {
            pos += 4;
            return true;
        }
        if (pos + 5 <= s.size() && s.compare(pos, 5, "false") == 0) {
            pos += 5;
            return false;
        }
        throw std::runtime_error("invalid evidence JSON boolean");
    }
    vector<idx_t> parseUintArray() {
        if (!consume('[')) throw std::runtime_error("expected '[' in evidence JSON");
        vector<idx_t> out;
        if (!consume(']')) {
            do {
                out.push_back(parseUintOrNull());
            } while (consume(','));
            if (!consume(']')) throw std::runtime_error("expected ']' in evidence JSON");
        }
        return out;
    }
    void skipValue() {
        ws();
        if (pos >= s.size()) return;
        if (s[pos] == '"') {
            (void)parseString();
        } else if (s[pos] == '{') {
            ++pos;
            if (!consume('}')) {
                do {
                    (void)parseString();
                    consume(':');
                    skipValue();
                } while (consume(','));
                consume('}');
            }
        } else if (s[pos] == '[') {
            ++pos;
            if (!consume(']')) {
                do {
                    skipValue();
                } while (consume(','));
                consume(']');
            }
        } else {
            while (pos < s.size() && s[pos] != ',' && s[pos] != '}' && s[pos] != ']' &&
                   s[pos] != ' ' && s[pos] != '\t' && s[pos] != '\r' && s[pos] != '\n')
                ++pos;
        }
    }
};

#include "iceberg_layouts.hpp"

const unordered_map<string, IcebergEvidence> &loadIcebergEvidence(const string &path) {
    static string cached_path;
    static unordered_map<string, IcebergEvidence> cached_map;
    if (cached_path == path) return cached_map;
    std::ifstream f(path);
    if (!f) throw std::runtime_error("cannot open SUMMON_ICEBERG_EVIDENCE: " + path);
    std::ostringstream ss;
    ss << f.rdbuf();
    string content = ss.str();
    unordered_map<string, IcebergEvidence> parsed;
    JsonCursor cur{content};
    if (!cur.consume('{')) throw std::runtime_error("evidence JSON must be an object");
    if (!cur.consume('}')) {
        do {
            string table = cur.parseString();
            if (!cur.consume(':')) throw std::runtime_error("expected ':' in evidence JSON");
            if (!cur.consume('{')) throw std::runtime_error("expected table object in evidence JSON");
            IcebergEvidence ev;
            ev.table_name = table;
            if (!cur.consume('}')) {
                do {
                    string key = cur.parseString();
                    if (!cur.consume(':')) throw std::runtime_error("expected ':' in table object");
                    if (key == "table_uuid")
                        ev.table_uuid = cur.parseString();
                    else if (key == "snapshot_id")
                        ev.snapshot_id = cur.parseUintOrNull();
                    else if (key == "format_version")
                        ev.format_version = cur.parseUintOrNull();
                    else if (key == "total_records")
                        ev.total_records = cur.parseUintOrNull();
                    else if (key == "delete_files")
                        ev.delete_files = cur.parseUintOrNull();
                    else if (key == "equality_deletes")
                        ev.equality_deletes = cur.parseUintOrNull();
                    else if (key == "position_deletes")
                        ev.position_deletes = cur.parseUintOrNull();
                    else if (key == "columns") {
                        if (!cur.consume('[')) throw std::runtime_error("expected '[' for columns");
                        if (!cur.consume(']')) {
                            do {
                                if (!cur.consume('{'))
                                    throw std::runtime_error("expected '{' for column object");
                                IcebergColumnEvidence col;
                                if (!cur.consume('}')) {
                                    do {
                                        string ck = cur.parseString();
                                        if (!cur.consume(':'))
                                            throw std::runtime_error("expected ':' in column object");
                                        if (ck == "index")
                                            col.index = cur.parseUintOrNull();
                                        else if (ck == "distinct")
                                            col.distinct = cur.parseUintOrNull();
                                        else if (ck == "null_count")
                                            col.null_count = cur.parseUintOrNull();
                                        else if (ck == "lower_num")
                                            col.has_lower = cur.parseIntOrNull(col.lower_num);
                                        else if (ck == "lower_den") {
                                            int64_t d = 1;
                                            if (cur.parseIntOrNull(d)) col.lower_den = d;
                                        } else if (ck == "upper_num")
                                            col.has_upper = cur.parseIntOrNull(col.upper_num);
                                        else if (ck == "upper_den") {
                                            int64_t d = 1;
                                            if (cur.parseIntOrNull(d)) col.upper_den = d;
                                        } else if (ck == "avg_bytes")
                                            col.avg_bytes = cur.parseUintOrNull();
                                        else if (ck == "is_unique")
                                            col.is_unique = cur.parseBool();
                                        else
                                            cur.skipValue();
                                    } while (cur.consume(','));
                                    if (!cur.consume('}'))
                                        throw std::runtime_error("expected '}' in column object");
                                }
                                ev.columns.push_back(std::move(col));
                            } while (cur.consume(','));
                            if (!cur.consume(']')) throw std::runtime_error("expected ']' for columns");
                        }
                    } else if (key == "primary_keys") {
                        if (!cur.consume('[')) throw std::runtime_error("expected '[' for primary_keys");
                        if (!cur.consume(']')) {
                            do {
                                ev.primary_keys.push_back(cur.parseUintArray());
                            } while (cur.consume(','));
                            if (!cur.consume(']')) throw std::runtime_error("expected ']' for primary_keys");
                        }
                    } else if (key == "foreign_keys") {
                        if (!cur.consume('[')) throw std::runtime_error("expected '[' for foreign_keys");
                        if (!cur.consume(']')) {
                            do {
                                if (!cur.consume('{'))
                                    throw std::runtime_error("expected '{' for foreign_key object");
                                IcebergForeignKeyEvidence fk;
                                if (!cur.consume('}')) {
                                    do {
                                        string fk_key = cur.parseString();
                                        if (!cur.consume(':'))
                                            throw std::runtime_error("expected ':' in foreign_key object");
                                        if (fk_key == "child_table")
                                            fk.child_table = cur.parseString();
                                        else if (fk_key == "child_col")
                                            fk.child_col = cur.parseUintOrNull();
                                        else if (fk_key == "parent_table")
                                            fk.parent_table = cur.parseString();
                                        else if (fk_key == "parent_col")
                                            fk.parent_col = cur.parseUintOrNull();
                                        else
                                            cur.skipValue();
                                    } while (cur.consume(','));
                                    if (!cur.consume('}'))
                                        throw std::runtime_error("expected '}' in foreign_key object");
                                }
                                ev.foreign_keys.push_back(std::move(fk));
                            } while (cur.consume(','));
                            if (!cur.consume(']')) throw std::runtime_error("expected ']' for foreign_keys");
                        }
                    } else
                        cur.skipValue();
                } while (cur.consume(','));
                if (!cur.consume('}')) throw std::runtime_error("expected '}' in table object");
            }
            parsed[std::move(table)] = std::move(ev);
        } while (cur.consume(','));
        if (!cur.consume('}')) throw std::runtime_error("expected '}' in evidence JSON");
    }
    cached_path = path;
    cached_map = std::move(parsed);
    return cached_map;
}

const IcebergEvidence *lookupIcebergEvidence(const LogicalGet &g) {
    const char *env = std::getenv("SUMMON_ICEBERG_EVIDENCE");
    if (!env || !*env) return nullptr;
    if (g.function.GetName() != "iceberg_scan") return nullptr;
    if (g.parameters.empty() || g.parameters[0].IsNull() ||
        g.parameters[0].type().id() != LogicalTypeId::VARCHAR)
        return nullptr;
    const auto &table_map = loadIcebergEvidence(env);
    string p = g.parameters[0].GetValue<string>();
    while (!p.empty() && (p.back() == '/' || p.back() == '\\'))
        p.pop_back();
    auto slash = p.find_last_of("/\\");
    string name = (slash == string::npos) ? p : p.substr(slash + 1);
    auto it = table_map.find(name);
    return it == table_map.end() ? nullptr : &it->second;
}
} // namespace
template <class T, class F> lean_object *list(const vector<T> &items, F encode) {
    auto xs = lean_box(0);
    for (auto it = items.rbegin(); it != items.rend(); ++it) {
        auto cell = lean_alloc_ctor(1, 2, 0);
        lean_ctor_set(cell, 0, encode(*it));
        lean_ctor_set(cell, 1, xs);
        xs = cell;
    }
    return xs;
}

Program optimize(TestInfo &info, const Program &input) {
    auto wire =
        list(input, [](const Code &c) { return list(c, [](idx_t n) { return lean_usize_to_nat(n); }); });
    lean_inc(info.rewrite);
    auto result = lean_apply_1(info.rewrite, wire);
    if (lean_is_scalar(result)) throw Unsupported{"optimizer validation or export"};
    Program out;
    for (auto xs = lean_ctor_get(result, 0); !lean_is_scalar(xs); xs = lean_ctor_get(xs, 1)) {
        out.emplace_back();
        for (auto ns = lean_ctor_get(xs, 0); !lean_is_scalar(ns); ns = lean_ctor_get(ns, 1)) {
            out.back().push_back(lean_usize_of_nat(lean_ctor_get(ns, 0)));
        }
    }
    lean_dec(result);
    info.metrics = out.at(0);
    out.erase(out.begin());
    return out;
}

void append(Code &out, const Code &xs) { out.insert(out.end(), xs.begin(), xs.end()); }

idx_t type_code(const LogicalType &t) {
    switch (t.id()) {
    case LogicalTypeId::DATE:
        return 3;
    case LogicalTypeId::DECIMAL:
    case LogicalTypeId::DOUBLE:
    case LogicalTypeId::INTEGER:
    case LogicalTypeId::BIGINT:
    case LogicalTypeId::HUGEINT:
        return 0;
    case LogicalTypeId::VARCHAR:
        return 1;
    case LogicalTypeId::BOOLEAN:
        return 2;
    default:
        throw Unsupported{"type " + t.ToString()};
    }
}

idx_t column(const Expression &e, const Bindings &bindings) {
    if (e.GetExpressionClass() == C::BOUND_REF) return e.Cast<BoundReferenceExpression>().Index();
    if (e.GetExpressionClass() != C::BOUND_COLUMN_REF) throw Unsupported{e.ToString()};
    auto &ref = e.Cast<BoundColumnRefExpression>();
    auto it = std::find(bindings.begin(), bindings.end(), ref.Binding());
    if (ref.Depth() > 1 || it == bindings.end()) throw Unsupported{"correlated column"};
    return it - bindings.begin();
}

void signedNumber(Code &out, int64_t n) { append(out, {n < 0, n < 0 ? idx_t(0) - idx_t(n) : idx_t(n)}); }
void literal(Code &out, const Value &v) {
    if (v.IsNull()) {
        out.push_back(14);
        return;
    }
    switch (v.type().id()) {
    case LogicalTypeId::DATE:
        out.push_back(12);
        signedNumber(out, v.GetValue<date_t>().days);
        return;
    case LogicalTypeId::DECIMAL: {
        auto width = DecimalType::GetWidth(v.type()), scale = DecimalType::GetScale(v.type());

        append(out, {13, width, scale});
        int64_t n = width > 18   ? Hugeint::Cast<int64_t>(v.GetValueUnsafe<hugeint_t>())
                    : width <= 4 ? v.GetValueUnsafe<int16_t>()
                    : width <= 9 ? v.GetValueUnsafe<int32_t>()
                                 : v.GetValueUnsafe<int64_t>();
        signedNumber(out, n);
        return;
    }
    case LogicalTypeId::BOOLEAN:
        append(out, {11, v.GetValue<bool>()});
        return;
    case LogicalTypeId::VARCHAR: {
        auto str = v.GetValue<string>();
        append(out, {7, str.size()});
        for (unsigned char byte : str)
            out.push_back(byte);
        return;
    }
    case LogicalTypeId::BIGINT:
    case LogicalTypeId::INTEGER: {
        int64_t n = v.GetValue<int64_t>();
        append(out, {n < 0 ? 4u : 1u, n < 0 ? idx_t(0) - idx_t(n) : idx_t(n)});
        return;
    }
    default:
        throw Unsupported{"literal " + v.type().ToString()};
    }
}

void emitEvidenceBound(Code &out, const LogicalType &t, bool has_val, int64_t num, int64_t den) {
    if (!has_val || den <= 0) {
        out.push_back(14);
        return;
    }
    if (t.id() == LogicalTypeId::DATE && den == 1) {
        out.push_back(12);
        signedNumber(out, num);
        return;
    }
    if (den == 1) {
        append(out, {num < 0 ? 4u : 1u, num < 0 ? idx_t(0) - idx_t(num) : idx_t(num)});
        return;
    }
    __int128 p10 = 1;
    for (idx_t s = 1; s <= 18; ++s) {
        p10 *= 10;
        if (p10 % den == 0) {
            __int128 scaled = __int128(num) * (p10 / den);
            if (scaled >= std::numeric_limits<int64_t>::min() &&
                scaled <= std::numeric_limits<int64_t>::max()) {
                append(out, {13, 18, s});
                signedNumber(out, int64_t(scaled));
                return;
            }
            break;
        }
    }
    __int128 scaled = (__int128(num) * 1000000) / den;
    append(out, {13, 18, 6});
    signedNumber(out, int64_t(scaled));
}

Code statistics(LogicalGet &g, ClientContext &ctx, idx_t id, idx_t rows, const string &path, Program &profiles) {
    auto &ids = g.GetColumnIds();
    Code out{90, id, ids.size()};
    const IcebergEvidence *ice = (g.GetTable() == nullptr) ? lookupIcebergEvidence(g) : nullptr;
    for (auto &col : ids) {
        auto slot = idx_t(&col - &ids[0]);
        if (!col.IsVirtualColumn() && g.GetColumnType(col) == LogicalType::DECIMAL(15, 2))
            profiles.push_back({95, id, slot, 0, 0, 3});
        if (ice && !ice->columns.empty() && !col.IsVirtualColumn()) {
            auto idx = col.GetPrimaryIndex();
            const IcebergColumnEvidence *ec = nullptr;
            if (idx < ice->columns.size() && ice->columns[idx].index == idx)
                ec = &ice->columns[idx];
            else {
                for (auto &c : ice->columns) {
                    if (c.index == idx) {
                        ec = &c;
                        break;
                    }
                }
            }
            auto col_type = g.GetColumnType(col);
            out.push_back(ec ? ec->distinct : 0);
            out.push_back((ec && ec->avg_bytes > 0) ? ec->avg_bytes : GetTypeIdSize(col_type.InternalType()));
            if (ec) {
                if (col_type == LogicalType::BIGINT && ec->has_lower && ec->has_upper &&
                    ec->lower_den == 1 && ec->upper_den == 1 &&
                    ec->lower_num >= 0 && ec->upper_num >= ec->lower_num)
                    profiles.push_back({95, id, slot, idx_t(ec->lower_num), idx_t(ec->upper_num), 2});
                emitEvidenceBound(out, col_type, ec->has_lower, ec->lower_num, ec->lower_den);
                emitEvidenceBound(out, col_type, ec->has_upper, ec->upper_num, ec->upper_den);
            } else {
                append(out, {14, 14});
            }
            continue;
        }
        unique_ptr<BaseStatistics> stats;
        if (!col.IsVirtualColumn()) {
            if (g.function.statistics_extended) {
                TableFunctionGetStatisticsInput input(g.bind_data.get(), col);
                stats = g.function.statistics_extended(ctx, input);
            } else if (g.function.statistics)
                stats = g.function.statistics(ctx, g.bind_data.get(), col.GetPrimaryIndex());
        }
        // Restrict the compact encoding to nonempty one-byte ASCII keys.
        // Obtain the code range from the same encoder used by the aggregate.
        if (stats && g.GetTable() && g.GetColumnType(col) == LogicalType::VARCHAR &&
            stats->GetStatsType() == StatisticsType::STRING_STATS && StringStats::HasMinMax(*stats) &&
            StringStats::HasMaxStringLength(*stats) && StringStats::MaxStringLength(*stats) == 1) {
            auto lo = StringStats::Min(*stats), hi = StringStats::Max(*stats);
            if (lo.size() == 1 && hi.size() == 1 && lo[0] > 0 && (unsigned char)hi[0] < 128) {
                auto encoded = [&](const string &bound) {
                    vector<Expr> args;
                    args.push_back(make_uniq<BoundConstantExpression>(Value(bound)));
                    BoundFunctionExpression expr(
                        BoundScalarFunction(CMStringCompressFun::GetFunction(LogicalType::UTINYINT)),
                        std::move(args), nullptr);
                    return ExpressionExecutor::EvaluateScalar(ctx, expr).GetValue<uint8_t>();
                };
                profiles.push_back({95, id, idx_t(&col - &ids[0]), encoded(lo), encoded(hi)});
            }
        }
        out.push_back(stats ? stats->GetDistinctCount() : 0);
        out.push_back(GetTypeIdSize(g.GetColumnType(col).InternalType()));
        if (stats && stats->GetStatsType() == StatisticsType::NUMERIC_STATS &&
            NumericStats::HasMinMax(*stats)) {
            if (g.GetTable() && g.GetColumnType(col) == LogicalType::BIGINT) {
                auto lo = NumericStats::Min(*stats).GetValue<int64_t>();
                auto hi = NumericStats::Max(*stats).GetValue<int64_t>();
                if (lo >= 0 && hi >= lo)
                    profiles.push_back({95, id, slot, idx_t(lo), idx_t(hi), 2});
            }
            if (g.GetTable() && g.GetColumnType(col).id() == LogicalTypeId::DATE) {
                auto lo = NumericStats::Min(*stats).GetValue<date_t>();
                auto hi = NumericStats::Max(*stats).GetValue<date_t>();
                if (lo.IsFinite() && hi.IsFinite() && Date::ExtractYear(lo) > 0)
                    profiles.push_back({95, id, idx_t(&col - &ids[0]), idx_t(Date::ExtractYear(lo)),
                                        idx_t(Date::ExtractYear(hi)), 1});
            }
            literal(out, NumericStats::Min(*stats));
            literal(out, NumericStats::Max(*stats));
        } else
            append(out, {14, 14});
    }
    // Diagnostics omit sampled row values.
    if (!path.empty()) {
        std::ofstream log(path + ".stats", std::ios::app);
        log << "scan " << id << " rows " << rows << " columns " << ids.size() << " ndv/bytes/min/max ";
        for (idx_t i = 3; i < out.size(); ++i)
            log << out[i] << " ";
        log << "\n";
    }
    auto count = out.size();
    out.push_back(0);
    auto table = g.GetTable();
    if (!table || !rows || std::any_of(ids.begin(), ids.end(), [](auto &c) { return c.IsVirtualColumn(); }))
        return out;
    auto sample = table->GetSample();
    while (sample && out[count] < 128) {
        auto chunk = sample->GetChunk();
        if (!chunk || !chunk->size()) break;
        for (idx_t r = 0; r < chunk->size() && out[count] < 128; ++r) {
            for (auto &col : ids) {
                auto i = col.GetPrimaryIndex();
                if (i >= chunk->ColumnCount() || chunk->data[i].GetType() != g.GetColumnType(col)) {
                    out.resize(count + 1);
                    out[count] = 0;
                    return out;
                }
                literal(out, chunk->GetValue(i, r));
            }
            ++out[count];
        }
    }
    return out;
}

void scalar(Code &out, const Expression &e, const Bindings &b) {
    switch (e.GetExpressionClass()) {
    case C::BOUND_COLUMN_REF:
    case C::BOUND_REF:
        append(out, {0, column(e, b)});
        return;
    case C::BOUND_CONSTANT:
        literal(out, e.Cast<BoundConstantExpression>().GetValue());
        return;
    case C::BOUND_CASE: {
        auto &c = e.Cast<BoundCaseExpression>();
        if (c.CaseChecks().size() != 1 || type_code(e.GetReturnType()) != 0) break;
        out.push_back(23);
        scalar(out, *c.CaseChecks()[0].when_expr, b);
        scalar(out, *c.CaseChecks()[0].then_expr, b);
        scalar(out, c.Else(), b);
        return;
    }
    case C::BOUND_CONJUNCTION: {
        auto &args = e.Cast<BoundConjunctionExpression>().GetChildren();
        append(out, {27, idx_t(e.GetExpressionType()), args.size()});
        for (auto &arg : args)
            scalar(out, *arg, b);
        return;
    }
    case C::BOUND_FUNCTION: {
        auto &f = e.Cast<BoundFunctionExpression>();
        auto &name = f.Function().GetName();
        if (BoundComparisonExpression::IsComparison(e)) {
            append(out, {27, idx_t(e.GetExpressionType())});
            scalar(out, BoundComparisonExpression::Left(f), b);
            scalar(out, BoundComparisonExpression::Right(f), b);
            return;
        }
        if (name == "~~" || name == "!~~" || name == "year" || name == "/") {
            out.push_back(name == "year" ? 16 : name == "/" ? 18 : name == "!~~" ? 28 : 15);
            for (auto &arg : f.GetChildren())
                scalar(out, *arg, b);
            return;
        }
        if (name == "substring" && f.GetChildren().size() == 3) {
            out.push_back(24);
            for (idx_t i = 1; i <= 2; ++i) {
                const Expression *arg = f.GetChildren()[i].get();
                if (BoundCastExpression::IsCast(*arg))
                    arg = &BoundCastExpression::Child(arg->Cast<BoundFunctionExpression>());
                if (arg->GetExpressionClass() != C::BOUND_CONSTANT) throw Unsupported{"dynamic substring"};
                auto n = arg->Cast<BoundConstantExpression>().GetValue().GetValue<int64_t>();
                if (n < 1) throw Unsupported{"negative substring"};
                out.push_back(n);
            }
            scalar(out, *f.GetChildren()[0], b);
            return;
        }
        if (BoundCastExpression::IsCast(f)) {
            auto &arg = BoundCastExpression::Child(f);
            auto target = e.GetReturnType().id();
            if (target == LogicalTypeId::DOUBLE && type_code(arg.GetReturnType()) == 0) {
                out.push_back(25);
                scalar(out, arg, b);
                return;
            }
            if (target == LogicalTypeId::DECIMAL && arg.GetExpressionClass() != C::BOUND_CONSTANT &&
                type_code(arg.GetReturnType()) == 0) {
                append(out, {26, DecimalType::GetWidth(e.GetReturnType()),
                             DecimalType::GetScale(e.GetReturnType())});
                scalar(out, arg, b);
                return;
            }
            if (arg.GetExpressionClass() == C::BOUND_CONSTANT &&
                (target == LogicalTypeId::DATE || target == LogicalTypeId::DECIMAL ||
                 target == LogicalTypeId::VARCHAR)) {
                literal(out, arg.Cast<BoundConstantExpression>().GetValue().DefaultCastAs(e.GetReturnType()));
                return;
            }
            if (arg.GetExpressionClass() == C::BOUND_CONSTANT && target == LogicalTypeId::INTEGER) {
                auto &v = arg.Cast<BoundConstantExpression>().GetValue();
                if (v.IsNull()) {
                    literal(out, v);
                    return;
                }
                int64_t n = v.GetValue<int32_t>();
                append(out, {n < 0 ? 4u : 1u, idx_t(std::abs(n))});
                return;
            }
            if (target == LogicalTypeId::BIGINT && arg.GetReturnType().id() == LogicalTypeId::INTEGER) {
                out.push_back(6);
                scalar(out, arg, b);
                return;
            }
            if (arg.GetReturnType() == e.GetReturnType() ||
                (target == LogicalTypeId::DECIMAL && arg.GetReturnType().id() == LogicalTypeId::DECIMAL &&
                 DecimalType::GetScale(e.GetReturnType()) == DecimalType::GetScale(arg.GetReturnType()) &&
                 DecimalType::GetWidth(e.GetReturnType()) > DecimalType::GetWidth(arg.GetReturnType()))) {
                scalar(out, arg, b);
                return;
            }
            break;
        }
        if ((name == "length" || name == "lower" || name == "upper") && f.GetChildren().size() == 1 &&
            f.GetChildren()[0]->GetReturnType().id() == LogicalTypeId::VARCHAR) {
            out.push_back(name == "length" ? 5 : name == "lower" ? 8 : 9);
            scalar(out, *f.GetChildren()[0], b);
            return;
        }
        if ((name == "prefix" || name == "starts_with") && f.GetChildren().size() == 2 &&
            f.GetChildren()[0]->GetReturnType() == LogicalType::VARCHAR &&
            f.GetChildren()[1]->GetReturnType() == LogicalType::VARCHAR) {
            out.push_back(10);
            for (auto &arg : f.GetChildren())
                scalar(out, *arg, b);
            return;
        }
        if (name == "-" && f.GetChildren().size() == 2) {
            out.push_back(17);
            scalar(out, *f.GetChildren()[0], b);
            scalar(out, *f.GetChildren()[1], b);
            return;
        }
        if (name == "-" && f.GetChildren().size() == 1) {
            out.push_back(29);
            scalar(out, *f.GetChildren()[0], b);
            return;
        }
        if ((name != "+" && name != "*") || f.GetChildren().size() != 2) break;
        out.push_back(name == "+" ? 2 : 3);
        for (auto &child : f.GetChildren())
            scalar(out, *child, b);
        return;
    }
    default:
        break;
    }
    throw Unsupported{"scalar " + e.ToString()};
}

void boundComparison(Code &out, E op, const Expression &lhs, const Expression &rhs, const Bindings &cols) {
    append(out, {9, idx_t(op)});
    scalar(out, lhs, cols);
    scalar(out, rhs, cols);
}

void predicate(Code &out, const Expression &e, const Bindings &b) {
    if (BoundComparisonExpression::IsComparison(e)) {
        auto &f = e.Cast<BoundFunctionExpression>();
        boundComparison(out, e.GetExpressionType(), BoundComparisonExpression::Left(f),
                        BoundComparisonExpression::Right(f), b);
    } else if (e.GetExpressionType() == E::COMPARE_IN || e.GetExpressionType() == E::COMPARE_NOT_IN) {
        auto &args = e.Cast<BoundOperatorExpression>().GetChildren();
        append(out, {9, idx_t(e.GetExpressionType()), args.size()});
        for (auto &arg : args)
            scalar(out, *arg, b);
    } else if (e.GetExpressionClass() == C::BOUND_CONJUNCTION) {
        auto &args = e.Cast<BoundConjunctionExpression>().GetChildren();
        append(out, {9, idx_t(e.GetExpressionType()), args.size()});
        for (auto &arg : args)
            predicate(out, *arg, b);
    } else if (e.GetExpressionClass() == C::BOUND_CONSTANT &&
               !e.Cast<BoundConstantExpression>().GetValue().IsNull()) {
        out.push_back(e.Cast<BoundConstantExpression>().GetValue().GetValue<bool>());
    } else if (e.GetExpressionType() == E::OPERATOR_IS_NULL ||
               e.GetExpressionType() == E::OPERATOR_IS_NOT_NULL) {
        append(out, {9, idx_t(e.GetExpressionType())});
        scalar(out, *e.Cast<BoundOperatorExpression>().GetChildren().at(0), b);
    } else if (e.GetExpressionType() == E::OPERATOR_NOT) {
        append(out, {9, idx_t(e.GetExpressionType())});
        predicate(out, *e.Cast<BoundOperatorExpression>().GetChildren().at(0), b);
    } else if (e.GetReturnType() == LogicalType::BOOLEAN) {
        out.push_back(10);
        scalar(out, e, b);
    } else
        throw Unsupported{"predicate " + e.ToString()};
}

void aggregate(Code &out, LogicalAggregate &a, const Bindings &b) {
    if (!a.grouping_functions.empty() || a.grouping_sets.size() > 1 ||
        (!a.grouping_sets.empty() && a.grouping_sets[0].size() != a.groups.size()))
        throw Unsupported{"grouping sets"};
    out.push_back(a.groups.size());
    for (auto &e : a.groups)
        scalar(out, *e, b);
    out.push_back(a.expressions.size());
    for (auto &e : a.expressions) {
        auto &call = e->Cast<BoundAggregateExpression>();
        auto &name = call.Function().GetName();
        if (call.GetOrderBys()) throw Unsupported{"ordered aggregate"};
        out.push_back(call.IsDistinct());
        if (name == "count_star")
            out.push_back(0);
        else if (name == "count")
            out.push_back(1);
        else if (name == "sum")
            out.push_back(2);
        else if (name == "min")
            out.push_back(3);
        else if (name == "avg")
            out.push_back(5);
        else if (name == "max")
            out.push_back(4);
        else
            throw Unsupported{"aggregate " + e->ToString()};
        for (auto &arg : call.GetChildren())
            scalar(out, *arg, b);
        if (call.GetFilter())
            predicate(out, *call.GetFilter(), b);
        else
            out.push_back(1);
    }
}

struct Import {
    struct ScanRecord {
        idx_t scan_id;
        const IcebergEvidence *ev;
        vector<ColumnIndex> col_ids;
        const TableCatalogEntry *table = nullptr;

        idx_t findColPos(idx_t table_col) const {
            for (idx_t pos = 0; pos < col_ids.size(); ++pos) {
                if (!col_ids[pos].IsVirtualColumn() && col_ids[pos].GetPrimaryIndex() == table_col)
                    return pos;
            }
            return DConstants::INVALID_INDEX;
        }
    };

    string path;
    Program code, profiles;
    IcebergLayouts layouts;
    vector<LogicalOperator *> nodes;
    vector<ScanRecord> iceberg_scans, native_scans;
    unordered_map<string, vector<idx_t>> iceberg_by_table;
    unordered_map<string, idx_t> scan_key_to_id;

    // Only declared constraints on complete native table scans. Skip generated
    // columns so logical, physical and scan column IDs share the same numbering.
    // Neither an estimated cardinality nor a distinct count certifies a key.
    void emitNativeConstraints() {
        for (const auto &scan : native_scans) {
            const auto &table = *scan.table;
            // Query-local identity, independent of names and requested layout.
            // Lean decides whether another layout covers this scan.
            auto first = std::find_if(native_scans.begin(), native_scans.end(),
                                      [&](const ScanRecord &s) { return s.table == scan.table; });
            Code layout{94, scan.scan_id, first->scan_id};
            for (const auto &col : scan.col_ids) layout.push_back(col.GetPrimaryIndex());
            profiles.push_back(std::move(layout));
            Code nonnull{97, scan.scan_id};
            for (const auto &constraint : table.GetConstraints()) {
                if (constraint->type == ConstraintType::NOT_NULL) {
                    auto pos = scan.findColPos(constraint->Cast<NotNullConstraint>().index.index);
                    if (pos != DConstants::INVALID_INDEX) nonnull.push_back(pos);
                } else if (constraint->type == ConstraintType::UNIQUE) {
                    auto &key = constraint->Cast<UniqueConstraint>();
                    if (!key.IsPrimaryKey()) continue;
                    auto cols = key.GetLogicalIndexes(table.GetColumns());
                    Code pk{98, scan.scan_id};
                    for (auto col : cols) {
                        auto pos = scan.findColPos(col.index);
                        if (pos != DConstants::INVALID_INDEX) pk.push_back(pos);
                    }
                    if (!cols.empty() && pk.size() == cols.size() + 2) profiles.push_back(std::move(pk));
                } else if (constraint->type == ConstraintType::FOREIGN_KEY) {
                    const auto &fk = constraint->Cast<ForeignKeyConstraint>().info;
                    // A composite FK cannot be decomposed into independent nullable FKs.
                    if (!fk.IsAppendConstraint() || fk.fk_keys.size() != 1 || fk.pk_keys.size() != 1) continue;
                    auto child = scan.findColPos(fk.fk_keys.front().index);
                    if (child == DConstants::INVALID_INDEX) continue;
                    for (const auto &parent : native_scans) {
                        const auto &target = *parent.table;
                        if (&target.catalog != &table.catalog || target.schema.name != fk.schema ||
                            target.name != fk.table) continue;
                        auto pos = parent.findColPos(fk.pk_keys.front().index);
                        if (pos != DConstants::INVALID_INDEX)
                            profiles.push_back({99, scan.scan_id, child, parent.scan_id, pos});
                    }
                }
            }
            if (nonnull.size() > 2) profiles.push_back(std::move(nonnull));
        }
    }

    void emitIcebergForeignKeys() {
        for (const auto &child : iceberg_scans) {
            for (const auto &fk : child.ev->foreign_keys) {
                auto cpos = child.findColPos(fk.child_col);
                if (cpos == DConstants::INVALID_INDEX) continue;
                auto it = iceberg_by_table.find(fk.parent_table);
                if (it == iceberg_by_table.end()) continue;
                for (auto pidx : it->second) {
                    const auto &parent = iceberg_scans[pidx];
                    auto ppos = parent.findColPos(fk.parent_col);
                    if (ppos == DConstants::INVALID_INDEX) continue;
                    profiles.push_back({99, child.scan_id, cpos, parent.scan_id, ppos});
                }
            }
        }
    }

    idx_t visit(LogicalOperator &op, ClientContext &ctx, const Bindings &outer = {}) {
        for (auto &e : op.expressions)
            if (e->IsVolatile()) throw Unsupported{"volatile expression"};
        if (op.HasProjectionMap()) throw Unsupported{"projection map"};
        idx_t id = code.size();
        code.emplace_back();
        nodes.push_back(&op);
        Code refs;
        Bindings cols;
        for (auto &child : op.children) {
            bool rhs = op.type == Op::LOGICAL_DEPENDENT_JOIN && refs.size() == 1;
            refs.push_back(visit(*child, ctx, rhs ? cols : outer) - id - 1);
            auto bindings = child->GetColumnBindings();
            cols.insert(cols.end(), bindings.begin(), bindings.end());
        }
        Code &c = code[id];
        switch (op.type) {
        case Op::LOGICAL_MATERIALIZED_CTE: {
            auto &cte = op.Cast<LogicalMaterializedCTE>();
            c = {23, refs.at(0), refs.at(1), cte.table_index.index, op.children.at(0)->types.size()};
            break;
        }
        case Op::LOGICAL_CTE_REF: {
            auto &ref = op.Cast<LogicalCTERef>();
            if (ref.is_recurring || ref.correlated_columns) throw Unsupported{"recursive or dependent CTE"};
            c = {24, ref.cte_index.index, op.types.size()};
            break;
        }
        case Op::LOGICAL_GET:
        case Op::LOGICAL_DUMMY_SCAN: {
            if (!refs.empty()) throw Unsupported{"table-in-out"};
            idx_t scan_id = id;
            bool reused = false;
            if (op.type == Op::LOGICAL_GET) {
                auto &get = op.Cast<LogicalGet>();
                if (!get.extra_info.sample_options && !get.table_filters.HasFilters() &&
                    get.projection_ids.empty()) {
                    string scan_key;
                    if (!get.GetTable() && get.function.GetName() == "iceberg_scan" && !get.parameters.empty()) {
                        scan_key = "iceberg:" + get.parameters[0].ToString();
                    }
                    if (!scan_key.empty()) {
                        for (const auto &col : get.GetColumnIds()) {
                            scan_key += col.IsVirtualColumn() ? "|v" : "|c";
                            scan_key += std::to_string(col.GetPrimaryIndex());
                        }
                        auto it = scan_key_to_id.find(scan_key);
                        if (it != scan_key_to_id.end()) {
                            scan_id = it->second;
                            reused = true;
                        } else {
                            scan_key_to_id.emplace(std::move(scan_key), id);
                        }
                    }
                }
            }
            c = {0, scan_id, op.EstimateCardinality(ctx)};
            if (op.type == Op::LOGICAL_GET && !reused) {
                auto &get = op.Cast<LogicalGet>();
                profiles.push_back(statistics(get, ctx, scan_id, c[2], path, profiles));
                if ((get.GetTable() || get.function.GetName() == "iceberg_scan") &&
                    get.function.projection_pushdown)
                    profiles.push_back({93, scan_id});
                Code integers{92, scan_id};
                if (get.GetTable())
                    for (idx_t i = 0; i < op.types.size(); ++i)
                        if (op.types[i] == LogicalType::INTEGER) integers.push_back(i);
                if (integers.size() > 2) profiles.push_back(std::move(integers));
                if (auto table = get.GetTable()) {
                    if (table->IsDuckTable() && !table->HasGeneratedColumns() && !get.at_clause &&
                        get.function.projection_pushdown && get.bind_data &&
                        !get.extra_info.sample_options && !get.table_filters.HasFilters() &&
                        get.projection_ids.empty() && std::none_of(get.GetColumnIds().begin(),
                            get.GetColumnIds().end(), [](const ColumnIndex &c) {
                                return !c.HasPrimaryIndex() || c.IsVirtualColumn() ||
                                       c.HasChildren() || c.IsPushdownExtract();
                            }))
                        native_scans.push_back({scan_id, nullptr, get.GetColumnIds(), &*table});
                }
                if (auto *ev = lookupIcebergEvidence(get)) {
                    layouts.emit(get, scan_id, *ev, profiles);
                    idx_t has_exact =
                        (ev->delete_files == 0 && ev->equality_deletes == 0 && ev->position_deletes == 0)
                            ? 1
                            : 0;
                    profiles.push_back({96, scan_id, has_exact, ev->total_records, idx_t(ev->snapshot_id),
                                        ev->format_version, ev->delete_files, ev->equality_deletes,
                                        ev->position_deletes});
                    ScanRecord rec{scan_id, ev, get.GetColumnIds()};
                    Code nonnull{97, scan_id};
                    for (const auto &col : ev->columns) {
                        if (col.null_count == 0) {
                            auto pos = rec.findColPos(col.index);
                            if (pos != DConstants::INVALID_INDEX) nonnull.push_back(pos);
                        }
                    }
                    if (nonnull.size() > 2) profiles.push_back(std::move(nonnull));
                    for (const auto &pk : ev->primary_keys) {
                        if (pk.empty()) continue;
                        Code pk_rec{98, scan_id};
                        bool all_present = true;
                        for (auto tc : pk) {
                            auto pos = rec.findColPos(tc);
                            if (pos == DConstants::INVALID_INDEX) {
                                all_present = false;
                                break;
                            }
                            pk_rec.push_back(pos);
                        }
                        if (all_present) profiles.push_back(std::move(pk_rec));
                    }
                    idx_t rec_idx = iceberg_scans.size();
                    iceberg_scans.push_back(std::move(rec));
                    iceberg_by_table[ev->table_name].push_back(rec_idx);
                }
            }
            for (auto &t : op.types)
                c.push_back(type_code(t));
            break;
        }
        case Op::LOGICAL_PROJECTION:
            c = {1, refs.at(0), op.expressions.size()};
            for (auto &e : op.expressions)
                scalar(c, *e, cols);
            break;
        case Op::LOGICAL_DEPENDENT_JOIN: {
            auto &dep = op.Cast<LogicalDependentJoin>();
            if (dep.condition || !outer.empty()) throw Unsupported{"dependent join condition"};
            c = {20, refs.at(0), refs.at(1), idx_t(dep.join_type), op.children[0]->types.size()};
            break;
        }
        case Op::LOGICAL_FILTER:
            if (outer.empty())
                c = {2, refs.at(0)};
            else {
                c = {21, refs.at(0), cols.size(), outer.size()};
                cols.insert(cols.end(), outer.begin(), outer.end());
            }
            append(c, {9, idx_t(E::CONJUNCTION_AND), op.expressions.size()});
            for (auto &arg : op.expressions)
                predicate(c, *arg, cols);
            break;
        case Op::LOGICAL_COMPARISON_JOIN: {
            auto &join = op.Cast<LogicalComparisonJoin>();
            auto kind = join.join_type;
            if (kind == JoinType::MARK) {
                if (join.conditions.size() != 1) throw Unsupported{"compound MARK"};
                c = {22, refs.at(0), refs.at(1), op.children[0]->types.size()};
            } else {
                if (kind < JoinType::LEFT || kind > JoinType::ANTI) throw Unsupported{"join kind"};
                c = {3, refs.at(0), refs.at(1), idx_t(kind)};
                if (kind == JoinType::RIGHT || kind == JoinType::OUTER)
                    c.push_back(op.children[0]->types.size());
                if (kind == JoinType::LEFT || kind == JoinType::OUTER)
                    c.push_back(op.children[1]->types.size());
            }
            append(c, {9, idx_t(E::CONJUNCTION_AND), join.conditions.size()});
            for (auto &cond : join.conditions) {
                if (cond.IsComparison())
                    boundComparison(c, cond.GetComparisonType(), cond.GetLHS(), cond.GetRHS(), cols);
                else
                    predicate(c, cond.GetJoinExpression(), cols);
            }
            break;
        }
        case Op::LOGICAL_CROSS_PRODUCT:
            c = {3, refs.at(0), refs.at(1), 3, 1};
            break;
        case Op::LOGICAL_LIMIT: {
            auto &l = op.Cast<LogicalLimit>();
            auto value = [](const BoundLimitNode &n, idx_t extra) -> idx_t {
                if (n.Type() == LimitNodeType::UNSET) return 0;
                if (n.Type() != LimitNodeType::CONSTANT_VALUE) throw Unsupported{"dynamic limit"};
                return n.GetConstantValue() + extra;
            };
            c = {4, refs.at(0), value(l.offset_val, 0), value(l.limit_val, 1), 0};
            break;
        }
        case Op::LOGICAL_ORDER_BY: {
            auto &orders = op.Cast<LogicalOrder>().orders;
            c = {4, refs.at(0), 0, 0, orders.size()};
            for (auto &k : orders)
                append(c, {column(*k.expression, cols), k.type == OrderType::DESCENDING,
                           k.null_order == OrderByNullType::NULLS_FIRST});
            break;
        }
        case Op::LOGICAL_AGGREGATE_AND_GROUP_BY:
            c = {5, refs.at(0)};
            aggregate(c, op.Cast<LogicalAggregate>(), cols);
            if (!op.Cast<LogicalAggregate>().groups.empty()) {
                Code decimals{91, id};
                for (idx_t i = 0; i < op.expressions.size(); ++i) {
                    auto &v = op.expressions[i]->Cast<BoundAggregateExpression>();
                    if (v.Function().GetName() == "avg" &&
                        v.GetChildren().at(0)->GetReturnType().id() == LogicalTypeId::DECIMAL)
                        decimals.push_back(i);
                }
                if (decimals.size() > 2) profiles.push_back(std::move(decimals));
            }
            break;
        case Op::LOGICAL_WINDOW: {
            Code spec, functions;
            for (auto &e : op.expressions) {
                auto &w = e->Cast<BoundWindowExpression>();
                if (!w.WindowFunction() || !w.ArgOrders().empty() || w.Filter())
                    throw Unsupported{"window function"};
                auto &name = w.WindowFunction()->GetName();
                if (name == "row_number")
                    functions.push_back(0);
                else if (name == "rank")
                    functions.push_back(1);
                else if (name == "dense_rank" || name == "rank_dense")
                    functions.push_back(2);
                else
                    throw Unsupported{"window " + e->ToString()};
                Code keys = {w.Partitions().size()};
                for (auto &key : w.Partitions())
                    keys.push_back(column(*key, cols));
                keys.push_back(w.OrderBy().size());
                for (auto &k : w.OrderBy())
                    append(keys, {column(*k.expression, cols), k.type == OrderType::DESCENDING,
                                  k.null_order == OrderByNullType::NULLS_FIRST});
                if (!spec.empty() && spec != keys) throw Unsupported{"different windows"};
                spec = std::move(keys);
            }
            c = {9, refs.at(0)};
            append(c, spec);
            c.push_back(functions.size());
            append(c, functions);
            break;
        }
        case Op::LOGICAL_DISTINCT:
            if (op.Cast<LogicalDistinct>().distinct_type != DistinctType::DISTINCT)
                throw Unsupported{"DISTINCT ON"};
            c = {5, refs.at(0), cols.size()};
            for (idx_t i = 0; i < cols.size(); ++i)
                append(c, {0, i});
            c.push_back(0);
            break;
        case Op::LOGICAL_UNION:
        case Op::LOGICAL_EXCEPT:
        case Op::LOGICAL_INTERSECT:
            if (refs.size() != 2) throw Unsupported{"n-ary set operation"};
            c = {6, refs[0], refs[1], op.Cast<LogicalSetOperation>().setop_all,
                 op.type == Op::LOGICAL_UNION       ? 0u
                 : op.type == Op::LOGICAL_INTERSECT ? 1u
                                                    : 2u};
            break;
        default:
            throw Unsupported{op.GetName()};
        }
        return id;
    }
};

Expr ref(const Types &types, idx_t i) { return make_uniq<BoundReferenceExpression>(types.at(i), i); }

struct Reader {
    const Code &code;
    ClientContext &ctx;
    idx_t pos = 0;
    idx_t next() { return code.at(pos++); }

    // Fold literal casts introduced by overload resolution once at bind time.
    // Keep a failing cast in the expression for normal execution semantics.
    Expr value(const Types &types) {
        auto result = readValue(types);
        if (result->GetExpressionClass() == C::BOUND_FUNCTION) {
            for (auto &child : result->Cast<BoundFunctionExpression>().GetChildrenMutable()) {
                if (!BoundCastExpression::IsCast(*child) ||
                    BoundCastExpression::Child(child->Cast<BoundFunctionExpression>()).GetExpressionClass() !=
                        C::BOUND_CONSTANT) continue;
                Value v;
                if (ExpressionExecutor::TryEvaluateScalar(ctx, *child, v))
                    child = make_uniq<BoundConstantExpression>(std::move(v));
            }
        }
        return result;
    }

    Expr readValue(const Types &types) {
        auto tag = next();
        switch (tag) {
        case 0:
            return ref(types, next());
        case 14:
            return make_uniq<BoundConstantExpression>(Value(LogicalType::SQLNULL));
        case 1:
        case 4: {
            auto n = int64_t(next());
            if (tag == 4) n = -n;
            if (n < INT32_MIN || n > INT32_MAX)
                return make_uniq<BoundConstantExpression>(Value::BIGINT(n));
            return make_uniq<BoundConstantExpression>(Value::INTEGER(int32_t(n)));
        }
        case 2:
        case 3: {
            vector<Expr> args;
            args.push_back(value(types));
            args.push_back(value(types));
            return FunctionBinder(ctx).BindScalarFunction(DEFAULT_SCHEMA, tag == 2 ? "+" : "*",
                                                          std::move(args), true);
        }
        case 25:
            return BoundCastExpression::AddCastToType(ctx, value(types), LogicalType::DOUBLE);
        case 26: {
            auto w = next(), s = next();
            return BoundCastExpression::AddCastToType(ctx, value(types), LogicalType::DECIMAL(w, s));
        }
        case 19: {
            auto a = value(types), b = value(types);
            return BoundComparisonExpression::Bind(ctx, E::COMPARE_EQUAL, std::move(a), std::move(b));
        }
        case 20:
        case 21: {
            auto a = value(types), b = value(types);
            return make_uniq<BoundConjunctionExpression>(tag == 20 ? E::CONJUNCTION_OR : E::CONJUNCTION_AND,
                                                         std::move(a), std::move(b));
        }
        case 22: {
            auto op = make_uniq<BoundOperatorExpression>(E::OPERATOR_NOT, LogicalType::BOOLEAN);
            op->GetChildrenMutable().push_back(value(types));
            return op;
        }
        case 23: {
            auto cond = value(types), when_t = value(types), else_f = value(types);
            auto res_type = when_t->GetReturnType();
            if (else_f->GetReturnType() != res_type)
                else_f = BoundCastExpression::AddCastToType(ctx, std::move(else_f), res_type);
            return make_uniq<BoundCaseExpression>(std::move(cond), std::move(when_t), std::move(else_f));
        }
        case 24: {
            auto start = next(), len = next();
            vector<Expr> args;
            args.push_back(value(types));
            args.push_back(make_uniq<BoundConstantExpression>(Value::BIGINT(start)));
            args.push_back(make_uniq<BoundConstantExpression>(Value::BIGINT(len)));
            return FunctionBinder(ctx).BindScalarFunction(DEFAULT_SCHEMA, "substring", std::move(args));
        }
        case 44: {
            vector<Expr> args;
            for (idx_t i = 0; i < 3; ++i) {
                auto arg = value(types);
                if (!arg->GetReturnType().EqualsIncludingCollation(LogicalType::VARCHAR))
                    throw Unsupported{"ordered containment requires binary VARCHAR"};
                args.push_back(std::move(arg));
            }
            ScalarFunction fn("ordered_contains", vector<LogicalType>(3, LogicalType::VARCHAR),
                              LogicalType::BOOLEAN, ordered::fastMatch);
            return FunctionBinder(ctx).BindScalarFunction(fn, std::move(args));
        }
        case 41:
        case 42:
        case 43:
        case 40: {
            auto literal = value(types), column = value(types), pattern = value(types);
            if (tag != 40) {
                vector<Expr> simple;
                simple.push_back(std::move(column));
                simple.push_back(std::move(literal));
                return FunctionBinder(ctx).BindScalarFunction(DEFAULT_SCHEMA,
                    tag == 41 ? "contains" : tag == 42 ? "prefix" : "suffix", std::move(simple));
            }
            vector<Expr> check, args;
            check.push_back(column->Copy());
            check.push_back(std::move(literal));
            args.push_back(std::move(column));
            args.push_back(std::move(pattern));
            auto like = FunctionBinder(ctx).BindScalarFunction(DEFAULT_SCHEMA, "~~", std::move(args), true);
            auto absent = make_uniq<BoundOperatorExpression>(E::OPERATOR_NOT, LogicalType::BOOLEAN);
            absent->GetChildrenMutable().push_back(
                FunctionBinder(ctx).BindScalarFunction(DEFAULT_SCHEMA, "contains", std::move(check)));
            return make_uniq<BoundCaseExpression>(std::move(absent),
                make_uniq<BoundConstantExpression>(Value::BOOLEAN(false)), std::move(like));
        }
        case 15:
        case 16:
        case 17:
        case 18: {
            vector<Expr> args;
            args.push_back(value(types));
            if (tag != 16) args.push_back(value(types));
            return FunctionBinder(ctx).BindScalarFunction(DEFAULT_SCHEMA,
                                                          tag == 15   ? "~~"
                                                          : tag == 16 ? "year"
                                                          : tag == 17 ? "-"
                                                                      : "/",
                                                          std::move(args), tag != 16);
        }
        case 12: {
            auto neg = next();
            int64_t n = next();
            return make_uniq<BoundConstantExpression>(Value::DATE(date_t(neg ? -n : n)));
        }
        case 13: {
            auto w = next(), s = next(), neg = next();
            int64_t n = next();
            return make_uniq<BoundConstantExpression>(Value::DECIMAL(neg ? -n : n, w, s));
        }
        case 11:
            return make_uniq<BoundConstantExpression>(Value::BOOLEAN(next() != 0));
        case 10: {
            vector<Expr> args;
            args.push_back(value(types));
            args.push_back(value(types));
            return FunctionBinder(ctx).BindScalarFunction(DEFAULT_SCHEMA, "starts_with", std::move(args));
        }
        case 8:
        case 9:
        case 5: {
            vector<Expr> args;
            args.push_back(value(types));
            return FunctionBinder(ctx).BindScalarFunction(DEFAULT_SCHEMA,
                                                          tag == 5   ? "length"
                                                          : tag == 8 ? "lower"
                                                                     : "upper",
                                                          std::move(args));
        }
        case 6:
            return BoundCastExpression::AddCastToType(ctx, value(types), LogicalType::BIGINT);
        case 7: {
            string str;
            for (idx_t n = next(); n; --n)
                str.push_back(char(next()));
            return make_uniq<BoundConstantExpression>(Value(str));
        }
        default:
            throw Unsupported{"expression encoding"};
        }
    }

    Expr condition(const Types &types) {
        auto tag = next();
        if (tag < 2) return make_uniq<BoundConstantExpression>(Value::BOOLEAN(tag));
        if (tag == 13) return value(types);
        if (tag == 11) return make_uniq<BoundConstantExpression>(Value(LogicalType::BOOLEAN));
        if (tag == 12) {
            auto op = make_uniq<BoundOperatorExpression>(E::COMPARE_IN, LogicalType::BOOLEAN);
            auto &args = op->GetChildrenMutable();
            args.push_back(value(types));
            for (auto n = next(); n; --n) args.push_back(value(types));
            return op;
        }
        if (tag <= 4) {
            auto left = value(types);
            auto right = value(types);
            auto op = tag == 2   ? E::COMPARE_EQUAL
                      : tag == 3 ? E::COMPARE_GREATERTHAN
                                 : E::COMPARE_NOT_DISTINCT_FROM;
            return BoundComparisonExpression::Bind(ctx, op, std::move(left), std::move(right));
        }
        if (tag == 5 || tag == 6) {
            auto op = make_uniq<BoundOperatorExpression>(tag == 5 ? E::OPERATOR_IS_NULL : E::OPERATOR_NOT,
                                                         LogicalType::BOOLEAN);
            op->GetChildrenMutable().push_back(tag == 5 ? value(types) : condition(types));
            return op;
        }
        auto left = condition(types);
        auto right = condition(types);
        return make_uniq<BoundConjunctionExpression>(tag == 7 ? E::CONJUNCTION_AND : E::CONJUNCTION_OR,
                                                     std::move(left), std::move(right));
    }

    void joinKeys(vector<JoinCondition> &keys, const Types &l, const Types &r) {
        auto tag = next();
        if (tag == 7) {
            joinKeys(keys, l, r);
            joinKeys(keys, l, r);
            return;
        }
        bool negate = tag == 6;
        if (negate) tag = next();
        if (tag < 2 || tag > 4) throw Unsupported{"join predicate"};
        Types both = l;
        both.insert(both.end(), r.begin(), r.end());
        auto a = value(both);
        auto b = value(both);
        auto cmp = tag == 2   ? E::COMPARE_EQUAL
                   : tag == 3 ? E::COMPARE_GREATERTHAN
                              : E::COMPARE_NOT_DISTINCT_FROM;
        if (negate) cmp = NegateComparisonExpression(cmp);
        // SummonDB indexes into the concatenated row. DuckDB evaluates each key on its own input.
        auto localize = [&](Expr &key) {
            unsigned sides = 0;
            ExpressionIterator::VisitExpressionClassMutable(key, C::BOUND_REF, [&](Expr &e) {
                auto &idx = e->Cast<BoundReferenceExpression>().IndexMutable();
                if (idx < l.size())
                    sides |= 1;
                else {
                    sides |= 2;
                    idx -= l.size();
                }
            });
            return sides;
        };
        auto lhs = localize(a), rhs = localize(b);
        if (lhs == 2 && rhs == 1) {
            std::swap(a, b);
            cmp = FlipComparisonExpression(cmp);
        } else if (lhs != 1 || rhs != 2)
            throw Unsupported{"join key sides"};
        if (a->GetReturnType() != b->GetReturnType()) {
            auto bound = BoundComparisonExpression::Bind(ctx, cmp, std::move(a), std::move(b));
            auto &fn = bound->Cast<BoundFunctionExpression>();
            a = std::move(BoundComparisonExpression::LeftMutable(fn));
            b = std::move(BoundComparisonExpression::RightMutable(fn));
        }
        keys.emplace_back(std::move(a), std::move(b), cmp);
    }
};

#include "file_sum.hpp"
#include "part_merge.hpp"

struct Lower {
    ClientContext &ctx;
    PhysicalPlan &planner;
    TestInfo &info;
    Import &input;
    vector<bool> used;

    vector<PhysicalTableScan *> fileScans(LogicalGet &get, const vector<FileRange> &files,
                                           const Code &columns, const Types &types) {
        auto &catalog = Catalog::GetSystemCatalog(ctx);
        auto &entry = catalog.GetEntry<TableFunctionCatalogEntry>(
            ctx, QualifiedName(catalog.GetName(), DEFAULT_SCHEMA, "parquet_scan"));
        auto scan = entry.functions.GetFunctionByArguments(ctx, {LogicalType::VARCHAR});
        vector<PhysicalTableScan *> scans;
        for (auto &file : files) {
            BoundTableFunction fn(scan);
            vector<Value> params{Value(file.path)};
            named_argument_map_t named;
            fn.SetCallArguments(params, named);
            TableFunctionRef ref;
            Types in, actual;
            vector<Identifier> in_names, names;
            TableFunctionBindInput bind(params, named, in, in_names, fn.function_info.get(), nullptr, fn, ref);
            auto data = fn.GetBindCallback()(ctx, bind, actual, names);
            if (!data || names != get.names || actual != get.returned_types ||
                !fn.projection_pushdown)
                throw InvalidInputException("certified Parquet schema mismatch");
            vector<ColumnIndex> ids;
            for (auto col : columns) {
                if (actual.at(col) != types.at(ids.size())) throw InvalidInputException("range scan type mismatch");
                ids.emplace_back(col);
            }
            scans.push_back(&planner.Make<PhysicalTableScan>(
                types, fn, std::move(data), actual,
                ids, Code(),
                IdentifiersToStrings(names), nullptr, file.rows, ExtraOperatorInfo(), params, virtual_column_map_t{}).Cast<PhysicalTableScan>());
        }
        return scans;
    }

    PhysicalOperator &alignedMerge(Reader &in, idx_t rows) {
        const auto dec = LogicalType::DECIMAL(15, 2);
        const auto key = LogicalType::BIGINT;
        const Types expected[] = {{key,key,key,dec,dec,dec}, {key,key,dec}, {key,LogicalType::VARCHAR}};
        const Code columns[] = {{1,2,0,4,5,6}, {0,1,3}, {0,1}};
        AlignedMerge::Readers readers;
        for (idx_t role = 0; role < 3; ++role) {
            auto &group = input.layouts.aligned.at(role);
            auto &get = input.nodes.at(in.next())->Cast<LogicalGet>();
            if (!group.layout.current() || get.parameters[0].GetValue<string>() != group.layout.path)
                throw InvalidInputException("stale aligned layout");
            readers.push_back(fileScans(get, group.files, columns[role], expected[role]));
        }
        return planner.Make<AlignedMerge>(Types{key,key,dec,dec,dec,dec}, rows,
                                           std::move(readers), in.condition(expected[2]));
    }

    PhysicalOperator &fileSum(const Types &types, idx_t rows, DenseRange spec) {
        auto &files = input.layouts.ordered.at(spec.file_scan);
        if (!input.layouts.certified.current()) throw InvalidInputException("stale order certificate");
        auto &get = input.nodes.at(spec.file_scan)->Cast<LogicalGet>();
        auto key = get.GetColumnIds().at(spec.file_key).GetPrimaryIndex();
        auto val = get.GetColumnIds().at(spec.file_value).GetPrimaryIndex();
        auto scans = fileScans(get, files, {key,val}, {LogicalType::BIGINT,LogicalType::DECIMAL(15,2)});
        return planner.Make<FileDecimalSum>(types, rows, files, std::move(scans));
    }

    static void attachScanFilterExpr(PhysicalTableScan &scan, idx_t col_idx, unique_ptr<Expression> expr) {
        if (!scan.table_filters) scan.table_filters = make_uniq<TableFilterSet>();
        auto idx = ProjectionIndex(col_idx);
        if (auto existing = scan.table_filters->TryGetFilterByColumnIndexMutable(idx)) {
            auto &ef = ExpressionFilter::GetExpressionFilter(*existing, "lean scan filter");
            ef.expr = make_uniq<BoundConjunctionExpression>(E::CONJUNCTION_AND, std::move(ef.expr),
                                                            std::move(expr));
        } else {
            scan.table_filters->PushFilter(idx, make_uniq<ExpressionFilter>(std::move(expr)));
        }
    }

    // Native storage can execute a literal string predicate on one column
    // before materializing the remaining projected vectors.
    static bool pushStringFilter(PhysicalOperator &source, Expr &pred) {
        if (source.type != PhysicalOperatorType::TABLE_SCAN ||
            pred->GetExpressionClass() != C::BOUND_FUNCTION) return false;
        auto &scan = source.Cast<PhysicalTableScan>();
        if (!scan.function.filter_pushdown || !scan.projection_ids.empty() ||
            scan.function.GetName() != "seq_scan") return false;
        auto &fn = pred->Cast<BoundFunctionExpression>();
        auto name = fn.Function().GetName();
        if (name != "contains" && name != "prefix" && name != "suffix") return false;
        auto &args = fn.GetChildrenMutable();
        if (args.size() != 2 || args[0]->GetExpressionClass() != C::BOUND_REF ||
            args[1]->GetExpressionClass() != C::BOUND_CONSTANT) return false;
        auto &idx = args[0]->Cast<BoundReferenceExpression>().IndexMutable();
        auto col = idx;
        if (col >= scan.column_ids.size() || scan.column_ids[col].IsVirtualColumn()) return false;
        idx = 0;
        attachScanFilterExpr(scan, col, std::move(pred));
        return true;
    }

    struct DynTarget {
        idx_t cond_idx;
        idx_t scan_node;
        idx_t scan_col;
    };

    static void collectScansForNode(PhysicalOperator &op, idx_t scan_node,
                                    const unordered_map<const PhysicalOperator *, idx_t> &scan_origin,
                                    vector<PhysicalTableScan *> &out) {
        if (op.type == PhysicalOperatorType::TABLE_SCAN) {
            auto it = scan_origin.find(&op);
            if (it != scan_origin.end() && it->second == scan_node) {
                out.push_back(&op.Cast<PhysicalTableScan>());
            }
            return;
        }
        // Do not cross materialized CTE scans into a shared producer table.
        if (op.type == PhysicalOperatorType::CTE_SCAN) return;
        for (auto &child : op.children) {
            collectScansForNode(child.get(), scan_node, scan_origin, out);
        }
    }

    unique_ptr<JoinFilterPushdownInfo>
    buildDynamicFilters(JoinType join_type, const vector<JoinCondition> &conditions,
                        const vector<DynTarget> &targets, PhysicalOperator &probe_root,
                        const unordered_map<const PhysicalOperator *, idx_t> &scan_origin) {
        if (targets.empty() || !JoinFilterPushdownUtil::JoinTypeIsSupported(join_type)) return nullptr;
        auto info = make_uniq<JoinFilterPushdownInfo>();
        info->build_side_has_filter = true;
        auto &catalog = Catalog::GetSystemCatalog(ctx);
        auto &min_entry = catalog.GetEntry<AggregateFunctionCatalogEntry>(
            ctx, QualifiedName(catalog.GetName(), DEFAULT_SCHEMA, "min"));
        auto &max_entry = catalog.GetEntry<AggregateFunctionCatalogEntry>(
            ctx, QualifiedName(catalog.GetName(), DEFAULT_SCHEMA, "max"));
        FunctionBinder binder(ctx);
        auto is_supported = [](const LogicalType &ty) {
            return ty.IsIntegral() || ty.id() == LogicalTypeId::DATE ||
                   ty.id() == LogicalTypeId::TIMESTAMP || ty.id() == LogicalTypeId::TIMESTAMP_TZ ||
                   ty.id() == LogicalTypeId::DECIMAL || ty.id() == LogicalTypeId::VARCHAR ||
                   ty.id() == LogicalTypeId::FLOAT || ty.id() == LogicalTypeId::DOUBLE;
        };
        unordered_map<PhysicalTableScan *, idx_t> scan_map;
        unordered_map<idx_t, idx_t> cond_to_filter;
        for (auto &t : targets) {
            if (t.cond_idx >= conditions.size()) continue;
            vector<PhysicalTableScan *> matched_scans;
            collectScansForNode(probe_root, t.scan_node, scan_origin, matched_scans);
            if (matched_scans.size() != 1) continue;
            auto &scan = *matched_scans[0];
            if (!scan.function.filter_pushdown || !scan.projection_ids.empty()) continue;
            if (t.scan_col >= scan.GetTypes().size() || t.scan_col >= scan.column_ids.size()) continue;
            if (scan.column_ids[t.scan_col].IsVirtualColumn()) continue;
            auto &cond = conditions[t.cond_idx];
            if (!cond.IsComparison()) continue;
            auto cmp = cond.GetComparisonType();
            if (cmp != E::COMPARE_EQUAL && cmp != E::COMPARE_NOT_DISTINCT_FROM) continue;
            auto col_type = scan.GetTypes()[t.scan_col];
            auto rhs_type = cond.GetRHS().GetReturnType();
            if (!is_supported(col_type) || !is_supported(rhs_type)) continue;
            idx_t filter_idx;
            auto cit = cond_to_filter.find(t.cond_idx);
            if (cit == cond_to_filter.end()) {
                filter_idx = info->join_condition.size();
                info->join_condition.push_back(t.cond_idx);
                vector<Expr> min_args, max_args;
                min_args.push_back(make_uniq<BoundReferenceExpression>(rhs_type, filter_idx));
                max_args.push_back(make_uniq<BoundReferenceExpression>(rhs_type, filter_idx));
                auto min_fn = min_entry.functions.GetFunctionByArguments(ctx, {rhs_type});
                auto max_fn = max_entry.functions.GetFunctionByArguments(ctx, {rhs_type});
                info->min_max_aggregates.push_back(binder.BindAggregateFunction(min_fn, std::move(min_args)));
                info->min_max_aggregates.push_back(binder.BindAggregateFunction(max_fn, std::move(max_args)));
                cond_to_filter[t.cond_idx] = filter_idx;
            } else {
                filter_idx = cit->second;
            }
            auto sit = scan_map.find(&scan);
            idx_t probe_idx;
            if (sit == scan_map.end()) {
                if (!scan.dynamic_filters) scan.dynamic_filters = make_shared_ptr<DynamicTableFilterSet>();
                JoinFilterPushdownFilter pf;
                pf.dynamic_filters = scan.dynamic_filters;
                pf.estimated_scan_cardinality = std::max<idx_t>(scan.estimated_cardinality, 1);
                probe_idx = info->probe_info.size();
                info->probe_info.push_back(std::move(pf));
                scan_map[&scan] = probe_idx;
            } else {
                probe_idx = sit->second;
            }
            if (col_type != rhs_type) continue;
            JoinFilterPushdownColumn col_info;
            col_info.join_filter_idx = filter_idx;
            col_info.probe_column_index = ColumnBinding(TableIndex(0), ProjectionIndex(t.scan_col));
            col_info.storage_type = col_type;
            info->probe_info[probe_idx].columns.push_back(std::move(col_info));
        }
        return info->join_condition.empty() ? nullptr : std::move(info);
    }

    PhysicalOperator &join(Reader &in, PhysicalOperator &l, PhysicalOperator &r, idx_t hash, idx_t rows,
                           const vector<PhysicalOperator *> &built, const Code &layout,
                           const unordered_map<const PhysicalOperator *, idx_t> &scan_origin) {
        auto selected = PhysicalOperatorType(in.next());
        if ((selected == PhysicalOperatorType::HASH_JOIN) != (hash != 0))
            throw Unsupported{"inconsistent hash policy"};
        vector<DynTarget> dyn_targets;
        if (hash != 0) {
            auto n_dyn = in.next();
            dyn_targets.reserve(n_dyn);
            for (idx_t d = 0; d < n_dyn; ++d) {
                auto cidx = in.next(), snode = in.next(), scol = in.next();
                dyn_targets.push_back({cidx, snode, scol});
            }
        }
        auto kind = JoinType(in.next());
        auto &lt = l.GetTypes();
        auto &rt = r.GetTypes();
        if ((kind == JoinType::RIGHT || kind == JoinType::OUTER) && in.next() != lt.size())
            throw Unsupported{"left width"};
        if ((kind == JoinType::LEFT || kind == JoinType::OUTER) && in.next() != rt.size())
            throw Unsupported{"right width"};
        LogicalComparisonJoin op(kind);
        if (kind == JoinType::RIGHT_SEMI || kind == JoinType::RIGHT_ANTI) {
            op.types = rt;
        } else {
            op.types = lt;
            if (kind == JoinType::MARK) op.types.push_back(LogicalType::BOOLEAN);
            else if (kind != JoinType::SEMI && kind != JoinType::ANTI)
                op.types.insert(op.types.end(), rt.begin(), rt.end());
        }
        if (selected == PhysicalOperatorType::CROSS_PRODUCT) {
            if (kind != JoinType::INNER || in.next() != 1) throw Unsupported{"cross product condition"};
            auto is_ungrouped = [&](const PhysicalOperator &op) {
                if (op.type == PhysicalOperatorType::UNGROUPED_AGGREGATE) return true;
                if (op.type == PhysicalOperatorType::CTE_SCAN) {
                    auto idx = op.Cast<PhysicalColumnDataScan>().cte_index.index;
                    return idx < built.size() && built[idx] &&
                           built[idx]->type == PhysicalOperatorType::UNGROUPED_AGGREGATE;
                }
                return false;
            };
            if (is_ungrouped(l) && is_ungrouped(r)) ++info.products;
            return planner.Make<PhysicalCrossProduct>(op.types, l, r, rows);
        }
        if (selected == PhysicalOperatorType::BLOCKWISE_NL_JOIN) {
            Types both = lt;
            both.insert(both.end(), rt.begin(), rt.end());
            ++info.loops;
            return planner.Make<PhysicalBlockwiseNLJoin>(op, l, r, in.condition(both), kind, rows);
        }
        in.joinKeys(op.conditions, lt, rt);
        if (selected == PhysicalOperatorType::HASH_JOIN) {
            if (hash != lt.size() + 1) throw Unsupported{"hash policy offset"};
            ++info.hashes;
            if (in.pos != in.code.size()) {
                Types both = lt;
                both.insert(both.end(), rt.begin(), rt.end());
                op.conditions.emplace_back(in.condition(both));
            }
            if (kind == JoinType::MARK) {
                auto &mark = planner.Make<PhysicalHashJoin>(op, l, r, std::move(op.conditions), kind,
                    vector<ProjectionIndex>{}, vector<ProjectionIndex>{}, vector<LogicalType>{}, rows, nullptr);
                auto neg = make_uniq<BoundOperatorExpression>(E::OPERATOR_NOT, LogicalType::BOOLEAN);
                neg->GetChildrenMutable().push_back(ref(op.types, lt.size()));
                vector<Expr> predicates;
                predicates.push_back(std::move(neg));
                auto &filtered = planner.Make<PhysicalFilter>(op.types, std::move(predicates), rows);
                filtered.children.push_back(mark);
                vector<Expr> keep;
                for (idx_t i = 0; i < lt.size(); ++i) keep.push_back(ref(lt, i));
                auto &result = planner.Make<PhysicalProjection>(lt, std::move(keep), rows);
                result.children.push_back(filtered);
                return result;
            }
            vector<ProjectionIndex> probe, build;
            if (!layout.empty()) {
                op.types.clear();
                for (auto col : layout) {
                    if (col < lt.size()) {
                        probe.emplace_back(col);
                        op.types.push_back(lt.at(col));
                    } else {
                        build.emplace_back(col - lt.size());
                        op.types.push_back(rt.at(col - lt.size()));
                    }
                }
            }
            auto pushdown = buildDynamicFilters(kind, op.conditions, dyn_targets, l, scan_origin);
            return planner.Make<PhysicalHashJoin>(op, l, r, std::move(op.conditions), kind,
                                                  probe, build, vector<LogicalType>{}, rows, std::move(pushdown));
        }
        if (selected != PhysicalOperatorType::NESTED_LOOP_JOIN) throw Unsupported{"join operator"};
        ++info.loops;
        return planner.Make<PhysicalNestedLoopJoin>(op, l, r, std::move(op.conditions), kind, rows);
    }

    PhysicalOperator &scan(LogicalOperator &source, idx_t rows, const vector<idx_t> &cols, bool copy,
                           const IcebergLayout *layout) {
        if (source.type == Op::LOGICAL_DUMMY_SCAN) return planner.Make<PhysicalDummyScan>(source.types, rows);
        auto &g = source.Cast<LogicalGet>();
        if (g.table_filters.HasFilters() || !g.projection_ids.empty()) throw Unsupported{"preplanned scan"};
        auto ids = g.GetColumnIds();
        auto output = g.types;
        if (!cols.empty()) {
            if (!g.function.projection_pushdown || ids.size() != output.size())
                throw Unsupported{"scan column pushdown"};
            vector<ColumnIndex> pruned_ids;
            Types pruned_output;
            pruned_ids.reserve(cols.size());
            pruned_output.reserve(cols.size());
            for (auto c : cols) {
                if (c >= ids.size()) throw Unsupported{"scan column index"};
                pruned_ids.push_back(ids[c]);
                pruned_output.push_back(output[c]);
            }
            ids = std::move(pruned_ids);
            output = std::move(pruned_output);
        }
        if (copy && ((!g.GetTable() && g.function.GetName() != "iceberg_scan") || !g.bind_data ||
                     g.extra_info.sample_options))
            throw Unsupported{"non-repeatable scan"};
        auto fn = g.function;
        auto params = g.parameters;
        unique_ptr<FunctionData> binding;
        if (layout) {
            if (!layout->current()) throw InvalidInputException("Iceberg layout changed during planning");
            if (layout->label != "iceberg") {
                params[0] = Value(layout->path);
                auto named = g.named_parameters;
                fn.SetCallArguments(params, named);
                TableFunctionRef ref;
                TableFunctionBindInput bind(params, named, g.input_table_types, g.input_table_names,
                                            fn.function_info.get(), nullptr, fn, ref);
                Types actual;
                vector<Identifier> names;
                binding = fn.GetBindCallback()(ctx, bind, actual, names);
                if (!binding || names != g.names || actual.size() != g.returned_types.size())
                    throw InvalidInputException("incompatible Iceberg layout schema");
                for (idx_t k = 0; k < actual.size(); ++k)
                    if (!actual[k].EqualsIncludingCollation(g.returned_types[k]))
                        throw InvalidInputException("incompatible Iceberg layout column");
            }
        }
        if (!binding) binding = copy ? g.bind_data->Copy() : std::move(g.bind_data);
        bool push = g.function.projection_pushdown;
        ++info.scans;
        auto &table = planner.Make<PhysicalTableScan>(
            push ? output : g.returned_types, fn, std::move(binding), g.returned_types, ids, Code(),
            IdentifiersToStrings(g.names), nullptr, rows,
            copy ? ExtraOperatorInfo() : std::move(g.extra_info), params, g.virtual_columns);
        if (push) return table;
        vector<Expr> select;
        for (auto &col : ids)
            select.push_back(ref(g.returned_types, col.GetPrimaryIndex()));
        auto &project = planner.Make<PhysicalProjection>(g.types, std::move(select), rows);
        project.children.push_back(table);
        return project;
    }
    PhysicalOperator &distinct(PhysicalOperator &child, idx_t rows) {
        vector<Expr> groups;
        auto &ts = child.GetTypes();
        for (idx_t i = 0; i < ts.size(); ++i)
            groups.push_back(ref(ts, i));
        auto &agg = planner.Make<PhysicalHashAggregate>(ctx, ts, vector<Expr>(), std::move(groups), rows);
        agg.children.push_back(child);
        return agg;
    }
    // Only referenced columns constrain a bound aggregate. A consumed marker
    // column can disappear when the selected DAG contains a semi or anti join.
    static bool compatible(LogicalOperator &op, const Types &types) {
        if (op.children.at(0)->types == types) return true;
        if (op.type != Op::LOGICAL_AGGREGATE_AND_GROUP_BY) return false;
        bool ok = true;
        LogicalOperatorVisitor::EnumerateExpressions(op, [&](Expr *arg) {
            ExpressionIterator::VisitExpressionClassMutable(*arg, C::BOUND_REF, [&](Expr &expr) {
                auto col = expr->Cast<BoundReferenceExpression>().Index();
                if (col >= types.size() || expr->GetReturnType() != types[col]) ok = false;
            });
        });
        return ok;
    }
    // denominator is a one-based call slot selected by Lean, or zero for COUNT(arg).
    struct SharedTotal {
        idx_t avg, sum, denominator;
    };

    using PerfectKeys = vector<std::pair<idx_t, idx_t>>;

    PhysicalOperator &aggregate(LogicalOperator &op, PhysicalOperator &left, idx_t rows,
                                const vector<SharedTotal> &shared,
                                const vector<Expr> *override_groups, const PerfectKeys &perfect, DenseRange dense) {
        if (op.type == Op::LOGICAL_DISTINCT) return distinct(left, rows);
        if (op.type == Op::LOGICAL_WINDOW) {
            auto &window = planner.Make<PhysicalWindow>(op.types, std::move(op.expressions), rows);
            window.children.push_back(left);
            return window;
        }
        auto &a = op.Cast<LogicalAggregate>();
        vector<Expr> calls;
        for (auto &call : a.expressions)
            calls.push_back(call->Copy());
        if (override_groups && !shared.empty() && shared.front().avg != calls.size()) throw Unsupported{"shared total on decorrelated aggregate"};
        const auto &keys = override_groups ? *override_groups : a.groups;
        vector<Expr> groupKeys;
        for (auto &e : keys)
            groupKeys.push_back(e->Copy());
        Types output;
        if (override_groups) {
            for (auto &e : groupKeys) output.push_back(e->GetReturnType());
            for (auto &e : calls) output.push_back(e->GetReturnType());
        } else {
            output = a.types;
        }
        return lowerAggregate(left, rows, shared, std::move(groupKeys), std::move(calls), output, perfect, dense);
    }

    // Derive SUM argument bounds through projections and filters only. Use
    // the native decimal operators' own scale and overflow rules.
    unique_ptr<BaseStatistics> sumInputStats(PhysicalOperator &source, Expr &arg) {
        if (BoundCastExpression::IsCast(*arg) && arg->IsFoldable()) {
            Value v;
            if (ExpressionExecutor::TryEvaluateScalar(ctx, *arg, v))
                return make_uniq<BaseStatistics>(BaseStatistics::FromConstant(v));
            return nullptr;
        }
        if (arg->GetExpressionClass() == C::BOUND_CONSTANT)
            return make_uniq<BaseStatistics>(BaseStatistics::FromConstant(arg->Cast<BoundConstantExpression>().GetValue()));
        if (arg->GetExpressionClass() == C::BOUND_FUNCTION) {
            auto &fn = arg->Cast<BoundFunctionExpression>();
            auto name = fn.Function().GetName();
            if ((name != "*" && name != "+" && name != "-") ||
                arg->GetReturnType().id() != LogicalTypeId::DECIMAL ||
                !fn.Function().HasStatisticsCallback()) return nullptr;
            vector<BaseStatistics> inputs;
            for (auto &child : fn.GetChildrenMutable()) {
                auto stats = sumInputStats(source, child);
                if (!stats || stats->GetType() != child->GetReturnType()) return nullptr;
                inputs.push_back(std::move(*stats));
            }
            FunctionStatisticsInput data(fn, fn.BindInfo().get(), inputs, &arg);
            return fn.Function().GetStatisticsCallback()(ctx, data);
        }
        if (arg->GetExpressionClass() != C::BOUND_REF) return nullptr;
        auto col = arg->Cast<BoundReferenceExpression>().Index();
        if (source.type == PhysicalOperatorType::PROJECTION)
            return sumInputStats(source.children[0].get(), source.Cast<PhysicalProjection>().select_list.at(col));
        if (source.type == PhysicalOperatorType::FILTER)
            return sumInputStats(source.children[0].get(), arg);
        if (source.type != PhysicalOperatorType::TABLE_SCAN) return nullptr;
        auto &scan = source.Cast<PhysicalTableScan>();
        auto &id = scan.column_ids.at(col);
        if (id.IsVirtualColumn()) return nullptr;
        if (scan.function.statistics_extended) {
            TableFunctionGetStatisticsInput request(scan.bind_data.get(), id);
            return scan.function.statistics_extended(ctx, request);
        }
        return scan.function.statistics ? scan.function.statistics(ctx, scan.bind_data.get(), id.GetPrimaryIndex())
                                        : nullptr;
    }

    void bindSumStatistics(PhysicalOperator &left, BoundAggregateExpression &call) {
        if (call.Function().GetName() != "sum" || !call.Function().HasStatisticsCallback() ||
            call.IsDistinct() || call.GetChildren().size() != 1) return;
        auto source = &left;
        while (source->type == PhysicalOperatorType::PROJECTION || source->type == PhysicalOperatorType::FILTER)
            source = &source->children[0].get();
        if (source->type != PhysicalOperatorType::TABLE_SCAN) return;
        auto &scan = source->Cast<PhysicalTableScan>();
        if (!scan.function.cardinality || !scan.projection_ids.empty() || !scan.bind_data ||
            scan.function.GetName() != "seq_scan") return;
        auto bound = scan.function.cardinality(ctx, scan.bind_data.get());
        if (!bound || !bound->has_max_cardinality) return;
        auto &arg = call.GetChildrenMutable()[0];
        auto stats = sumInputStats(left, arg);
        if (!stats || stats->GetType() != arg->GetReturnType()) return;
        vector<BaseStatistics> columns;
        columns.push_back(std::move(*stats));
        AggregateStatisticsInput data(call.BindInfo().get(), columns, bound.get());
        call.Function().GetStatisticsCallback()(ctx, call, data);
    }

    // Bound and remapped aggregates consume the same Lean-selected sharing instructions.
    PhysicalOperator &lowerAggregate(PhysicalOperator &left, idx_t rows,
                                     const vector<SharedTotal> &shared,
                                     vector<Expr> groupKeys, vector<Expr> calls, const Types &result_types,
                                     const PerfectKeys &perfect = {}, DenseRange dense = {}) {
        // The ordinary aggregate body follows the Lean instruction and is
        // still available if the bound signature or execution budget differs.
        if ((dense.file_scan != DConstants::INVALID_INDEX || DenseDecimalSum::fits(ctx, dense)) && shared.empty() && groupKeys.size() == 1 &&
            calls.size() == 1 && calls[0]->GetExpressionClass() == C::BOUND_AGGREGATE &&
            result_types == Types{LogicalType::BIGINT, LogicalType::DECIMAL(38, 2)} &&
            groupKeys[0]->GetExpressionClass() == C::BOUND_REF) {
            auto &call = calls[0]->Cast<BoundAggregateExpression>();
            auto &args = call.GetChildren();
            if (call.Function().GetName() == "sum" && !call.IsDistinct() && !call.GetFilter() &&
                !call.GetOrderBys() && args.size() == 1 && args[0]->GetExpressionClass() == C::BOUND_REF) {
                auto key = groupKeys[0]->Cast<BoundReferenceExpression>().Index();
                auto val = args[0]->Cast<BoundReferenceExpression>().Index();
                if (left.GetTypes().at(key) == LogicalType::BIGINT &&
                    left.GetTypes().at(val) == LogicalType::DECIMAL(15, 2)) {
                    if (dense.file_scan != DConstants::INVALID_INDEX) return fileSum(result_types, rows, dense);
                    auto &op = planner.Make<DenseDecimalSum>(result_types, rows, dense, key, val);
                    op.children.push_back(left);
                    return op;
                }
            }
        }
        vector<Expr> args;
        Types types;
        auto extract = [&](Expr &e) {
            if (!e) return;
            // A repeated column reference is the same input vector. Do not
            // deduplicate computed expressions or speculate volatile work.
            if (e->GetExpressionClass() == C::BOUND_REF) {
                for (idx_t i = 0; i < args.size(); ++i) {
                    if (args[i]->GetExpressionClass() == C::BOUND_REF &&
                        e->GetReturnType() == types[i] && e->Equals(*args[i])) {
                        e = ref(types, i);
                        return;
                    }
                }
            }
            types.push_back(e->GetReturnType());
            args.push_back(std::move(e));
            e = ref(types, args.size() - 1);
        };
        auto output = result_types;
        const auto groups = groupKeys.size();
        const auto original_calls = calls.size();
        // Lean certifies that the retained keys determine these columns.
        // FIRST therefore returns the same value (including NULL) for every
        // row of a group. Restore the original schema before any parent runs.
        if (!shared.empty() && shared.front().avg == original_calls) {
            vector<bool> dependent(groups, false);
            for (auto item : shared) dependent.at(item.sum) = true;
            vector<Expr> keys;
            Types reduced;
            vector<idx_t> positions(groups);
            for (idx_t i = 0; i < groups; ++i) {
                if (dependent[i]) continue;
                positions[i] = keys.size();
                reduced.push_back(output.at(i));
                keys.push_back(std::move(groupKeys[i]));
            }
            if (keys.empty()) throw Unsupported{"missing grouping determinant"};
            reduced.insert(reduced.end(), output.begin() + groups, output.end());
            auto &catalog = Catalog::GetSystemCatalog(ctx);
            auto &entry = catalog.GetEntry<AggregateFunctionCatalogEntry>(
                ctx, QualifiedName(catalog.GetName(), DEFAULT_SCHEMA, "first"));
            for (auto item : shared) {
                auto i = item.sum;
                positions[i] = reduced.size();
                vector<Expr> inputs;
                inputs.push_back(std::move(groupKeys[i]));
                auto fn = entry.functions.GetFunctionByArguments(ctx, {output.at(i)});
                calls.push_back(FunctionBinder(ctx).BindAggregateFunction(fn, std::move(inputs)));
                reduced.push_back(calls.back()->GetReturnType());
            }
            const auto kept = keys.size();
            auto &agg = lowerAggregate(left, rows, {}, std::move(keys), std::move(calls), reduced);
            vector<Expr> restore;
            for (auto i : positions) restore.push_back(ref(reduced, i));
            for (idx_t i = 0; i < original_calls; ++i) restore.push_back(ref(reduced, kept + i));
            auto &proj = planner.Make<PhysicalProjection>(output, std::move(restore), rows);
            proj.children.push_back(agg);
            return proj;
        }
        // Keep logical call indices stable during rewriting. Remove redundant
        // count states only after constructing the final projection.
        vector<bool> omit(original_calls, false);
        for (auto item : shared)
            if (item.denominator && item.denominator - 1 != item.avg) omit.at(item.avg) = true;
        vector<idx_t> slots;
        idx_t removed = 0;
        for (idx_t i = 0; i < original_calls; ++i) {
            slots.push_back(i - removed);
            if (omit[i]) ++removed;
        }
        auto resultRef = [&](idx_t i) -> Expr {
            auto slot = i < original_calls ? slots[i] : i - removed;
            return make_uniq<BoundReferenceExpression>(output.at(groups + i), groups + slot);
        };
        vector<Expr> finish;
        for (idx_t i = 0; i < groups; ++i) finish.push_back(ref(output, i));
        for (idx_t i = 0; i < original_calls; ++i) finish.push_back(resultRef(i));
        for (auto item : shared) {
            idx_t avg = item.avg, sum = item.sum;
            auto &v = calls.at(avg)->Cast<BoundAggregateExpression>();

            auto &arg = *v.GetChildren().at(0);
            auto type = arg.GetReturnType();
            if (sum == original_calls) {
                if (v.Function().GetName() != "sum" || v.IsDistinct() || v.GetFilter() ||
                    type != LogicalType::INTEGER || v.GetReturnType() != LogicalType::HUGEINT ||
                    arg.GetExpressionClass() != C::BOUND_FUNCTION)
                    throw Unsupported{"factored sum shape"};
                auto &fn = arg.Cast<BoundFunctionExpression>();
                auto &operands = fn.GetChildren();
                if (fn.Function().GetName() != "*" || operands.size() != 2 ||
                    operands[0]->GetExpressionClass() != C::BOUND_REF ||
                    operands[0]->GetReturnType() != LogicalType::INTEGER || !operands[1]->IsFoldable() ||
                    operands[1]->GetReturnType() != LogicalType::INTEGER)
                    throw Unsupported{"factored product shape"};
                vector<Expr> factors;
                factors.push_back(resultRef(avg));
                factors.push_back(
                    BoundCastExpression::AddCastToType(ctx, operands[1]->Copy(), LogicalType::HUGEINT));
                finish[groups + avg] =
                    FunctionBinder(ctx).BindScalarFunction(DEFAULT_SCHEMA, "*", std::move(factors), true);
                auto column = operands[0]->Copy();
                v.GetChildrenMutable()[0] = std::move(column);
                ++info.scales;
                continue;
            }
            if (avg == sum) {
                auto &catalog = Catalog::GetSystemCatalog(ctx);
                auto &entry = catalog.GetEntry<AggregateFunctionCatalogEntry>(
                    ctx, QualifiedName(catalog.GetName(), DEFAULT_SCHEMA, "sum"));
                auto fn = entry.functions.GetFunctionByArguments(ctx, {type});
                vector<Expr> inputs;
                inputs.push_back(arg.Copy());
                sum = calls.size();
                calls.push_back(FunctionBinder(ctx).BindAggregateFunction(fn, std::move(inputs)));
                output.push_back(calls.back()->GetReturnType());
            }
            auto &u = calls.at(sum)->Cast<BoundAggregateExpression>();
            ++info.averages;
            if (v.Function().GetName() != "avg" || u.Function().GetName() != "sum" || v.IsDistinct() ||
                u.IsDistinct() || v.GetFilter() || u.GetFilter() || !arg.Equals(*u.GetChildren().at(0)))
                throw Unsupported{"incompatible shared total"};
            if (type.id() != LogicalTypeId::DECIMAL) throw Unsupported{"shared total type"};
            auto denom = item.denominator ? item.denominator - 1 : avg;
            if (!item.denominator) {
                auto count = CountFun::GetFunctions().GetFunctionByArguments(ctx, {type});
                vector<Expr> arguments;
                arguments.push_back(arg.Copy());
                calls[avg] = FunctionBinder(ctx).BindAggregateFunction(count, std::move(arguments));
            } else if (denom == avg) {
                calls[avg] = FunctionBinder(ctx).BindAggregateFunction(CountStarFun::GetFunction(), {});
            } else {
                auto &count = calls.at(denom)->Cast<BoundAggregateExpression>();
                if (count.Function().GetName() != "count_star" || count.GetFilter() || count.IsDistinct())
                    throw Unsupported{"invalid shared denominator"};
            }
            output[groups + avg] = LogicalType::BIGINT;
            vector<Expr> divide;
            for (auto col : {sum, denom})
                divide.push_back(BoundCastExpression::AddCastToType(ctx, resultRef(col), LogicalType::DOUBLE));
            finish[groups + avg] =
                FunctionBinder(ctx).BindScalarFunction(DEFAULT_SCHEMA, "/", std::move(divide), true);
        }
        if (removed) {
            for (idx_t i = original_calls; i-- > 0;) {
                if (!omit[i]) continue;
                calls.erase(calls.begin() + i);
                output.erase(output.begin() + groups + i);
            }
        }
        vector<unique_ptr<BaseStatistics>> key_stats;
        vector<idx_t> bits;
        if (!perfect.empty() && perfect.size() == groups &&
            std::all_of(groupKeys.begin(), groupKeys.end(), [](const Expr &e) {
                return e->GetExpressionClass() == C::BOUND_REF &&
                       (e->GetReturnType() == LogicalType::VARCHAR || e->GetReturnType() == LogicalType::BIGINT);
            })) {
            for (idx_t i = 0; i < groups; ++i) {
                auto [lo, width] = perfect[i];
                if (output[i] == LogicalType::BIGINT) {
                    auto stats = NumericStats::CreateEmpty(output[i]);
                    NumericStats::SetMin(stats, Value::BIGINT(lo));
                    NumericStats::SetMax(stats, Value::BIGINT(lo + (idx_t(1) << width) - 2));
                    key_stats.push_back(make_uniq<BaseStatistics>(std::move(stats)));
                    bits.push_back(width);
                    continue;
                }
                vector<Expr> encode, decode;
                encode.push_back(std::move(groupKeys[i]));
                output[i] = LogicalType::UTINYINT;
                groupKeys[i] = make_uniq<BoundFunctionExpression>(
                    BoundScalarFunction(CMStringCompressFun::GetFunction(output[i])), std::move(encode), nullptr);
                decode.push_back(ref(output, i));
                finish[i] = make_uniq<BoundFunctionExpression>(
                    BoundScalarFunction(CMStringDecompressFun::GetFunction(output[i])), std::move(decode), nullptr);
                auto stats = NumericStats::CreateEmpty(output[i]);
                NumericStats::SetMin(stats, Value::UTINYINT(lo));
                NumericStats::SetMax(stats, Value::UTINYINT(lo + (idx_t(1) << width) - 2));
                key_stats.push_back(make_uniq<BaseStatistics>(std::move(stats)));
                bits.push_back(width);
            }
        }
        for (auto &key : groupKeys) extract(key);
        for (auto &e : calls) {
            auto &call = e->Cast<BoundAggregateExpression>();
            bindSumStatistics(left, call);
            for (auto &arg : call.GetChildrenMutable())
                extract(arg);
            extract(call.GetFilterMutable());
        }
        PhysicalOperator *input = &left;
        if (!args.empty()) {
            input = &planner.Make<PhysicalProjection>(types, std::move(args), left.estimated_cardinality);
            input->children.push_back(left);
        }
        auto &result = !bits.empty()
                           ? planner.Make<PhysicalPerfectHashAggregate>(ctx, output, std::move(calls),
                                                                        std::move(groupKeys), key_stats, bits, rows)
                           : groupKeys.empty()
                           ? planner.Make<PhysicalUngroupedAggregate>(
                                 output, std::move(calls), rows, TupleDataValidityType::CAN_HAVE_NULL_VALUES)
                           : planner.Make<PhysicalHashAggregate>(ctx, output, std::move(calls),
                                                                 std::move(groupKeys), rows);
        result.children.push_back(*input);
        if (shared.empty() && bits.empty()) return result;
        auto &projection = planner.Make<PhysicalProjection>(result_types, std::move(finish), rows);
        projection.children.push_back(result);
        return projection;
    }
    PhysicalOperator &build(const Program &code) {
        vector<PhysicalOperator *> built(code.size(), nullptr);
        vector<bool> node_consumed(code.size(), false);
        struct ScanMeta {
            idx_t id = 0, rows = 0;
            vector<idx_t> cols;
            bool is_scan = false;
            const IcebergLayout *layout = nullptr;
        };
        vector<ScanMeta> scan_meta(code.size());
        unordered_map<const PhysicalOperator *, idx_t> scan_origin;
        vector<idx_t> cte_prods;
        unordered_set<idx_t> cte_set;
        if (info.metrics.size() >= 10) {
            auto n_ctes = info.metrics[9];
            for (idx_t c = 0; c < n_ctes && 10 + c < info.metrics.size(); ++c) {
                auto p = info.metrics[10 + c];
                if (p < code.size()) {
                    cte_prods.push_back(p);
                    cte_set.insert(p);
                }
            }
        }
        unordered_map<idx_t, shared_ptr<ColumnDataCollection>> cte_tables;
        unordered_map<idx_t, vector<const_reference<PhysicalOperator>>> cte_scans;
        Code scanUses(input.nodes.size(), 0);
        for (auto &instruction : code)
            if (instruction.at(2) == 0 && instruction.at(3) == 0) ++scanUses.at(instruction.at(4));
        for (idx_t i = code.size(); i-- > 0;) {
            Reader in{code[i], ctx};
            auto hash = in.next();
            auto rows = in.next();
            vector<SharedTotal> shared;
            for (auto n = in.next(); n; --n) {
                shared.push_back({in.next(), in.next(), in.next()});
            }
            auto tag = in.next();
            Code layout;
            if (tag == 17) {
                for (auto n = in.next(); n; --n) layout.push_back(in.next());
                tag = in.next();
            }
            bool export_sum = tag == 16;
            bool combine_sum = tag == 19;
            if (export_sum || combine_sum) tag = in.next();
            DenseRange dense;
            if (tag == 22) {
                dense.file_scan = in.next();
                dense.file_key = in.next();
                dense.file_value = in.next();
                tag = in.next();
                if (tag != 5) throw Unsupported{"file SUM grouping"};
            }
            if (tag == 21) {
                dense = {in.next(), in.next(), true};
                tag = in.next();
                if (tag != 5) throw Unsupported{"dense SUM grouping"};
            }
            PerfectKeys perfect;
            if (tag == 15) {
                for (auto n = in.next(); n; --n) {
                    auto lo = in.next(), width = in.next();
                    perfect.emplace_back(lo, width);
                }
                tag = in.next();
                if (tag != 5) throw Unsupported{"perfect hash grouping"};
            }
            auto child = [&]() -> PhysicalOperator & {
                auto target = i + 1 + in.next();
                if (cte_tables.count(target)) {
                    auto &prod = *built.at(target);
                    auto &sc_op = planner.Make<PhysicalColumnDataScan>(
                        prod.GetTypes(), PhysicalOperatorType::CTE_SCAN, prod.estimated_cardinality,
                        TableIndex(target));
                    auto &sc = sc_op.Cast<PhysicalColumnDataScan>();
                    sc.collection = *cte_tables[target];
                    cte_scans[target].push_back(sc);
                    return sc_op;
                }
                if (node_consumed[target] && scan_meta[target].is_scan) {
                    auto &sm = scan_meta[target];
                    auto &cloned = scan(*input.nodes.at(sm.id), sm.rows, sm.cols, true, sm.layout);
                    if (cloned.type == PhysicalOperatorType::TABLE_SCAN) scan_origin[&cloned] = target;
                    return cloned;
                }
                node_consumed[target] = true;
                return *built.at(target);
            };
            if (tag == 0) {
                auto id = in.next();
                auto n_cols = in.next();
                vector<idx_t> cols;
                cols.reserve(n_cols);
                for (idx_t c = 0; c < n_cols; ++c)
                    cols.push_back(in.next());
                auto selected = in.pos < in.code.size() ? in.next() : 0;
                const IcebergLayout *layout = nullptr;
                auto alternatives = input.layouts.scans.find(id);
                if (alternatives != input.layouts.scans.end()) {
                    layout = alternatives->second.at(selected);
                    info.layouts.emplace_back(layout->table, layout->label);
                } else if (selected) throw Unsupported{"unknown Iceberg layout"};
                scan_meta[i] = {id, rows, cols, true, layout};
                auto &lg = *input.nodes.at(id);
                bool can_copy = lg.type == Op::LOGICAL_GET &&
                                (lg.Cast<LogicalGet>().GetTable() != nullptr ||
                                 lg.Cast<LogicalGet>().function.GetName() == "iceberg_scan") &&
                                lg.Cast<LogicalGet>().bind_data &&
                                !lg.Cast<LogicalGet>().extra_info.sample_options;
                built[i] = &scan(lg, rows, cols, can_copy || (--scanUses.at(id) > 0), layout);
                if (built[i]->type == PhysicalOperatorType::TABLE_SCAN) scan_origin[built[i]] = i;
            } else if (tag == 23) {
                built[i] = &alignedMerge(in, rows);
            } else if (tag == 8) {
                auto n = in.next();
                Types empty;
                for (auto *node : input.nodes) {
                    if (node->types.size() == n &&
                        std::equal(node->types.begin(), node->types.end(), in.code.begin() + in.pos,
                                   [](const LogicalType &t, idx_t kind) { return type_code(t) == kind; })) {
                        empty = node->types;
                        break;
                    }
                }
                in.pos += n;
                if (empty.size() != n) throw Unsupported{"empty schema"};
                built[i] = &planner.Make<PhysicalEmptyResult>(empty, 0);
            } else if (tag == 10) {
                auto n_cols = in.next();
                Types col_types;
                col_types.reserve(n_cols);
                for (idx_t c = 0; c < n_cols; ++c) {
                    auto tk = in.next();
                    if (tk == 0)
                        col_types.push_back(LogicalType::BIGINT);
                    else if (tk == 1)
                        col_types.push_back(LogicalType::VARCHAR);
                    else if (tk == 2)
                        col_types.push_back(LogicalType::BOOLEAN);
                    else if (tk == 3)
                        col_types.push_back(LogicalType::DATE);
                    else
                        throw Unsupported{"values type"};
                }
                auto n_rows = in.next();
                auto collection = make_uniq<ColumnDataCollection>(ctx, col_types);
                ColumnDataAppendState append_state;
                collection->InitializeAppend(append_state);
                DataChunk chunk;
                chunk.Initialize(ctx, col_types);
                for (idx_t r = 0; r < n_rows; ++r) {
                    for (idx_t c = 0; c < n_cols; ++c) {
                        auto expr = in.value(col_types);
                        if (expr->GetExpressionClass() != C::BOUND_CONSTANT)
                            throw Unsupported{"non-constant values cell"};
                        auto val = expr->Cast<BoundConstantExpression>().GetValue();
                        if (!val.IsNull() && val.type() != col_types[c])
                            val = val.DefaultCastAs(col_types[c]);
                        chunk.data[c].SetValue(chunk.size(), val);
                    }
                    chunk.SetCardinalityUnsafe(chunk.size() + 1);
                    if (chunk.size() == STANDARD_VECTOR_SIZE) {
                        collection->Append(append_state, chunk);
                        chunk.Reset();
                    }
                }
                if (chunk.size() > 0) collection->Append(append_state, chunk);
                built[i] = &planner.Make<PhysicalColumnDataScan>(
                    col_types, PhysicalOperatorType::COLUMN_DATA_SCAN, n_rows, std::move(collection));
            } else {
                auto &left = child();
                auto &types = left.GetTypes();
                auto plan = &left;
                if (tag == 2 || tag == 7 || tag == 18) {
                    vector<Expr> predicates;
                    auto predicate = in.condition(types);
                    if (tag != 18 || !pushStringFilter(left, predicate)) {
                        predicates.push_back(std::move(predicate));
                        plan = &planner.Make<PhysicalFilter>(types, std::move(predicates), rows);
                        plan->children.push_back(left);
                    }
                }
                if (tag == 13 || tag == 14) {
                    // Lean-planned scan-level filter pushdown (ScanFilter.lean).
                    // tag 13 = Filter(Scan), tag 14 = Calc(Scan) = Filter + Project.
                    if (left.type != PhysicalOperatorType::TABLE_SCAN)
                        throw Unsupported{"lean scan filter target"};
                    auto &scan = left.Cast<PhysicalTableScan>();
                    auto n_pushed = in.next();
                    vector<Expr> fallback_preds;
                    for (idx_t k = 0; k < n_pushed; ++k) {
                        auto col = in.next();
                        auto op_code = in.next();
                        auto col_type = types.at(col);
                        bool can_push = scan.function.filter_pushdown && scan.projection_ids.empty() &&
                                        col < scan.column_ids.size() && !scan.column_ids[col].IsVirtualColumn();
                        if (op_code == 5 || op_code == 6) {
                            auto nt = op_code == 5 ? E::OPERATOR_IS_NULL : E::OPERATOR_IS_NOT_NULL;
                            if (can_push) {
                                auto expr = ExpressionFilter::CreateNullCheckExpression(
                                    make_uniq<BoundReferenceExpression>(col_type, 0), nt);
                                attachScanFilterExpr(scan, col, std::move(expr));
                            } else {
                                auto op = make_uniq<BoundOperatorExpression>(nt, LogicalType::BOOLEAN);
                                op->GetChildrenMutable().push_back(ref(types, col));
                                fallback_preds.push_back(std::move(op));
                            }
                        } else {
                            auto lit = in.value(types);
                            auto cmp = op_code == 0   ? E::COMPARE_EQUAL
                                       : op_code == 1 ? E::COMPARE_LESSTHAN
                                       : op_code == 2 ? E::COMPARE_LESSTHANOREQUALTO
                                       : op_code == 3 ? E::COMPARE_GREATERTHAN
                                                      : E::COMPARE_GREATERTHANOREQUALTO;
                            bool pushed = false;
                            if (can_push && lit->GetExpressionClass() == C::BOUND_CONSTANT) {
                                auto val = lit->Cast<BoundConstantExpression>().GetValue();
                                if (!val.IsNull()) {
                                    if (val.type() != col_type) {
                                        auto narrowed = val.DefaultTryCastAs(col_type);
                                        if (narrowed.has_value() && !narrowed->IsNull()) {
                                            auto rt = narrowed->DefaultTryCastAs(val.type());
                                            if (rt.has_value() && *rt == val) {
                                                val = std::move(*narrowed);
                                            }
                                        }
                                    }
                                    if (val.type() == col_type) {
                                        auto filter =
                                            ExpressionFilter::CreateComparisonFilter(cmp, std::move(val));
                                        attachScanFilterExpr(scan, col, std::move(filter->expr));
                                        pushed = true;
                                    }
                                }
                            }
                            if (!pushed) {
                                auto rhs = lit->GetReturnType() == col_type
                                               ? std::move(lit)
                                               : BoundCastExpression::AddCastToType(ctx, std::move(lit),
                                                                                    col_type);
                                fallback_preds.push_back(BoundComparisonExpression::Bind(
                                    ctx, cmp, ref(types, col), std::move(rhs)));
                            }
                        }
                    }
                    if (tag == 13) {
                        if (in.pos != in.code.size()) fallback_preds.push_back(in.condition(types));
                    } else {
                        if (in.next()) fallback_preds.push_back(in.condition(types));
                    }
                    scan.estimated_cardinality = rows;
                    if (!fallback_preds.empty()) {
                        plan = &planner.Make<PhysicalFilter>(types, std::move(fallback_preds), rows);
                        plan->children.push_back(left);
                    }
                    if (tag == 14) {
                        vector<Expr> select;
                        auto n_exprs = in.next();
                        for (idx_t j = 0; j < n_exprs; ++j)
                            select.push_back(in.value(types));
                        Types result;
                        for (auto &e : select)
                            result.push_back(e->GetReturnType());
                        auto &project = planner.Make<PhysicalProjection>(result, std::move(select), rows);
                        project.children.push_back(*plan);
                        plan = &project;
                    }
                } else if (tag == 12) {
                    // Lean fused this projection into the single-use table scan.
                    if (left.type != PhysicalOperatorType::TABLE_SCAN || in.next() != types.size())
                        throw Unsupported{"scan projection layout"};
                    auto oit = scan_origin.find(&left);
                    if (oit != scan_origin.end() && scan_meta[oit->second].is_scan) {
                        scan_meta[i] = scan_meta[oit->second];
                    }
                    ++info.pruned;
                } else if (tag == 1 || tag == 7) {
                    vector<Expr> select;
                    auto n = in.next();
                    for (idx_t j = 0; j < n; ++j)
                        select.push_back(in.value(types));
                    Types result;
                    for (auto &e : select)
                        result.push_back(e->GetReturnType());
                    auto &project = planner.Make<PhysicalProjection>(result, std::move(select), rows);
                    project.children.push_back(*plan);
                    plan = &project;
                } else if (tag == 20) {
                    // Identity after applying the Lean hash-join output layout.
                    plan = &left;
                } else if (tag == 3) {
                    plan = &join(in, left, child(), hash, rows, built, layout, scan_origin);
                } else if (tag == 4) {
                    auto off = in.next(), fetch = in.next(), n = in.next();
                    if (n) {
                        vector<BoundOrderByNode> keys;
                        Code columns;
                        for (idx_t j = 0; j < types.size(); ++j)
                            columns.push_back(j);
                        for (idx_t j = 0; j < n; ++j) {
                            auto col = in.next(), desc = in.next(), first = in.next();
                            keys.emplace_back(desc ? OrderType::DESCENDING : OrderType::ASCENDING,
                                              first ? OrderByNullType::NULLS_FIRST
                                                    : OrderByNullType::NULLS_LAST,
                                              ref(types, col));
                        }
                        if (fetch) {
                            ++info.limits;
                            shared_ptr<DynamicFilterData> boundary;
                            if (in.pos < in.code.size()) {
                                auto node = in.next(), col = in.next(), desc = in.next();
                                vector<PhysicalTableScan *> scans;
                                collectScansForNode(left, node, scan_origin, scans);
                                if (scans.size() == 1) {
                                    auto &scan = *scans[0];
                                    if (scan.function.filter_pushdown && scan.projection_ids.empty() &&
                                        col < scan.column_ids.size() && !scan.column_ids[col].IsVirtualColumn()) {
                                        auto &ty = scan.GetTypes().at(col);
                                        auto cmp = desc ? E::COMPARE_GREATERTHANOREQUALTO : E::COMPARE_LESSTHANOREQUALTO;
                                        boundary = make_shared_ptr<DynamicFilterData>(cmp, Value(ty));
                                        attachScanFilterExpr(scan, col, CreateOptionalFilterExpression(
                                            CreateDynamicFilterExpression(boundary, ty), ty));
                                    }
                                }
                            }
                            plan = &planner.Make<PhysicalTopN>(types, std::move(keys), fetch - 1, off,
                                                               std::move(boundary), rows);
                            plan->children.push_back(left);
                            fetch = 0;
                            off = 0;
                        } else {
                            plan = &planner.Make<PhysicalOrder>(types, std::move(keys), std::move(columns), rows);
                            plan->children.push_back(left);
                        }
                    }
                    if (fetch || off) {
                        ++info.limits;
                        auto &limit = planner.Make<PhysicalStreamingLimit>(
                            types, fetch ? BoundLimitNode::ConstantValue(fetch - 1) : BoundLimitNode(),
                            BoundLimitNode::ConstantValue(off), rows, false);
                        limit.children.push_back(*plan);
                        plan = &limit;
                    }
                } else if (tag == 5 || tag == 9) {
                    // Reuse bound functions with the identical specification and input types.
                    bool bind_states = export_sum || combine_sum;
                    LogicalOperator *op = nullptr;
                    auto saved_pos = in.pos;
                    vector<Expr> override_groups;
                    bool has_override_groups = false;
                    for (idx_t k = 0; !bind_states && k < input.code.size(); ++k) {
                        auto &c = input.code[k];
                        // Bound keys and calls are copied by aggregate(). A factorized
                        // plan may instantiate one bound signature multiple times.
                        bool reusable = tag == 5 && c[0] == tag &&
                                        input.nodes[k]->type == Op::LOGICAL_AGGREGATE_AND_GROUP_BY;
                        if ((!used[k] || reusable) && c[0] == tag &&
                            std::equal(c.begin() + 2, c.end(), in.code.begin() + in.pos, in.code.end()) &&
                            compatible(*input.nodes[k], types)) {
                            used[k] = true;
                            op = input.nodes[k];
                            break;
                        }
                    }
                    if (!op && tag == 5) {
                        for (idx_t k = 0; !bind_states && k < input.code.size(); ++k) {
                            auto &c = input.code[k];
                            if (used[k] || c[0] != 5 ||
                                !std::equal(c.begin() + 2, c.end(), in.code.begin() + in.pos, in.code.end()))
                                continue;
                            auto &target = input.nodes[k]->children[0]->types;
                            if (target.size() != types.size()) continue;
                            vector<Expr> adapt;
                            for (idx_t j = 0; j < types.size(); ++j) {
                                if (types[j] == target[j])
                                    adapt.push_back(ref(types, j));
                                else if (types[j].id() == LogicalTypeId::DECIMAL &&
                                         target[j].id() == LogicalTypeId::DECIMAL &&
                                         DecimalType::GetScale(types[j]) == DecimalType::GetScale(target[j]))
                                    adapt.push_back(
                                        BoundCastExpression::AddCastToType(ctx, ref(types, j), target[j]));
                                else
                                    break;
                            }
                            if (adapt.size() == types.size()) {
                                plan = &planner.Make<PhysicalProjection>(target, std::move(adapt),
                                                                         left.estimated_cardinality);
                                plan->children.push_back(left);
                                op = input.nodes[k];
                                used[k] = true;
                                break;
                            }
                        }
                    }
                    if (!op && tag == 5) {
                        // Decorrelated aggregate: parse new group keys and match calls against an
                        // originally ungrouped aggregate node.
                        in.pos = saved_pos;
                        auto g_count = in.next();
                        for (idx_t j = 0; j < g_count; ++j)
                            override_groups.push_back(in.value(types));
                        for (idx_t k = 0; !bind_states && k < input.code.size(); ++k) {
                            auto &c = input.code[k];
                            if (c[0] != 5 || c.size() < 4 || c[2] != 0 ||
                                input.nodes[k]->type != Op::LOGICAL_AGGREGATE_AND_GROUP_BY)
                                continue;
                            if (std::equal(c.begin() + 3, c.end(), in.code.begin() + in.pos, in.code.end()) &&
                                compatible(*input.nodes[k], types)) {
                                used[k] = true;
                                op = input.nodes[k];
                                has_override_groups = true;
                                break;
                            }
                        }
                    }
                    if (!op && tag == 5) {
                        // Synthesized aggregate (e.g., from rollup/factorization rules):
                        // bind group keys and aggregate calls directly against DuckDB's catalog.
                        in.pos = saved_pos;
                        auto g_count = in.next();
                        vector<Expr> syn_groups;
                        Types out_types;
                        for (idx_t j = 0; j < g_count; ++j) {
                            auto ge = in.value(types);
                            out_types.push_back(ge->GetReturnType());
                            syn_groups.push_back(std::move(ge));
                        }
                        auto c_count = in.next();
                        vector<Expr> syn_calls;
                        auto &catalog = Catalog::GetSystemCatalog(ctx);
                        FunctionBinder binder(ctx);
                        for (idx_t j = 0; j < c_count; ++j) {
                            bool is_dist = in.next() == 1;
                            auto kind = in.next();
                            Expr agg_expr;
                            if (kind == 0) {
                                agg_expr = binder.BindAggregateFunction(CountStarFun::GetFunction(), {}, nullptr,
                                                                        is_dist ? AggregateType::DISTINCT
                                                                                : AggregateType::NON_DISTINCT);
                            } else {
                                auto arg = in.value(types);
                                auto atype = arg->GetReturnType();
                                vector<Expr> args;
                                args.push_back(std::move(arg));
                                string fname;
                                if (kind == 1)
                                    fname = "count";
                                else if (kind == 2)
                                    fname = combine_sum && atype.IsAggregateState() ? "combine_aggr" : "sum";
                                else if (kind == 3)
                                    fname = "min";
                                else if (kind == 4)
                                    fname = "max";
                                else if (kind == 5)
                                    fname = "avg";
                                else
                                    throw Unsupported{"synthesized aggregate kind"};
                                auto &entry = catalog.GetEntry<AggregateFunctionCatalogEntry>(
                                    ctx, QualifiedName(catalog.GetName(), DEFAULT_SCHEMA, Identifier(fname)));
                                auto fn = entry.functions.GetFunctionByArguments(ctx, {atype});
                                agg_expr = binder.BindAggregateFunction(fn, std::move(args), nullptr,
                                                                        is_dist ? AggregateType::DISTINCT
                                                                                : AggregateType::NON_DISTINCT);
                            }
                            auto filt = in.condition(types);
                            if (!(filt->GetExpressionClass() == C::BOUND_CONSTANT &&
                                  filt->Cast<BoundConstantExpression>().GetValue() == Value::BOOLEAN(true))) {
                                agg_expr->Cast<BoundAggregateExpression>().GetFilterMutable() = std::move(filt);
                            }
                            // Restrict exported states to exact, full-width SUMs.
                            // Other types retain the ordinary SUM-of-SUM path.
                            if (export_sum && !is_dist && kind == 2 && c_count == 1 &&
                                agg_expr->GetReturnType().id() == LogicalTypeId::DECIMAL &&
                                DecimalType::GetWidth(agg_expr->GetReturnType()) == 38) {
                                agg_expr = ExportAggregateFunction::Bind(
                                    unique_ptr_cast<Expression, BoundAggregateExpression>(std::move(agg_expr)));
                            }
                            out_types.push_back(agg_expr->GetReturnType());
                            syn_calls.push_back(std::move(agg_expr));
                        }
                        if (in.pos != in.code.size()) throw Unsupported{"synthesized aggregate trailing bytes"};
                        plan = &lowerAggregate(*plan, rows, shared, std::move(syn_groups),
                                               std::move(syn_calls), out_types, perfect, dense);
                        if (combine_sum && out_types.back().IsAggregateState()) {
                            vector<Expr> final_args, select;
                            for (idx_t j = 0; j < g_count; ++j) select.push_back(ref(out_types, j));
                            final_args.push_back(ref(out_types, g_count));
                            select.push_back(binder.BindScalarFunction(DEFAULT_SCHEMA, "finalize", std::move(final_args)));
                            out_types.back() = select.back()->GetReturnType();
                            auto &finalized = planner.Make<PhysicalProjection>(out_types, std::move(select), rows);
                            finalized.children.push_back(*plan);
                            plan = &finalized;
                        }
                    } else if (!op && tag == 9) {
                        // Synthesized window with WindowFn.aggregate (unbounded frame):
                        // [9, child_rel,
                        //  n_part, part_col_0, ...,
                        //  n_order, (ord_col, desc, nulls_first)*,
                        //  n_fns, fn_0, ...]
                        // where fn_k for WindowFn.aggregate is:
                        //  3, is_distinct (0|1), agg_kind (0=count*, 1=count, 2=sum, 3=min, 4=max),
                        //  [arg_expr if agg_kind != 0], filter_pred
                        in.pos = saved_pos;
                        auto p_count = in.next();
                        vector<idx_t> part_cols;
                        part_cols.reserve(p_count);
                        for (idx_t j = 0; j < p_count; ++j) {
                            auto col = in.next();
                            if (col >= types.size()) throw Unsupported{"window partition column"};
                            part_cols.push_back(col);
                        }
                        auto o_count = in.next();
                        vector<BoundOrderByNode> ord_keys;
                        ord_keys.reserve(o_count);
                        for (idx_t j = 0; j < o_count; ++j) {
                            auto col = in.next(), desc = in.next(), first = in.next();
                            if (col >= types.size()) throw Unsupported{"window order column"};
                            ord_keys.emplace_back(desc ? OrderType::DESCENDING : OrderType::ASCENDING,
                                                  first ? OrderByNullType::NULLS_FIRST
                                                        : OrderByNullType::NULLS_LAST,
                                                  ref(types, col));
                        }
                        auto f_count = in.next();
                        if (!f_count) throw Unsupported{"empty synthesized window"};
                        Types out_types = types;
                        vector<Expr> win_exprs;
                        win_exprs.reserve(f_count);
                        auto &catalog = Catalog::GetSystemCatalog(ctx);
                        FunctionBinder binder(ctx);
                        for (idx_t j = 0; j < f_count; ++j) {
                            auto fn_tag = in.next();
                            if (fn_tag != 3) throw Unsupported{"synthesized window function kind"};
                            auto dist_flag = in.next();
                            if (dist_flag > 1) throw Unsupported{"synthesized window distinct flag"};
                            bool is_dist = dist_flag == 1;
                            auto kind = in.next();
                            Expr agg_expr;
                            if (kind == 0) {
                                agg_expr = binder.BindAggregateFunction(
                                    CountStarFun::GetFunction(), {}, nullptr,
                                    is_dist ? AggregateType::DISTINCT : AggregateType::NON_DISTINCT);
                            } else {
                                auto arg = in.value(types);
                                auto atype = arg->GetReturnType();
                                vector<Expr> args;
                                args.push_back(std::move(arg));
                                string fname;
                                if (kind == 1)
                                    fname = "count";
                                else if (kind == 2)
                                    fname = "sum";
                                else if (kind == 3)
                                    fname = "min";
                                else if (kind == 4)
                                    fname = "max";
                                else
                                    throw Unsupported{"synthesized window aggregate kind"};
                                auto &entry = catalog.GetEntry<AggregateFunctionCatalogEntry>(
                                    ctx, QualifiedName(catalog.GetName(), DEFAULT_SCHEMA, Identifier(fname)));
                                auto fn = entry.functions.GetFunctionByArguments(ctx, {atype});
                                agg_expr = binder.BindAggregateFunction(
                                    fn, std::move(args), nullptr,
                                    is_dist ? AggregateType::DISTINCT : AggregateType::NON_DISTINCT);
                            }
                            auto filt = in.condition(types);
                            auto &agg = agg_expr->Cast<BoundAggregateExpression>();
                            auto w_expr = make_uniq<BoundWindowExpression>(
                                agg.GetReturnType(), make_uniq<BoundAggregateFunction>(agg.Function()),
                                nullptr, agg.BindInfo() ? agg.BindInfo()->Copy() : nullptr);
                            for (auto &ch : agg.GetChildrenMutable())
                                w_expr->GetChildrenMutable().push_back(std::move(ch));
                            for (auto pcol : part_cols)
                                w_expr->PartitionsMutable().push_back(ref(types, pcol));
                            for (auto &ok : ord_keys)
                                w_expr->OrderByMutable().emplace_back(ok.type, ok.null_order,
                                                                      ok.expression->Copy());
                            if (!(filt->GetExpressionClass() == C::BOUND_CONSTANT &&
                                  !filt->Cast<BoundConstantExpression>().GetValue().IsNull() &&
                                  filt->Cast<BoundConstantExpression>().GetValue() == Value::BOOLEAN(true))) {
                                w_expr->FilterMutable() = std::move(filt);
                            }
                            w_expr->DistinctMutable() = is_dist;
                            w_expr->IgnoreNullsMutable() = false;
                            w_expr->WindowStartMutable() = WindowBoundary::UNBOUNDED_PRECEDING;
                            w_expr->WindowEndMutable() = WindowBoundary::UNBOUNDED_FOLLOWING;
                            w_expr->WindowExcludeMutable() = WindowExcludeMode::NO_OTHER;
                            out_types.push_back(w_expr->GetReturnType());
                            win_exprs.push_back(std::move(w_expr));
                        }
                        if (in.pos != in.code.size()) throw Unsupported{"synthesized window trailing bytes"};
                        auto &window =
                            planner.Make<PhysicalWindow>(std::move(out_types), std::move(win_exprs), rows);
                        window.children.push_back(*plan);
                        plan = &window;
                    } else if (!op) {
                        string msg = "aggregate binding";
                        for (auto &t : types)
                            msg += " " + t.ToString();
                        throw Unsupported{msg};
                    } else {
                        in.pos = in.code.size();
                        plan = &aggregate(*op, *plan, rows, shared,
                                          has_override_groups ? &override_groups : nullptr, perfect, dense);
                    }
                } else if (tag == 6) {
                    auto &right = child();
                    auto all = in.next(), kind = in.next();
                    PhysicalOperator *rchild = &right;
                    if (!kind && types.size() == right.GetTypes().size() && types != right.GetTypes()) {
                        vector<Expr> casts;
                        casts.reserve(types.size());
                        for (idx_t c = 0; c < types.size(); ++c) {
                            auto e = ref(right.GetTypes(), c);
                            if (right.GetTypes()[c] != types[c])
                                e = BoundCastExpression::AddCastToType(ctx, std::move(e), types[c]);
                            casts.push_back(std::move(e));
                        }
                        auto &cast_proj = planner.Make<PhysicalProjection>(types, std::move(casts),
                                                                           right.estimated_cardinality);
                        cast_proj.children.push_back(right);
                        rchild = &cast_proj;
                    }
                    if (types != rchild->GetTypes()) throw Unsupported{"set types"};
                    if (!kind) {
                        ArenaLinkedList<reference<PhysicalOperator>> children(planner.ArenaRef());
                        children.push_back(left);
                        children.push_back(*rchild);
                        plan = &planner.Make<PhysicalUnion>(types, children, rows, false);
                    } else {
                        if (all) throw Unsupported{"multiset difference or intersection"};
                        auto join = kind == 1 ? JoinType::SEMI : JoinType::ANTI;
                        LogicalComparisonJoin op(join);
                        op.types = types;
                        for (idx_t col = 0; col < types.size(); ++col)
                            op.conditions.emplace_back(ref(types, col), ref(types, col),
                                                       E::COMPARE_NOT_DISTINCT_FROM);
                        plan = &planner.Make<PhysicalHashJoin>(op, left, right, std::move(op.conditions),
                                                               join, rows);
                    }
                    if (!all) plan = &distinct(*plan, rows);
                } else if (tag != 2 && tag != 18)
                    throw Unsupported{"operator encoding"};
                built[i] = plan;
            }
            if (in.pos != in.code.size()) throw Unsupported{"trailing instruction"};
            if (cte_set.count(i) && built[i]) {
                cte_tables[i] = make_shared_ptr<ColumnDataCollection>(ctx, built[i]->GetTypes());
            }
            ++info.executed;
        }
        PhysicalOperator *root = built.at(0);
        for (auto it = cte_prods.rbegin(); it != cte_prods.rend(); ++it) {
            auto p = *it;
            if (!cte_tables.count(p) || cte_scans[p].empty()) continue;
            auto &cte_op = planner.Make<PhysicalCTE>(
                Identifier("cte_" + std::to_string(p)), TableIndex(p), root->GetTypes(),
                *built.at(p), *root, root->estimated_cardinality);
            auto &cte = cte_op.Cast<PhysicalCTE>();
            cte.working_table = cte_tables[p];
            cte.cte_scans = std::move(cte_scans[p]);
            root = &cte_op;
        }
        return *root;
    }
};

PhysicalOperator &restoreTypes(ClientContext &ctx, PhysicalPlan &planner, PhysicalOperator &root,
                               const Types &types) {
    if (types.size() != root.GetTypes().size()) throw Unsupported{"output width"};
    bool same = true;
    for (idx_t i = 0; i < types.size(); ++i)
        same &= types[i].EqualsIncludingCollation(root.GetTypes()[i]);
    if (same) return root;
    // Constant folding in the IR can narrow an integral literal.
    vector<Expr> output;
    for (idx_t i = 0; i < types.size(); ++i) {
        auto &actual = root.GetTypes()[i];
        if (types[i].EqualsIncludingCollation(actual))
            output.push_back(ref(root.GetTypes(), i));
        else if (actual.id() == LogicalTypeId::INTEGER &&
                 (types[i].id() == LogicalTypeId::BIGINT || types[i].id() == LogicalTypeId::HUGEINT))
            output.push_back(BoundCastExpression::AddCastToType(ctx, ref(root.GetTypes(), i), types[i]));
        else
            throw Unsupported{"output type " + actual.ToString() + " expected " + types[i].ToString()};
    }
    auto &proj = planner.Make<PhysicalProjection>(types, std::move(output), root.estimated_cardinality);
    proj.children.push_back(root);
    return proj;
}

// Hash-join worker tasks obtain their executor from the active ClientContext.
// Verify that the EXECUTE wrapper kept the supplied plan and start the
// execution clock only after the wrapper itself has finished preparation.
struct ExecutionClock final : ClientContextState {
    PhysicalOperator &root;
    Clock::time_point start{};
    explicit ExecutionClock(PhysicalOperator &root) : root(root) {}
    bool CanRequestRebind() override { return true; }
    RebindQueryInfo OnFinalizePrepare(ClientContext &, PreparedStatementData &data,
                                      PreparedStatementMode) override {
        auto &op = data.physical_plan->Root();
        if (op.type != PhysicalOperatorType::EXECUTE || &op.Cast<PhysicalExecute>().plan != &root)
            throw InternalException("physical execution handle was rebound");
        start = Clock::now();
        return RebindQueryInfo::DO_NOT_REBIND;
    }
};

unique_ptr<QueryResult> execute(Connection &con, shared_ptr<PreparedStatementData> data, idx_t &elapsed) {
    PreparedStatementInfo signature;
    signature.statement_type = data->statement_type;
    signature.types = data->types;
    signature.names = data->names;
    signature.properties = data->properties;
    const string name = "__summon_physical_execution";
    con.context->RunFunctionInTransaction([&] {
        auto &plans = con.context->client_data->prepared_statements;
        if (!plans.emplace(Identifier(name), data).second)
            throw InvalidInputException("physical execution handle already in use");
    });
    PreparedStatement handle(con.context, name, "", std::move(signature));
    auto timer = make_shared_ptr<ExecutionClock>(data->physical_plan->Root());
    auto &registry = *con.context->registered_state;
    registry.Insert(name, timer);
    struct Cleanup {
        RegisteredStateManager &registry;
        const string &name;
        ~Cleanup() { registry.Remove(name); }
    } cleanup{registry, name};
    auto result = handle.Execute();
    elapsed = micros(timer->start);
    if (!result->HasError() && timer->start == Clock::time_point{})
        throw InternalException("physical execution start missing");
    return result;
}

// DuckDB invokes this callback immediately after Bind, before its dependent
// join lowering. Take ownership so CreatePlan has no tree left to rewrite.
struct Capture {
    ClientContext &context;
    unique_ptr<LogicalOperator> plan;
    static thread_local Capture *active;
    explicit Capture(ClientContext &ctx) : context(ctx) {
        if (active) throw std::runtime_error("nested candidate bind");
        active = this;
    }
    ~Capture() { active = nullptr; }
};
thread_local Capture *Capture::active = nullptr;
void installHook(DuckDB &db) {
    PlannerExtension ext;
    ext.post_bind_function = [](PlannerExtensionInput &in, BoundStatement &bound) {
        auto capture = Capture::active;
        if (!capture || &capture->context != &in.context) return;
        if (capture->plan || !bound.plan) throw std::runtime_error("unexpected post-bind event");
        capture->plan = std::move(bound.plan);
    };
    PlannerExtension::Register(db.instance->config, std::move(ext));
}

void dumpPlanTree(std::ostream &out, const PhysicalOperator &op, int indent) {
    for (int i = 0; i < indent; ++i)
        out << "  ";
    out << "- " << op.GetName() << " (est=" << op.estimated_cardinality << ")";
    auto params = op.ParamsToString();
    vector<string> parts;
    for (auto &kv : params) {
        if (kv.first == "Estimated Cardinality" || kv.first == "__estimated_cardinality__") continue;
        string val = kv.second;
        for (char &ch : val)
            if (ch == '\n') ch = ' ';
        if (!val.empty()) parts.push_back(kv.first + "=" + val);
    }
    if (!parts.empty()) {
        out << " | ";
        for (size_t i = 0; i < parts.size(); ++i) {
            if (i) out << " ; ";
            out << parts[i];
        }
    }
    out << "\n";
    for (auto &ch : op.children)
        dumpPlanTree(out, ch.get(), indent + 1);
}

unique_ptr<QueryResult> candidate(Connection &con, const string &sql, TestInfo &info) {
    auto start = Clock::now();
    if (!info.path.empty()) {
        for (auto suffix : {".bound", ".input", ".stats", ".selected", ".physical", ".tree"})
            std::ofstream(info.path + suffix);
    }
    auto statements = con.ExtractStatements(sql);
    if (statements.size() != 1 || statements[0]->type != StatementType::SELECT_STATEMENT)
        throw std::runtime_error("expected one SELECT");
    auto &ctx = *con.context;
    PlanTransaction txn(con);
    auto prepared = make_shared_ptr<PreparedStatementData>(StatementType::SELECT_STATEMENT);
    prepared->unbound_statement = statements[0]->Copy();
    ctx.RunFunctionInTransaction([&] {
        try {
            Planner bound(ctx);
            {
                Capture capture(ctx);
                bound.CreatePlan(std::move(statements[0]));
                if (bound.plan || !capture.plan)
                    throw std::runtime_error("post-bind hook did not capture plan");
                bound.plan = std::move(capture.plan);
                ++info.hooks;
            }
            if (!info.path.empty()) std::ofstream(info.path + ".bound") << bound.plan->ToString();
            Import tree;
            tree.path = info.path;
            auto &plan = *bound.plan;
            plan.ResolveOperatorTypes();
            info.binding = micros(start);
            start = Clock::now();
            tree.visit(plan, ctx);
            tree.emitNativeConstraints();
            tree.emitIcebergForeignKeys();
            info.imported = tree.code.size();
            if (!info.path.empty()) {
                std::ofstream raw(info.path + ".input");
                for (const auto &row : tree.code) {
                    for (auto arg : row)
                        raw << arg << " ";
                    raw << "\n";
                }
            }
            auto wire = tree.code;

            for (auto &p : tree.profiles)
                wire.push_back(std::move(p));
            auto output = optimize(info, wire);
            if (!info.path.empty()) {
                std::ofstream trace(info.path + ".selected");
                for (auto &row : output) {
                    for (auto n : row)
                        trace << n << " ";
                    trace << "\n";
                }
            }
            info.selected = output.size();
            info.planning = micros(start);
            start = Clock::now();
            // Only aggregate and window expressions are retained from the binder.
            for (auto *node : tree.nodes) {
                if (node->type != Op::LOGICAL_AGGREGATE_AND_GROUP_BY && node->type != Op::LOGICAL_WINDOW)
                    continue;
                auto &child = *node->children.at(0);
                ColumnBindingResolver resolver(child.GetColumnBindings(), child.types);
                LogicalOperatorVisitor::EnumerateExpressions(*node,
                                                             [&](Expr *e) { resolver.VisitExpression(e); });
            }
            auto &data = *prepared;
            data.names = bound.names;
            data.types = bound.types;
            data.physical_plan = make_uniq<PhysicalPlan>(Allocator::Get(ctx));
            auto &arena = *data.physical_plan;
            auto &root = Lower{ctx, arena, info, tree, vector<bool>(tree.nodes.size(), false)}.build(output);
            arena.SetRoot(restoreTypes(ctx, arena, root, data.types));
            if (info.executed != info.selected || !info.selected) throw Unsupported{"incomplete lowering"};
            info.lowering = micros(start);
            if (!info.path.empty()) {
                std::ofstream(info.path + ".physical") << arena.Root().ToString();
                std::ofstream tree_out(info.path + ".tree");
                dumpPlanTree(tree_out, arena.Root());
            }

        } catch (const Unsupported &e) {
            throw std::runtime_error(e.reason);
        }
    });
    auto result = execute(con, prepared, info.execution);
    if (!result || result->HasError()) throw std::runtime_error(result ? result->GetError() : "empty result");
    txn.finish();
    return result;
}

} // namespace summon_duckdb
