#include "duckdb.hpp"
#include "duckdb/optimizer/optimizer_extension.hpp"
#include "duckdb/planner/expression/bound_columnref_expression.hpp"
#include "duckdb/planner/operator/logical_extension_operator.hpp"
#include "duckdb/planner/expression/bound_reference_expression.hpp"
#include "duckdb/execution/operator/filter/physical_filter.hpp"
#include "duckdb/execution/operator/projection/physical_projection.hpp"
#include "duckdb/execution/physical_plan_generator.hpp"
#include "duckdb/planner/operator/logical_limit.hpp"
#include "duckdb/execution/operator/helper/physical_streaming_limit.hpp"
#include <lean/lean.h>
#include <iostream>
#include <algorithm>

namespace {
using namespace duckdb;

struct TestInfo : OptimizerExtensionInfo {
    lean_object *rewrite;
    lean_object *elide;
    bool physical = false;
    unsigned fused = 0, projections = 0, skipped = 0, filters = 0, limits = 0;
};

lean_object *positions(const vector<idx_t> &indices) {
    auto list = lean_box(0);
    for (auto i = indices.rbegin(); i != indices.rend(); ++i) {
        auto cell = lean_alloc_ctor(1, 2, 0);
        lean_ctor_set(cell, 0, lean_usize_to_nat(*i));
        lean_ctor_set(cell, 1, list);
        list = cell;
    }
    return list;
}

// Binding IDs need not be dense or match their positions in a chunk.
bool read_projection(LogicalOperator &op, vector<idx_t> &indices) {
    if (op.type != LogicalOperatorType::LOGICAL_PROJECTION || op.children.size() != 1) {
        return false;
    }
    auto bindings = op.children[0]->GetColumnBindings();
    for (auto &expr : op.expressions) {
        if (expr->GetExpressionClass() != ExpressionClass::BOUND_COLUMN_REF) return false;
        auto &ref = expr->Cast<BoundColumnRefExpression>();
        auto it = std::find(bindings.begin(), bindings.end(), ref.Binding());
        if (ref.Depth() || it == bindings.end()) return false;
        indices.push_back(it - bindings.begin());
    }
    return true;
}

bool constant_limit(LogicalOperator &op) {
    if (op.type != LogicalOperatorType::LOGICAL_LIMIT) return false;
    auto &limit = op.Cast<LogicalLimit>();
    return limit.limit_val.Type() == LimitNodeType::CONSTANT_VALUE &&
           (limit.offset_val.Type() == LimitNodeType::UNSET ||
            limit.offset_val.Type() == LimitNodeType::CONSTANT_VALUE);
}

void optimize(OptimizerExtensionInput &input, unique_ptr<LogicalOperator> &plan) {
    auto &info = static_cast<TestInfo &>(*input.info);
    if (constant_limit(*plan)) {
        optimize(input, plan->children[0]);
        return;
    }
    vector<vector<idx_t>> layers;
    auto source = &plan;
    while ((*source)->type == LogicalOperatorType::LOGICAL_PROJECTION) {
        layers.emplace_back();
        if (!read_projection(**source, layers.back())) return;
        source = &(*source)->children[0];
    }
    if (layers.size() < 2) return;
    auto &input_op = **source;
    input_op.ResolveOperatorTypes();
    auto bindings = input_op.GetColumnBindings();
    if (bindings.size() != input_op.types.size()) return;
    vector<idx_t> types;
    for (auto &type : input_op.types) {
        switch (type.id()) {
        case LogicalTypeId::INTEGER:
        case LogicalTypeId::BIGINT:
        case LogicalTypeId::HUGEINT:
            types.push_back(0);
            break;
        case LogicalTypeId::VARCHAR:
            types.push_back(1);
            break;
        default:
            return;
        }
    }
    auto stack = lean_box(0);
    for (auto it = layers.rbegin(); it != layers.rend(); ++it) {
        auto cell = lean_alloc_ctor(1, 2, 0);
        lean_ctor_set(cell, 0, positions(*it));
        lean_ctor_set(cell, 1, stack);
        stack = cell;
    }
    lean_inc(info.rewrite);
    auto result = lean_apply_2(info.rewrite, positions(types), stack);
    if (lean_is_scalar(result)) return;
    auto list = lean_ctor_get(result, 0);
    vector<idx_t> replacement;
    while (!lean_is_scalar(list)) {
        replacement.push_back(lean_unbox(lean_ctor_get(list, 0)));
        list = lean_ctor_get(list, 1);
    }
    lean_dec(result);
    if (replacement.size() != plan->expressions.size()) throw std::runtime_error("invalid output arity");
    // The Lean schema abstracts integer widths. Check exact DuckDB types before mutation.
    for (idx_t i = 0; i < replacement.size(); ++i) {
        if (!plan->expressions[i]->GetReturnType().EqualsIncludingCollation(input_op.types.at(replacement[i]))) {
            throw std::runtime_error("exported column type mismatch");
        }
    }
    for (idx_t i = 0; i < replacement.size(); ++i) {
        plan->expressions[i]->Cast<BoundColumnRefExpression>().BindingMutable() = bindings[replacement[i]];
    }
    auto base = std::move(*source);
    plan->children[0] = std::move(base);
    ++info.fused;
}

// Planning hook only. Every executable node belongs to DuckDB.
struct NativePlan final : LogicalExtensionOperator {
    TestInfo &info;
    LogicalOperatorType kind;
    BoundLimitNode limit, offset;
    vector<ColumnBinding> bindings;

    NativePlan(LogicalOperator &op, TestInfo &info)
        : info(info), kind(op.type),
          bindings(op.GetColumnBindings()) {
        if (constant_limit(op)) {
            auto &slice = op.Cast<LogicalLimit>();
            limit = std::move(slice.limit_val);
            offset = std::move(slice.offset_val);
        }
        expressions = std::move(op.expressions);
        children = std::move(op.children);
        estimated_cardinality = op.estimated_cardinality;
        has_estimated_cardinality = op.has_estimated_cardinality;
    }

    vector<ColumnBinding> GetColumnBindings() override { return bindings; }
    string GetExtensionName() const override { return "projection_test"; }

    void ResolveTypes() override {
        if (kind != LogicalOperatorType::LOGICAL_PROJECTION) {
            types = children[0]->types;
            return;
        }
        types.clear();
        for (auto &expr : expressions) types.push_back(expr->GetReturnType());
    }

    PhysicalOperator &CreatePlan(ClientContext &, PhysicalPlanGenerator &planner) override {
        auto &source = planner.CreatePlan(*children[0]);
        if (kind == LogicalOperatorType::LOGICAL_LIMIT) {
            auto &op = planner.Make<PhysicalStreamingLimit>(source.GetTypes(), std::move(limit),
                                                           std::move(offset), estimated_cardinality, false);
            op.children.push_back(source);
            ++info.limits;
            return op;
        }
        if (kind == LogicalOperatorType::LOGICAL_FILTER) {
            auto &op = planner.Make<PhysicalFilter>(source.GetTypes(), std::move(expressions), estimated_cardinality);
            op.children.push_back(source);
            ++info.filters;
            return op;
        }

        vector<idx_t> refs;
        for (auto &expr : expressions) {
            auto idx = expr->Cast<BoundReferenceExpression>().Index();
            if (!expr->GetReturnType().EqualsIncludingCollation(source.GetTypes().at(idx))) {
                throw std::runtime_error("reference type mismatch");
            }
            refs.push_back(idx);
        }
        lean_inc(info.elide);
        if (lean_unbox(lean_apply_2(info.elide, lean_usize_to_nat(source.GetTypes().size()), positions(refs)))) {
            ++info.skipped;
            return source;
        }
        auto &op = planner.Make<PhysicalProjection>(types, std::move(expressions), estimated_cardinality);
        op.children.push_back(source);
        ++info.projections;
        return op;
    }
};

void lower(OptimizerExtensionInput &input, unique_ptr<LogicalOperator> &plan) {
    auto &info = static_cast<TestInfo &>(*input.info);
    if (!info.physical || !info.fused) return;
    if (constant_limit(*plan)) {
        lower(input, plan->children[0]);
        plan = make_uniq<NativePlan>(*plan, info);
        return;
    }
    vector<idx_t> refs;
    if (!read_projection(*plan, refs)) return;
    auto &child = plan->children[0];
    if (constant_limit(*child) || (child->type == LogicalOperatorType::LOGICAL_FILTER && !child->HasProjectionMap()
        && !child->expressions.empty())) {
        child = make_uniq<NativePlan>(*child, info);
    }
    plan = make_uniq<NativePlan>(*plan, info);
}

auto query(Connection &con, const string &sql) {
    auto result = con.Query(sql);
    if (result->HasError()) throw std::runtime_error(sql + ": " + result->GetError());
    return result;
}

void populate(Connection &con) {
    query(con, "SET threads=1");
    query(con, "CREATE TABLE t(a INTEGER, b VARCHAR)");
    query(con, "INSERT INTO t VALUES (1,'x'),(NULL,'y'),(1,'x'),(3,NULL)");
}

void test(lean_object *rewrite, lean_object *elide) {
    if (string(DuckDB::LibraryVersion()) != "v2.0.1") throw std::runtime_error("expected DuckDB v2.0.1");
    DuckDB db(nullptr), baseline(nullptr);
    Connection con(db), reference(baseline);
    populate(con);
    populate(reference);
    struct Case {
        string sql;
        unsigned fused, projections, skipped, filters, limits;
    };
    const Case cases[] = {
        {"SELECT y AS label,x,y AS again FROM (SELECT a AS x,b AS y FROM t)", 1,1,0,0,0},
        {"SELECT x,y,x FROM (SELECT y,x FROM (SELECT a AS x,b AS y FROM t))", 1,1,0,0,0},
        {"SELECT x,y FROM (SELECT a AS x,b AS y FROM t)", 1,0,1,0,0},
        {"SELECT y,x,y FROM (SELECT a AS x,b AS y FROM t WHERE a = length(b))", 1,1,0,1,0},
        {"SELECT y,x,y FROM (SELECT a AS x,b AS y FROM t WHERE a = length(b) OR a IS NULL)"
         " LIMIT 2 OFFSET 1", 1,1,0,0,1},
        {"SELECT y,x,y FROM (SELECT a AS x,b AS y FROM t WHERE false)", 1,0,0,0,0},
        {"SELECT y,x,y FROM (SELECT l.a AS x,r.b AS y FROM t l JOIN t r ON l.a=r.a)", 1,1,0,0,0},
        {"SELECT y,x,y FROM (SELECT i AS x, -i AS y FROM range(8193) r(i))", 0,0,0,0,0},
        {"SELECT y,x,y FROM (SELECT i AS x,i AS y FROM range(8193) r(i))", 1,1,0,0,0},
        {"SELECT y,x,y FROM (SELECT sum(a) AS x,count(*) AS y FROM t)", 1,1,0,0,0},
        {"SELECT x FROM (SELECT a+1 AS x FROM t)", 0,0,0,0,0},
        {"SELECT x+1 FROM (SELECT a AS x FROM t)", 0,0,0,0,0},
    };

    auto info = make_shared_ptr<TestInfo>();
    info->rewrite = rewrite;
    info->elide = elide;
    OptimizerExtension ext;
    ext.optimizer_info = info;
    ext.pre_optimize_function = optimize;
    ext.optimize_function = lower;
    OptimizerExtension::Register(db.instance->config, ext);
    for (bool physical : {false, true}) {
        info->physical = physical;
        for (auto &c : cases) {
            info->fused = info->projections = info->skipped = info->filters = info->limits = 0;
            auto expected = query(reference, c.sql);
            auto actual = query(con, c.sql);
            if (info->fused != c.fused || info->projections != physical * c.projections ||
                info->skipped != physical * c.skipped || info->filters != physical * c.filters ||
                info->limits != physical * c.limits) {
                throw std::runtime_error("unexpected planning path for " + c.sql);
            }
            if (actual->GetNames() != expected->GetNames() || actual->GetTypes() != expected->GetTypes() ||
                !actual->Equals(*expected)) {
                throw std::runtime_error("result mismatch for " + c.sql);
            }
        }
        std::cout << DuckDB::LibraryVersion() << (physical ? " native physical" : " logical")
                  << ": " << std::size(cases) << " cases passed" << std::endl;
    }
}
} // namespace

extern "C" lean_obj_res l_runDuckDB(lean_obj_arg rewrite, lean_obj_arg elide, lean_obj_arg) {
    try {
        test(rewrite, elide);
        lean_dec(rewrite);
        lean_dec(elide);
        return lean_io_result_mk_ok(lean_box(0));
    } catch (const std::exception &e) {
        lean_dec(rewrite);
        lean_dec(elide);
        return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string(e.what())));
    }
}
