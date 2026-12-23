// Isolated SF2 execution experiments. All fixture choices are explicit.
#include "duckdb.hpp"
#include "duckdb/common/sql_identifier.hpp"
#include "duckdb/storage/buffer_manager.hpp"
#include "../ordered_match.hpp"
#include "duckdb/execution/executor.hpp"
#include "duckdb/execution/operator/helper/physical_result_sink.hpp"
#include "duckdb/main/buffered_data/simple_buffered_data.hpp"
#include "duckdb/parser/parsed_data/create_scalar_function_info.hpp"
#include "duckdb/common/vector/flat_vector.hpp"
#include "duckdb/common/vector/unified_vector_format.hpp"
#include <iostream>
#include <chrono>
#include <string_view>
#ifdef __aarch64__
#include <arm_neon.h>
#endif
#include "duckdb/main/client_context.hpp"
#include "duckdb/main/client_data.hpp"
#include "duckdb/main/prepared_statement_data.hpp"
#include "duckdb/planner/planner.hpp"
#include "duckdb/optimizer/optimizer.hpp"
#include "duckdb/execution/physical_plan_generator.hpp"
using namespace duckdb;
namespace {
unique_ptr<QueryResult> execute(ClientContext &ctx, PreparedStatementData &data) {
    PhysicalResultSink sink(*data.physical_plan, data, ResultOrdering::SOURCE_ORDERED);
    ResultFormatContext fc{data.types, data.names, ctx.GetClientProperties(), sink.ordering};
    auto buffer =
        make_shared_ptr<SimpleBufferedData>(ctx, ResultLifetime::RETAINED, fc, ChunkFormat::InMemory());
    sink.SetResultBuffer(buffer);
    Executor executor(ctx);
    executor.SetResultBuffer(buffer);
    executor.Initialize(sink);
    for (;;) {
        auto state = executor.ExecuteTask();
        if (state == QueryResultState::EXECUTION_ERROR) executor.ThrowException();
        if (IsObservable(state)) break;
        if (state == QueryResultState::BLOCKED) executor.WaitForTask();
    }
    auto result = executor.GetResult();
    // A retained result can be observable while worker tasks still hold
    // references to this stack-owned executor. Drain them before teardown.
    executor.CancelTasks();
    return result;
}

using I = int64_t;
using Row = std::array<I, 3>;
using Rows = std::vector<Row>;
enum class Mode { SQL, Bitmap, SmallBuild, Revenue, Promo, Maximum, Threshold, Dense, Runs, Existence };

template<class T> struct Column {
    UnifiedVectorFormat f;
    const T *values;
    explicit Column(Vector &v) {
        v.ToUnifiedFormat(f);
        values = f.GetData<T>();
    }
    bool valid(idx_t i) const { return f.validity.RowIsValid(f.sel->get_index(i)); }
    T operator[](idx_t i) const {
        auto j = f.sel->get_index(i);
        if (!f.validity.RowIsValid(j)) throw InvalidInputException("SF2 fixture requires non-null inputs");
        return values[j];
    }
};

void orderedMatch(DataChunk &args, ExpressionState &, Vector &out) {
    Column<string_t> text(args.data[0]);
    auto dst = FlatVector::GetDataMutable<bool>(out);
    for (idx_t i = 0; i < args.size(); ++i) {
        auto s = text[i];
        std::string_view v(s.GetData(), s.GetSize());
        auto pos = v.find("special");
        dst[i] = pos != v.npos && v.find("requests", pos + 7) != v.npos;
    }
}

#include "kernels.hpp"

// DECIMAL(15,2) inputs, TPC-H price and discount ranges. Output in ten-thousandths.
void product(DataChunk &args, ExpressionState &, Vector &out) {
    Column<I> price(args.data[0]), discount(args.data[1]);
    auto dst = FlatVector::GetDataMutable<I>(out);
    for (idx_t i = 0; i < args.size(); ++i) {
        if (__builtin_mul_overflow(price[i], discount[i], &dst[i]))
            throw OutOfRangeException("scaled product");
    }
}

constexpr size_t orders = 12000001, parts = 400001, suppliers = 20001;
size_t key(I k, size_t upper) {
    if (k <= 0 || size_t(k) >= upper) throw InvalidInputException("expected SF2 key domain");
    return size_t(k);
}

struct Late {
    int32_t first = 0, delayed = 0, count = 0;
    // -1 denotes at least two different suppliers.
    static void observe(int32_t &value, int32_t id) {
        if (!value) value = id;
        else if (value != id) value = -1;
    }
};
struct State : GlobalSinkState {
    std::vector<I> sums, counts;
    std::vector<uint64_t> bits;
    std::vector<uint8_t> flags;
    std::vector<Late> late;
    Rows details;
    I revenue = 0, total = 0, last = 0, pending = 0;
    size_t cursor = 0;
    bool probing = false;
    unique_ptr<DenseSums> dense;
    State(ClientContext &ctx, Mode mode, Domain domain) {
        switch (mode) {
        case Mode::SmallBuild: flags.resize(orders); counts.resize(6); break;
        case Mode::Bitmap: bits.resize((orders + 63) / 64); counts.resize(6); break;
        case Mode::Promo: flags.resize(parts); break;
        case Mode::Maximum:
        case Mode::Dense: dense = make_uniq<DenseSums>(ctx, domain); break;
        case Mode::Threshold: sums.resize(parts); counts.resize(parts); break;
        case Mode::Runs: sums.resize(orders); break;
        case Mode::Existence: late.resize(orders); break;
        default: break;
        }
    }
    void phase(bool probe) {
        if (probing && !probe) throw InvalidInputException("UNION ALL build arrived after probe");
        probing = probe;
    }
};

struct Trial : PhysicalOperator {
    Mode mode;
    Domain domain;
    Trial(PhysicalPlan &plan, Mode m, idx_t width, Domain spec)
        : PhysicalOperator(plan, PhysicalOperatorType::EXTENSION,
                           vector<LogicalType>(width, LogicalType::BIGINT), 1), mode(m), domain(spec) {}
    string GetName() const override { return "SF2_TRIAL"; }
    bool IsSource() const override { return true; }
    bool IsSink() const override { return true; }
    unique_ptr<GlobalSinkState> GetGlobalSinkState(ClientContext &ctx) const override {
        return make_uniq<State>(ctx, mode, domain);
    }
    SinkResultType Sink(ExecutionContext &, DataChunk &in, OperatorSinkInput &input) const override {
        auto &s = input.global_state.Cast<State>();
        Column<I> a(in.data[0]), b(in.data[1]);
        auto n = in.size();
        switch (mode) {
        case Mode::SmallBuild:
            for (idx_t i = 0; i < n; ++i) {
                auto &priority = s.flags[key(a[i], orders)];
                s.phase(!b[i]);
                if (b[i]) {
                    if (priority) throw InvalidInputException("duplicate order");
                    priority = key(b[i], 6);
                } else if (priority) {
                    ++s.counts[priority];
                    priority = 0;
                }
            }
            break;
        case Mode::Bitmap:
            for (idx_t i = 0; i < n; ++i) {
                auto k = key(a[i], orders);
                auto p = b[i];
                s.phase(p != 0);
                auto mask = uint64_t(1) << (k % 64);
                if (!p) s.bits[k/64] |= mask;
                else if (s.bits[k/64] & mask) ++s.counts[key(p, 6)];
            }
            break;
        case Mode::Revenue:
            for (idx_t i = 0; i < n; ++i) s.revenue += a[i] * b[i];
            break;
        case Mode::Promo: {
            Column<I> price(in.data[2]), discount(in.data[3]);
            for (idx_t i = 0; i < n; ++i) {
                auto &flag = s.flags[key(a[i], parts)];
                s.phase(!b[i]);
                if (b[i]) {
                    if (flag) throw InvalidInputException("duplicate part");
                    flag = b[i];
                } else if (flag) {
                    I amount = price[i] * (100 - discount[i]);
                    s.total += amount;
                    if (flag == 2) s.revenue += amount;
                }
            }
            break;
        }
        case Mode::Maximum: {
            Column<I> discount(in.data[2]);
            s.dense->consume(a, n, [&](idx_t i, I &amount) {
                if (!b.valid(i) || !discount.valid(i)) return false;
                I rate;
                if (__builtin_sub_overflow(I(100), discount[i], &rate) ||
                    __builtin_mul_overflow(b[i], rate, &amount))
                    throw OutOfRangeException("discounted price");
                return true;
            });
            break;
        }
        case Mode::Threshold: {
            Column<I> price(in.data[2]);
            for (idx_t i = 0; i < n; ++i) {
                auto k = key(a[i], parts);
                s.sums[k] += b[i];
                ++s.counts[k];
                s.details.push_back({a[i], b[i], price[i]});
            }
            break;
        }
        case Mode::Dense:
            s.dense->consume(a, n, [&](idx_t i, I &amount) {
                if (!b.valid(i)) return false;
                amount = b[i];
                return true;
            });
            break;
        case Mode::Runs:
            for (idx_t i = 0; i < n; ++i) {
                key(a[i], orders);
                if (a[i] != s.last) {
                    s.sums[s.last] += s.pending;
                    s.last = a[i];
                    s.pending = 0;
                }
                s.pending += b[i];
            }
            break;
        case Mode::Existence: {
            Column<bool> delayed(in.data[2]);
            for (idx_t i = 0; i < n; ++i) {
                auto &g = s.late[key(a[i], orders)];
                auto id = key(b[i], suppliers);
                Late::observe(g.first, id);
                if (delayed[i]) {
                    Late::observe(g.delayed, id);
                    ++g.count;
                }
            }
            break;
        }
        default: throw InternalException("unknown trial");
        }
        return SinkResultType::NEED_MORE_INPUT;
    }
    SinkCombineResultType Combine(ExecutionContext &, OperatorSinkCombineInput &) const override {
        return SinkCombineResultType::FINISHED;
    }
    SourceResultType GetDataInternal(ExecutionContext &, DataChunk &out, OperatorSourceInput &) const override {
        auto &s = sink_state->Cast<State>();
        idx_t n = 0;
        auto emit = [&](Row row) {
            for (idx_t j = 0; j < types.size(); ++j)
                FlatVector::GetDataMutable<I>(out.data[j])[n] = row[j];
            ++n;
        };
        if (!s.cursor) {
            s.cursor = 1;
            switch (mode) {
            case Mode::SmallBuild:
            case Mode::Bitmap:
                for (I p = 1; p <= 5; ++p) if (s.counts[p]) emit({p, s.counts[p]});
                break;
            case Mode::Revenue: emit({s.revenue}); break;
            case Mode::Promo: emit({s.revenue, s.total}); break;
            case Mode::Threshold:
                for (auto &r : s.details)
                    if (5 * r[1] * s.counts[r[0]] < s.sums[r[0]]) s.revenue += r[2];
                emit({s.revenue});
                break;
            case Mode::Runs: s.sums[s.last] += s.pending; break;
            default: break;
            }
        }
        if (s.dense) n = s.dense->emit(out, mode == Mode::Maximum);
        if (mode == Mode::Runs || mode == Mode::Existence) {
            while (s.cursor < orders && n < out.GetCapacity()) {
                I k = s.cursor++;
                if (mode == Mode::Existence) {
                    auto &g = s.late[k];
                    if (g.first == -1 && g.delayed > 0) emit({k, g.delayed, g.count});
                } else if (s.sums[k] > 30000) emit({k, s.sums[k]});
            }
        }
        out.SetChildCardinality(n);
        return n ? SourceResultType::HAVE_MORE_OUTPUT : SourceResultType::FINISHED;
    }
};

struct Fixture {
    string name, control, trial;
    Mode mode;
    idx_t width;
    Domain domain{};
};

unique_ptr<QueryResult> timedPlan(Connection &con, const string &sql, Mode mode, idx_t width, double &ms, Domain domain = {}) {
    auto stmts = con.ExtractStatements(sql);

    unique_ptr<QueryResult> result;
    auto &ctx = *con.context;
    ctx.RunFunctionInTransaction([&] {
        Planner planner(ctx);
        planner.CreatePlan(std::move(stmts[0]));
        Optimizer optimizer(*planner.binder, ctx);
        auto logical = optimizer.Optimize(std::move(planner.plan));
        PhysicalPlanGenerator phys(ctx);
        PreparedStatementData data(StatementType::SELECT_STATEMENT);
        data.names = planner.names;
        data.types = planner.types;
        data.physical_plan = phys.Plan(std::move(logical));
        if (mode != Mode::SQL) {
            auto &plan = *data.physical_plan;
            auto &op = plan.Make<Trial>(mode, width, domain);
            op.children.push_back(plan.Root());
            plan.SetRoot(op);
            data.types = op.types;
            data.names.resize(width);
        }
        auto start = std::chrono::steady_clock::now();
        result = execute(ctx, data);
        ms = std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - start).count();
    });
    if (result->HasError()) throw std::runtime_error(result->GetError());
    return result;
}

#include "layout.hpp"

double run(Connection &con, const string &sql, Mode mode, idx_t width, Rows &rows, Domain domain) {
    double ms;
    auto result = timedPlan(con, sql, mode, width, ms, domain);
    if (result->GetTypes() != vector<LogicalType>(width, LogicalType::BIGINT))
        throw InvalidInputException("unexpected result schema");
    for (auto &row : *result) {
        Row values{};
        for (idx_t j = 0; j < width; ++j) {
            if (row.IsNull(j)) throw InvalidInputException("unexpected null result");
            values[j] = row.GetValue<I>(j);
        }
        rows.push_back(values);
    }
    std::sort(rows.begin(), rows.end());
    return ms;
}

std::vector<Fixture> fixtures() {
    string q6 = " from lineitem where l_shipdate >= date '1994-01-01' and l_shipdate < date '1995-01-01' and l_discount between 0.05 and 0.07 and l_quantity < 24";
    string revenue = "select cast(sum(l_extendedprice*l_discount)*10000 as bigint)" + q6;
    string q14 = " where l_shipdate >= date '1995-09-01' and l_shipdate < date '1995-10-01'";
    string q15 = " from lineitem where l_shipdate >= date '1996-01-01' and l_shipdate < date '1996-04-01'";
    string q17 = " from lineitem join part on p_partkey=l_partkey where p_brand='Brand#23' and p_container='MED BOX'";
    string q18 = "select l_orderkey, cast(sum(l_quantity)*100 as bigint) from lineitem group by 1 having sum(l_quantity)>300";
    string quantities = "select l_orderkey,l_quantity from lineitem";
    string q4 = " from orders where o_orderdate >= date '1993-07-01' and o_orderdate < date '1993-10-01'";
    string q13 = "select count(*) from orders where o_comment not like '%special%requests%'";
    auto distribution = [](const string &predicate) {
        return "select c_count,count(*) from (select c_custkey,count(o_orderkey) c_count from customer left join orders on c_custkey=o_custkey and " +
               predicate + " group by 1) group by 1 order by 2 desc,1 desc";
    };
    string prefilter = "not case when not contains(o_comment,'requests') then false else o_comment like '%special%requests%' end";
    string priority = "select (ascii(o_orderpriority)-48)::bigint,count(*)" + q4 +
         " and exists(select 1 from lineitem where l_orderkey=o_orderkey and l_commitdate<l_receiptdate) group by 1";
    return {
        {"Q4-small",priority,
         "select o_orderkey,(ascii(o_orderpriority)-48)::bigint" + q4 +
         " union all select l_orderkey,0::bigint from lineitem where l_commitdate<l_receiptdate",
         Mode::SmallBuild,2},
        {"Q4-bitmap",priority,
         "select l_orderkey,0::bigint from lineitem where l_commitdate<l_receiptdate union all select o_orderkey,(ascii(o_orderpriority)-48)::bigint" + q4,
         Mode::Bitmap,2},
        {"Q6-product",revenue,"select sum(trial_product(l_extendedprice,l_discount))::bigint" + q6,Mode::SQL,1},
        {"Q6-fused",revenue,"select l_extendedprice,l_discount" + q6,Mode::Revenue,1},
        {"Q13-ordered",q13,"select count(*) from orders where not trial_match(o_comment)",Mode::SQL,1},
        {"Q13-prefilter",q13,"select count(*) from orders where not contains(o_comment,'special') or o_comment not like '%special%requests%'",Mode::SQL,1},
        {"Q13-full-like",distribution("o_comment not like '%special%requests%'"),distribution("not trial_fast(o_comment,'special','requests')"),Mode::SQL,2},
        {"Q13-full-case",distribution(prefilter),distribution("not trial_fast(o_comment,'special','requests')"),Mode::SQL,2},
        {"Q14-join",
         "select (sum(case when p_type like 'PROMO%' then l_extendedprice*(1-l_discount) else 0 end)*10000)::bigint, (sum(l_extendedprice*(1-l_discount))*10000)::bigint from lineitem join part on p_partkey=l_partkey" + q14,
         "select p_partkey, (1+(p_type like 'PROMO%')::int)::bigint,0::decimal(15,2),0::decimal(15,2) from part union all select l_partkey,0::bigint,l_extendedprice,l_discount from lineitem" + q14,
         Mode::Promo,2},
        {"Q15-ties",
         "with r as (select l_suppkey k,sum(l_extendedprice*(1-l_discount)) v" + q15 +
         " group by 1) select k,(v*10000)::bigint from r where v=(select max(v) from r)",
         "select l_suppkey,l_extendedprice,l_discount" + q15,Mode::Maximum,2,{1,20000,0,1024*1024}},
        {"Q17-threshold",
         "select (sum(l_extendedprice)*100)::bigint from (select l_quantity,l_extendedprice,avg(l_quantity) over(partition by l_partkey) av" + q17 + ") where l_quantity<0.2*av",
         "select l_partkey,l_quantity,l_extendedprice" + q17,Mode::Threshold,1},
        {"Q18-dense",q18,quantities,Mode::Dense,2,{1,12000000,30000,128*1024*1024}},
        {"Q18-runs",q18,quantities,Mode::Runs,2},
        {"Q21-existence",
         R"(select l_orderkey,min(l_suppkey) filter(l_receiptdate>l_commitdate),count(*) filter(l_receiptdate>l_commitdate)
            from lineitem group by 1 having min(l_suppkey)<>max(l_suppkey)
            and min(l_suppkey) filter(l_receiptdate>l_commitdate)=max(l_suppkey) filter(l_receiptdate>l_commitdate))",
         "select l_orderkey,l_suppkey,l_receiptdate>l_commitdate from lineitem",Mode::Existence,3}
    };
}

void benchmark(const string &root, bool iceberg) {
    DBConfig config;
    config.options.maximum_threads = 1;
    if (!iceberg) config.options.access_mode = AccessMode::READ_ONLY;
    DuckDB db(iceberg ? nullptr : (root+"/tpch-sf2.db").c_str(), &config);
    Connection con(db);
    auto query = [&](const string &sql) {
        auto result = con.Query(sql);
        if (result->HasError()) throw std::runtime_error(result->GetError());
    };
    if (iceberg) {
        query("load iceberg");
        for (string t : {"orders","lineitem","part","customer"})
            query("create view " + t + " as select * from iceberg_scan('" + root + "/iceberg/" + t + "')");
    }
    auto &ctx = *con.context;
    ctx.RunFunctionInTransaction([&] {
        auto decimal = LogicalType::DECIMAL(15,2);
        CreateScalarFunctionInfo match(ScalarFunction("trial_match",vector<LogicalType>{LogicalType::VARCHAR},LogicalType::BOOLEAN,orderedMatch));
        CreateScalarFunctionInfo multiply(ScalarFunction("trial_product",vector<LogicalType>{decimal,decimal},LogicalType::BIGINT,product));
        auto &catalog = Catalog::GetSystemCatalog(ctx);
        CreateScalarFunctionInfo fast(ScalarFunction("trial_fast",vector<LogicalType>(3, LogicalType::VARCHAR),LogicalType::BOOLEAN,summon_duckdb::ordered::fastMatch));
        catalog.CreateFunction(ctx,fast);
        catalog.CreateFunction(ctx,match);
        catalog.CreateFunction(ctx,multiply);
    });
    for (auto &f : fixtures()) {
        std::cerr << f.name << std::endl;
        double times[3][2];
        size_t count = 0;
        for (int rep = 0; rep < 3; ++rep) {
            Rows rows[2];
            for (int step = 0; step < 2; ++step) {
                int i = step ^ (rep == 2);
                times[rep][i] = run(con,i ? f.trial : f.control,i ? f.mode : Mode::SQL,f.width,rows[i],f.domain);
            }
            if (rows[0] != rows[1]) throw std::runtime_error("result mismatch " + f.name);
            count = rows[0].size();
        }
        std::cout << (iceberg ? "iceberg" : "native") << "," << f.name << "," << count;
        for (int rep : {1,2}) for (int i : {0,1}) std::cout << "," << times[rep][i];
        std::cout << std::endl;
    }
}
}

int main(int argc,char **argv) try {
    if (argc == 3) { layouts(argv[1], argv[2]); return 0; }
    if (argc != 2) throw std::runtime_error("pass SF2 fixture directory");
    std::cout << "storage,fragment,rows,control1_ms,trial1_ms,control2_ms,trial2_ms" << std::endl;
    benchmark(argv[1],false);
    benchmark(argv[1],true);
} catch (const std::exception &e) {
    std::cerr << e.what() << std::endl;
    return 1;
}
