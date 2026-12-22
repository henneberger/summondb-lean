#pragma once

#include "duckdb/common/types/data_chunk.hpp"
#include "duckdb/common/vector/constant_vector.hpp"
#include "duckdb/common/vector_operations/ternary_executor.hpp"
#include "duckdb/common/vector_operations/unary_executor.hpp"
#include "duckdb/execution/expression_executor_state.hpp"
#include <cstring>
#include <string_view>
#ifdef __aarch64__
#include <arm_neon.h>
#endif

namespace summon_duckdb::ordered {
using namespace duckdb;

// Binary ordered containment of two literal strings. No LIKE metacharacters or
// collation inference here. SQL arguments carry the decoded literals.
inline size_t literal(std::string_view v, std::string_view word) {
    auto length = word.size();
    if (!length) return 0;
    if (length > v.size()) return v.npos;
    size_t i = 0;
#ifdef __aarch64__
    auto bytes = reinterpret_cast<const uint8_t *>(v.data());
    for (; i + 15 <= v.size() - length; i += 16) {
        auto first = vceqq_u8(vld1q_u8(bytes + i), vdupq_n_u8(word.front()));
        auto last = vceqq_u8(vld1q_u8(bytes + i + length - 1), vdupq_n_u8(word.back()));
        if (vmaxvq_u8(vandq_u8(first, last))) {
            for (size_t j = i; j < i + 16; ++j)
                if (!std::memcmp(bytes + j, word.data(), length)) return j;
        }
    }
#endif
    return v.find(word, i);
}

inline std::string_view view(const string_t &s) {
    return {s.GetData(), s.GetSize()};
}

inline bool matches(const string_t &s, std::string_view a, std::string_view b) {
    auto v = view(s);
    auto pos = literal(v, a);
    return pos != v.npos && literal(v.substr(pos + a.size()), b) != v.npos;
}

// Each invocation borrows the literals from its own input vectors. Nothing
// survives the call or is shared with another worker.
inline void fastMatch(DataChunk &args, ExpressionState &, Vector &out) {
    const auto &first = args.data[1];
    const auto &second = args.data[2];
    if (first.GetVectorType() == VectorType::CONSTANT_VECTOR &&
        second.GetVectorType() == VectorType::CONSTANT_VECTOR &&
        !ConstantVector::IsNull(first) && !ConstantVector::IsNull(second)) {
        auto a = view(*ConstantVector::GetData<string_t>(first));
        auto b = view(*ConstantVector::GetData<string_t>(second));
        UnaryExecutor::Execute<string_t, bool>(args.data[0], out, args.size(),
            [a, b](string_t s) { return matches(s, a, b); }, FunctionErrors::CANNOT_ERROR);
        return;
    }
    TernaryExecutor::Execute<string_t, string_t, string_t, bool>(
        args.data[0], args.data[1], args.data[2], out,
        [](string_t s, string_t a, string_t b) { return matches(s, view(a), view(b)); });
}

} // namespace summon_duckdb::ordered
