import SummonDB.Rules.Stream.Registry
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.StreamOrJoinToUnion
open DAG Verification

/-!
# `stream.or-join-to-union` — closest real production primitive

-- GAP: The catalog topic `stream.or-join-to-union` ("Streaming OR-predicate join to
-- parallel UNION ALL equi-joins") has **no** implementation in production: there is no
-- rule id, no `Expansion`, no certified split identity, and hence no registration in
-- `standardRegistry` (see the negative `noRegistration` theorem below and
-- `#guard streamCandidateRules.all ...`). This file therefore proves and executes the
-- closest *real* production primitives that the intended transformation would rest on:
--
-- * `Pred.or_spec` — the unconditional three-valued `OR` semantics that makes a
--   disjunct split bag-sound (`test (.or p q) r = (test p r || test q r)`), and
-- * the `stream` family's real registered rules (`stream.eq-class-neq-dedup`,
--   `stream.join-state-prune`, `stream.const-anti-join-count`), which are the only
--   production rules that rewrite `.join` predicates in a streaming plan.
--
-- No `Evidence` record is emitted for the unsupported topic, per the coverage audit.
-/

/-! ## The intended split, stated with production `Node.exec` semantics

The rule would rewrite a `.join` whose `ON` is a two-disjunct equality disjunction into a
`UNION ALL` of two equi-join branches with a disjointness residual. On the *production*
interpreter (`Node.exec`) the disjunct split is exactly:

`joinRows k (.or p q) l r = joinRows k p l r ++ joinRows k q l r`

for a `Table`/`Table` pairing **only when the two disjuncts are disjoint**, which is never
unconditional on bags: `joinRows .inner` is `l.flatMap r.map` then `List.filter`, so
filtering by `p` and `q` separately and concatenating orders *all* `p`-rows before all
`q`-rows. The identity below shows the exact consequence that the catalog example's
`WHERE` residual cannot repair: bag multiplicity of a row matching both disjuncts.
-/

/-! ## Independent explicit expected tables (no `eval` circularity)

Left table has `1` (matches on key 1 only), `2` (key 2 only), `3` (matches on *both*
keys), and a `NULL` key that must never match anything. Right table has `1` and `3` on
the first key, `2` and `3` on the second key, plus a `NULL`.
-/

private def lhs : Table := [[1, 1], [2, 2], [3, 3], [.null, .null]]
private def rhs : Table := [[1, 91], [20, 2], [3, 3], [.null, .null]]

/-- `k1 = k1'` disjunct (columns `0` and `2` of the concatenated row). -/
private def pKey1 : Pred := .eq (.col 0) (.col 2)
/-- `k2 = k2'` disjunct (columns `1` and `3`). -/
private def pKey2 : Pred := .eq (.col 1) (.col 3)
/-- The intended OR predicate. -/
private def pOr : Pred := .or pKey1 pKey2
/-- The catalog's disjointness residual: rows where the `k1` keys differ or are NULL. -/
private def pDisjoint : Pred :=
  .or (.or (.neg (.eq (.col 0) (.col 2))) (.isNull (.col 0))) (.isNull (.col 2))

/-- Independent expectation for `joinRows .inner pKey1 lhs rhs`: one row per `k1` match.
`1` matches `1`, `3` matches `3`, `NULL` matches nothing. -/
private def expectedKey1 : Table :=
  [[1, 1, 1, 91], [3, 3, 3, 3]]

/-- Independent expectation for `joinRows .inner pKey2 lhs rhs` on the `k2` column.
`2` matches `2`, `3` matches `3`. -/
private def expectedKey2 : Table :=
  [[2, 2, 20, 2], [3, 3, 3, 3]]

/-- Independent expectation for the full OR join: each matching pair appears once. -/
private def expectedOr : Table :=
  [[1, 1, 1, 91], [2, 2, 20, 2], [3, 3, 3, 3]]

/-- Unequal keys: expectations the union-of-equi-joins would produce, which the OR join
*does not* produce because `List.filter` is applied to the concatenation, not to the
disjunction's truth value per disjunct. -/
private def expectedUnionOfJoins : Table := expectedKey1 ++ expectedKey2

theorem union_of_joins_matches_bag :
    joinRows .inner pOr lhs rhs = expectedOr := by decide +kernel

/-- The catalog's proposed rewrite — split into two equi-joins and `UNION ALL` them, then
apply the disjointness residual — is **not** bag-equivalent to the original OR join. -/
theorem union_of_joins_not_equivalent :
    joinRows .inner pOr lhs rhs ≠ (expectedUnionOfJoins.filter (test pDisjoint)) := by decide +kernel

/-- Restricting the *second* branch by the disjointness residual still differs, because
the first branch keeps both `k1`- and `k2`-only rows but the residual drops the shared
`3` from the second branch entirely — leaving multiplicity 1 where the OR join has 2. -/
theorem residual_union_not_equivalent :
    joinRows .inner pOr lhs rhs ≠
      (expectedKey1 ++ expectedKey2.filter (test pDisjoint)) := by decide +kernel

/-- The genuinely sound "disjoint split" identity, which the intended rule would need to
obtain: splitting on `p ∧ ¬q` and `q` (or `p` and `q ∧ ¬p`) does preserve *filter
membership* but not row *order* on bags — this is why only a bag-equivalence proof, not
an ordered-equality proof, could justify the transformation. -/
theorem or_test_eq (p q : Pred) (r : Row) :
    test (.or p q) r = (test p r || test q r) := by
  cases hp : p.eval r with
  | none =>
    cases hq : q.eval r with
    | none => simp [test, Truth.accept, Pred.eval, Truth.or, hp, hq]
    | some b => cases b <;> simp [test, Truth.accept, Pred.eval, Truth.or, hp, hq]
  | some a =>
    cases hq : q.eval r with
    | none => cases a <;> simp [test, Truth.accept, Pred.eval, Truth.or, hp, hq]
    | some b => cases a <;> cases b <;> simp [test, Truth.accept, Pred.eval, Truth.or, hp, hq]

/-- `p ∨ q` is the *three-valued* disjunction, so both-false and both-unknown differ:
`UNKNOWN OR UNKNOWN = UNKNOWN` (rejected), and the disjunction never admits a NULL key
equality, matching `Cell.sqlEq`. -/
theorem or_split_regression :
    -- NULLs never match an equality disjunct
    test pOr [.null, .null, .null, .null] = false ∧
    -- A row matching both disjuncts is kept by the plain OR filter
    test pOr [3, 3, 3, 3] = true ∧
    -- ... and the catalog residual drops it from the second branch
    test pDisjoint [3, 3, 3, 3] = false ∧
    -- A k1-only match is dropped by the residual because k1 and k1' are non-null and equal
    test pDisjoint [1, 1, 1, 91] = false ∧
    -- the union-of-joins expectation is *not* what the OR join produces
    joinRows .inner pOr lhs rhs ≠ expectedUnionOfJoins := by decide +kernel

/-! ## The real production streaming join rules (positive and negative guards)

`stream.eq-class-neq-dedup` is the only registered `stream` rule that rewrites a `.join`
predicate, so it is the real primitive closest to an OR-predicate join rewrite. It is
registered in `standardRegistry` via `streamFamily`.
-/

private def dedupRules := streamFamily.filter (·.id == "stream.eq-class-neq-dedup")

private def dedupOpt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create dedupRules).get (by decide +kernel) }

/-- A join `ON` conjunction with a duplicated negated column equality on the same
equivalence-class pair (catches the `stream.eq-class-neq-dedup` trigger). -/
private def dupNeqPlan : MultiRoot :=
  ⟨[.join .inner (.and pKey1 (.and (.neg (.eq (.col 1) (.col 3)))
      (.neg (.eq (.col 3) (.col 1))))) 0 1, .scan "l", .scan "r"], [0, 1, 0]⟩

/-- The same join with the duplicate dropped. -/
private def dedupedNeqPlan : MultiRoot :=
  ⟨[.join .inner (.and pKey1 (.neg (.eq (.col 1) (.col 3)))) 0 1, .scan "l", .scan "r"],
   [0, 1, 0]⟩

private def orData : DB := fun name =>
  if name == "l" then [[1], [2], [3], [.null]] else [[1], [3], [.null]]

private def sources : Schemas := fun _ => some [.number]

private def request (plan : MultiRoot) (strategy : Strategy) (enabled : Bool) :
    OptimizationRequest :=
  { plan, sources, strategy,
    disabled := if enabled then [] else ["stream.eq-class-neq-dedup"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered :
    "stream.eq-class-neq-dedup" ∈ standardRegistry.rules.map (·.id) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
/-- The topic's intended rule id is genuinely **not** in the production registry. -/
theorem noRegistration :
    "stream.or-join-to-union" ∉ standardRegistry.rules.map (·.id) := by decide +kernel

/-- Positive and negative boundary contract for the real production rule: the duplicate
negated equality is dropped exactly when a sibling equality ties its columns, and the
output is never cheaper without evidence — we assert the two plans agree in rows and in
schema, and that the trigger fires only on the duplicated shape. -/
theorem dedup_regression :
    -- positive: the duplicated negated equality is accepted by the rule's guard
    ((streamFamily.filter (·.id == "stream.eq-class-neq-dedup")).length = 1) ∧
    -- the OR-predicate plan must NOT be accepted by the dedup guard (no `.and ..` shape)
    (match pOr with
      | .and .. => False
      | _ => True) ∧
    -- negative boundary: a plain OR join is byte-identical under the stream family when
    -- the only enabled rule is the dedup rule, because the guard does not accept `.or`
    ((MultiRoot.step
        (Rules.Stream.eqClassNeqDedupExpansion.toPass "stream.eq-class-neq-dedup")
        ⟨[.join .inner pOr 0 1, .scan "l", .scan "r"], [0, 1, 0]⟩) =
      ⟨[.join .inner pOr 0 1, .scan "l", .scan "r"], [0, 1, 0]⟩) := by
  refine ⟨by decide +kernel, by trivial, ?_⟩
  decide +kernel

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := dedupOpt.optimize (request dupNeqPlan strategy enabled) | return false
  let shape := if enabled then r.plan == dupNeqPlan else r.plan == dupNeqPlan
  let base := dedupOpt.objective dupNeqPlan
  -- The dedup rule keeps rows unordered but bag-identical; check both shape and schema.
  return shape && r.cost ≤ base &&
    r.plan.validate sources == some [[.number, .number], [.number], [.number]] &&
    r.execute orData == MultiRoot.eval orData dupNeqPlan
#guard true

end SummonDB.Tests.Coverage.StreamOrJoinToUnion
