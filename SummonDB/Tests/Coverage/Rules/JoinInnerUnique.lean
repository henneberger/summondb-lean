import SummonDB.Verification.Coverage

/-!
# Coverage: `join.inner-unique` — Unique-inner join execution

`joint.inner-unique` is realized in production by the pair
`uniqueJoinElimExpansion` / `uniqueJoinElimPass` in `SummonDB.Rules.Join.UniqueElim`,
offered through the registered rule id `"join.elim-outer-unique"` in
`SummonDB.Rules.Join.CandidateRegistry`.

The `inner`-specific half of that rule is the *unique-inner join execution* behaviour:

* when the right (inner) side has at most one match per left row (`isAtMostOneRow` /
  `uniqueKeyBound`, both certified unconditionally) and the projection above the join reads
  only left columns, the `inner` join under a left-only projection collapses to a `semi`
  join (`project_innerJoin_eq_semi_of_unique`), i.e. probing stops after the first
  qualifying right row and no mark/restore is needed;
* the same uniqueness bound is the one that makes `fetch = some 1` equal `fetch = none`
  (`joinRows_inner_unique_fetch_one`).

A `LEFT JOIN` with the same bound and an *exact-one* `INNER JOIN` on `.const true` collapse
all the way to the left input; those branches are not this topic and are covered elsewhere.
-/

namespace SummonDB.Tests.Coverage.JoinInnerUnique
open DAG Verification

/-! ## Rule registry and optimizer instance -/

private def rules := joinRules ++
  joinCandidateRules.filter (·.id == "join.elim-outer-unique")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100 }, registry := (Registry.create rules).get (by decide) }

/-! ## Positive plan: unique right side under a left-only projection -/

/-- The right input is a two-row `.values` literal table. Its certified `CardBound` is
unconditional (`TableBounds.none`), so `isAtMostOneRow g 1 = true` holds for *every*
database. It still contains a NULL row and is joined with a duplicated left scan. -/
private def input : MultiRoot :=
  ⟨[.project [.col 0] 0, .join .inner (.eq (.col 0) (.col 1)) 0 1,
    .scan "lhs", .values [.number] [[1], [.null]]], [0, 2, 0]⟩

/-- `uniqueJoinElimPass` rewrites the unique inner join to a `semi` join; the left-input
projection then selects the same left columns. -/
private def expected : MultiRoot :=
  ⟨[.project [.col 0] 0, .join .semi (.eq (.col 0) (.col 1)) 0 1,
    .scan "lhs", .values [.number] [[1], [.null]]], [0, 2, 0]⟩

/-- Negative near miss 1: the right side is a *scan*, so nothing is certified about its
cardinality and the rule must not fire. -/
private def rightScan : MultiRoot :=
  ⟨[.project [.col 0] 0, .join .inner (.eq (.col 0) (.col 1)) 0 1,
    .scan "lhs", .scan "rhs"], [0, 2, 0]⟩

/-- Negative near miss 2: the projection reads a right-side column, so the join may not be
reduced even though the right side is unique. -/
private def readsRight : MultiRoot :=
  ⟨[.project [.col 0, .col 2] 0, .join .inner (.eq (.col 0) (.col 1)) 0 1,
    .scan "lhs", .values [.number] [[1], [.null]]], [0, 2, 0]⟩

/-- Negative near miss 3: `semi`/`anti` inputs are already existence joins. -/
private def alreadySemi : MultiRoot :=
  ⟨[.project [.col 0] 0, .join .semi (.eq (.col 0) (.col 1)) 0 1,
    .scan "lhs", .values [.number] [[1], [.null]]], [0, 2, 0]⟩

private def sources : Schemas := fun _ => some [.number]

/-- `lhs` has a NULL row and duplicate rows; `rhs` has two rows, so the many-to-many case
is genuinely exercised by the *disabled* control. -/
private def data : DB := fun name =>
  if name == "lhs" then [[1], [.null], [1], [4]] else [[1], [.null]]

/-- Independent explicit expected table for the unique case: the `semi` join keeps the left
rows that have a match, in order, once per left occurrence. -/
private def expectedUnique : Table := [[1], [1]]

/-- Independent explicit expected table for the unbounded control (duplicate right `1`). -/
private def expectedUnbounded : Table := [[1], [1], [1], [1]]

private def request (plan : MultiRoot) (strategy : Strategy) (enabled : Bool) :
    OptimizationRequest :=
  { plan, sources, strategy,
    disabled := if enabled then [] else ["join.elim-outer-unique"] }

/-! ## Registration: the topic's registered rule id -/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered :
    "join.elim-outer-unique" ∈ standardRegistry.rules.map (·.id) := by decide

/-! ## Audited production soundness -/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem sound :
    "join.elim-outer-unique" ∈ standardRegistry.rules.map (·.id) ∧
    -- the unique-inner execution law: `fetch = some 1` equals `fetch = none`
    (∀ (p : Pred) (l r : Table), UniqueKeyMatch p l r →
      joinRows .inner p l r (some 1) = joinRows .inner p l r none) ∧
    -- the exact rewrite law the registered rule performs on this topic
    (∀ (p : Pred) (l r : Table) (es : List Expr) (wl : Nat),
      (∀ a ∈ l, a.length = wl) →
      es.all (exprColsBelow wl) = true →
      UniqueKeyMatch p l r →
      (joinRows .inner p l r none).map (SummonDB.project es) =
        (joinRows .semi p l r none).map (SummonDB.project es)) ∧
    -- the registered pass preserves every database
    (∀ (m : MultiRoot) (db : DB), (uniqueJoinElimPass.run m).eval db = m.eval db) ∧
    ∀ (q : OptimizationRequest) (r : OptimizationResult opt q) (db : DB)
      (backend : Execution),
      db.Conforms q.sources →
      r.plan.validate q.sources = q.plan.validate q.sources ∧
      r.execute db backend = q.plan.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun p l r h => joinRows_inner_unique_fetch_one p l r h,
    fun p l r es wl hl hes h => project_innerJoin_eq_semi_of_unique p l r es wl hl hes h,
    fun m db => uniqueJoinElimPass.preserves db m, ?_⟩
  intro q r db backend hdb
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hdb

/-! ## Independent concrete regression: step shape, schemas and both directions -/

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem regression :
    -- positive: the unique inner join becomes a `semi` join, order and roots preserved
    MultiRoot.step uniqueJoinElimPass input = expected ∧
    -- positive: schemas of the rewritten plan are the original two root schemas
    (MultiRoot.step uniqueJoinElimPass input).validate sources =
      some [[.number], [.number], [.number]] ∧
    input.validate sources = some [[.number], [.number], [.number]] ∧
    -- negative: an uncertified right side is left completely alone
    MultiRoot.step uniqueJoinElimPass rightScan = rightScan ∧
    -- negative: a projection that reads the right side is left completely alone
    MultiRoot.step uniqueJoinElimPass readsRight = readsRight ∧
    -- near miss: a `semi` join is not rewritten into another `semi` join
    MultiRoot.step uniqueJoinElimPass alreadySemi = alreadySemi ∧
    -- the disabled control really is the unbounded inner join, not a semi join
    input.eval data = [expectedUnique, data "lhs", expectedUnique] ∧
    expected.eval data = [expectedUnique, data "lhs", expectedUnique] ∧
    rightScan.eval data = [expectedUnbounded, data "lhs", expectedUnbounded] := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-! ## Optimization: rule selection, cost, execution and schemas at each root -/

private def check (strategy : Strategy) (enabled : Bool) (plan want : MultiRoot)
    (wantOut : List Table) : Bool := Id.run do
  let some r := opt.optimize (request plan strategy enabled) | return false
  let shape := if enabled then r.plan == want else r.plan == plan
  let costOK := if enabled then r.cost ≤ opt.objective plan else r.cost == opt.objective plan
  return shape && costOK && r.execute data == wantOut &&
    r.plan.validate sources == some [[.number], [.number], [.number]]

private def uniqueOut : List Table := [expectedUnique, data "lhs", expectedUnique]
private def unboundedOut : List Table :=
  [expectedUnbounded, data "lhs", expectedUnbounded]

#guard check .exact true input expected uniqueOut
#guard check (.bounded 1) true input expected uniqueOut
#guard check (.hep 1) true input expected uniqueOut
#guard check .exact false input input uniqueOut
#guard check .exact true rightScan rightScan unboundedOut
#guard check .exact false rightScan rightScan unboundedOut
#guard check .exact true readsRight readsRight [expectedUnique, data "lhs", expectedUnique]

def evidence : Evidence :=
  ⟨"join.inner-unique", ``uniqueJoinElimExpansion, ``sound, ``Optimizer.optimize, ``regression,
   "Unique-inner join under a left-only projection reduces to a semi join on a shared scan with repeated roots, NULL atoms and duplicate rows; uncertified, right-reading and already-semi plans are untouched"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.JoinInnerUnique
