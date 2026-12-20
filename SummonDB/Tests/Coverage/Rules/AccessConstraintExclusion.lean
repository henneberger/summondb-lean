import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.AccessConstraintExclusion
open DAG Verification

/-!
# `access.constraint-exclusion` — end-to-end coverage

Catalog shape: a table family is a `UNION ALL` of per-partition `VALUES` branches (each
branch satisfies a `CHECK (y = k)` constraint), filtered by a predicate on the partition
column.  `constraintExclusionRule` certifies per-column bounds for every node and prunes
a branch when the residual `WHERE` clause is unsatisfiable on it.

Everything below drives the *production* `constraintExclusionRule` through the real
registry with all unrelated rules disabled.  No substitute plans, no cost tuning.
-/

/-- Only the production constraint-exclusion rule is enabled. -/
private def rules : List Rule :=
  standardRules.filter (·.id == "access.constraint-exclusion")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def s1 : Schema := [.number]
private def key : Expr := .col 0
private def p2021 : Pred := .eq key (.lit 2021)
private def p2020 : Pred := .eq key (.lit 2020)

/-- Graph written top-first (index 0 is the output, refs are "below"):
  top  0: `.filter (y = 2021) 0`        SELECT * FROM t WHERE y = 2021
       1: `.union true 0 1`             branchB ∪_ALL branchA
       2: `.values [number] [[2021]]`   branch B, CHECK (y = 2021)
       3: `.values [number] [[2020]]`   branch A, CHECK (y = 2020)
-/
private def graph : Graph :=
  [.filter p2021 0, .union true 0 1, .values s1 [[2021]], .values s1 [[2020]]]

private def input : MultiRoot := ⟨graph, [0]⟩
private def sources : Schemas := fun _ => some s1

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else ["access.constraint-exclusion"] }

private def pass : Pass := constraintExclusionRule.toPass "access.constraint-exclusion"

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem registered : "access.constraint-exclusion" ∈ standardRegistry.rules.map (·.id) := by
  decide

/-- Production rule's own soundness: semantics-preserving on every graph/db/node. -/
theorem rule_preserves (db : DB) (g : Graph) (n : Node) :
    (constraintExclusionRule.apply g n).result db g = n.exec db (read (tables db g)) :=
  constraintExclusionRule.sound db g n

/-- The pass rebuilds the multi-root plan; evaluation is preserved on every db. -/
theorem pass_sound (db : DB) (m : MultiRoot) :
    (pass.run m).eval db = m.eval db :=
  pass.preserves db m

/-- Optimizer-level soundness for this exact pass: for every strategy, conforming db and
backend, the result validates the input schema, executes to the input evaluation, and
is typed by the input schemas. -/
theorem sound :
    "access.constraint-exclusion" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB), (pass.run m).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources =
          input.validate (request strategy true).sources ∧
        r.execute db backend = input.eval db ∧
        List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => pass_sound db m, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

/-! ### Predicate theorem prover: check-constrained column bounds -/

private def bA (c : Nat) : ColBounds :=
  if c == 0 then .bounded 2020 2020 false else .unknown

private def bB (c : Nat) : ColBounds :=
  if c == 0 then .bounded 2021 2021 false else .unknown

/-- Branch A (all y = 2020) cannot satisfy `y = 2021`. -/
theorem excludes_A : predExcluded bA p2021 = true := by decide

/-- Branch B (all y = 2021) satisfies `y = 2021`; it is kept. -/
theorem keeps_B : predExcluded bB p2021 = false := by decide

/-- Near miss: `y = 2020` is not excluded by branch A (bounds touch the literal). -/
theorem near_miss : predExcluded bA p2020 = false := by decide

/-- Literal-literal contradiction is excluded in both polarities. -/
theorem lit_contradiction :
    predExcluded bA (.eq (.lit 2021) (.lit 2020)) = true ∧
    predExcluded bA (.neg (.eq (.lit 2021) (.lit 2021))) = true := by
  decide

/-- `NULL` literal equality is excluded (`NULL` compares never true). -/
theorem null_eq_excluded : predExcluded bA (.eq key (.lit .null)) = true := by decide

/-- `IS NOT DISTINCT FROM NULL` is excluded on a non-null column. -/
theorem not_distinct_null_excluded :
    predExcluded bA (.notDistinct key (.lit .null)) = true := by decide

/-- `IS NULL` is excluded on a non-null column. -/
theorem is_null_excluded : predExcluded bA (.isNull key) = true := by decide

/-- `2021 > y` (i.e. `y < 2021`) is excluded on branch B (min = 2021). -/
theorem lt_excluded : predExcluded bB (.gt (.lit 2021) key) = true := by decide

/-- Near miss: `y > 2020` is not excluded on branch B. -/
theorem gt_near_miss : predExcluded bB (.gt key (.lit 2020)) = false := by decide

/-- Boundaries: `y > 2021` and `y < 2020` are excluded by branch B / branch A. -/
theorem gt_above : predExcluded bB (.gt key (.lit 2021)) = true := by decide
theorem lt_below : predExcluded bA (.gt (.lit 2020) key) = true := by decide

/-! ### NULL / duplicates / empty boundaries -/

private def bANull (c : Nat) : ColBounds :=
  if c == 0 then .bounded 2020 2020 true else .unknown

/-- A branch containing a NULL still excludes `y = 2021` (NULL can never equal). -/
theorem null_branch_still_excludes : predExcluded bANull p2021 = true := by decide

/-- But `IS NULL` is NOT excluded there (hasNull = true). -/
theorem null_branch_is_null_kept : predExcluded bANull (.isNull key) = false := by decide

/-- Empty branch (`empty`) excludes every predicate. -/
theorem empty_branch_excludes :
    predExcluded (fun _ => .empty) (.eq key (.lit 1)) = true := by decide

/-- Duplicate rows in a branch do not change its bounds. -/
private def dupTable : Table := [[2021], [2021], [2021]]
theorem dup_bounds : tableColBounds dupTable 0 = .bounded 2021 2021 false := by decide

/-- Multiple positive variants: an `AND` combination and a negated comparison. -/
theorem and_variant :
    predExcluded bA (.and (.gt key (.lit 2030)) (.isNull key)) = true := by decide
theorem neg_variant :
    predExcluded bA (.neg (.eq key (.lit 2020))) = true := by decide

/-! ### Second regression: duplicates and NULL in the pruned branch -/

/-- Same shape, but branch A carries a NULL row and branch B has duplicate rows. -/
private def graph2 : Graph :=
  [.filter p2021 0, .union true 0 1,
   .values s1 [[2021], [2021]], .values s1 [[2020], [.null]]]

private def input2 : MultiRoot := ⟨graph2, [0]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem regression_step2 :
    MultiRoot.step pass input2 =
      ⟨[.filter p2021 1, .values [] [],
        .values s1 [[2021], [2021]], .values [] []], [0]⟩ := by
  decide

/-! ### Shared union and repeated roots -/

/-- Shared union: two filters both consume the same `UNION ALL` table family.

  index 0: `.filter p2021 1`           root A → index 2 (union)
        1: `.filter p2021 0`           root B → index 2 (union)
        2: `.union true 0 1`            → index 3, index 4
        3: `.values s1 [[2021]]`
        4: `.values s1 [[2020]]`
-/
private def sharedGraph : Graph :=
  [.filter p2021 1, .filter p2021 0, .union true 0 1,
   .values s1 [[2021]], .values s1 [[2020]]]

private def sharedInput : MultiRoot := ⟨sharedGraph, [0, 1, 0, 1]⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem regression_shared :
    MultiRoot.step pass sharedInput =
      ⟨[.filter p2021 2, .filter p2021 1, .values [] [],
        .values s1 [[2021]], .values [] []], [0, 1, 0, 1]⟩ := by
  decide

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem regression_shared_eval :
    (MultiRoot.step pass sharedInput).eval (fun _ => []) = sharedInput.eval (fun _ => []) := by
  decide

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem regression_repeated_roots :
    (MultiRoot.step pass sharedInput).roots = [0, 1, 0, 1] := by
  decide

/-! ### Independent concrete regression on the rewrite -/

/-- The graph below the top filter node. -/
private def tail : Graph :=
  [.union true 0 1, .values s1 [[2021]], .values s1 [[2020]]]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
/-- The rule prunes branch A and keeps the surviving branch B: the offered replacement
is the single filter node `.filter p2021 1` (ref 1 = branch B, 2nd node of the tail). -/
theorem regression_offered :
    constraintExclusionRule.apply tail (.filter p2021 0) = ⟨[.filter p2021 1], 0⟩ := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
/-- Full plan after the pass: top filter becomes `.filter p2021 1`; the union and the
unpruned branch A become unreachable from the root and `prune` replaces them with
`.values [] []` (indices are preserved).  Root is `0`. -/
theorem regression_step :
    MultiRoot.step pass input =
      ⟨[.filter p2021 1, .values [] [], .values s1 [[2021]], .values [] []], [0]⟩ := by
  decide

/-- The pruned plan recomputes exactly the original rows. -/
private def data : DB := fun _ => []

/-- Independently specified rows: branch B's row 2021 passes the filter; branch A's 2020
row is filtered out. -/
private def expectedRows : Table := [[2021]]

set_option maxHeartbeats 2000000 in
theorem regression_rows :
    (MultiRoot.step pass input).eval data = input.eval data :=
  (MultiRoot.step_correct pass input).1 data

set_option maxHeartbeats 2000000 in
theorem regression_expected_rows :
    (MultiRoot.step pass input).eval data = [expectedRows] := by
  decide

set_option maxHeartbeats 2000000 in
theorem regression_input_rows :
    input.eval data = [expectedRows] := by
  decide

set_option maxHeartbeats 2000000 in
theorem regression_shared_rows :
    (MultiRoot.step pass sharedInput).eval data =
      [expectedRows, expectedRows, expectedRows, expectedRows] := by
  decide

/-! ### Optimizer integration: selection through the real registry -/

private def expectedPlan : MultiRoot :=
  ⟨[.filter p2021 1, .values [] [], .values s1 [[2021]], .values [] []], [0]⟩

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let baseline := opt.objective input
  return r.plan == (if enabled then expectedPlan else input) &&
    (if enabled then r.cost < baseline else r.cost == baseline) &&
    r.execute data == input.eval data &&
    r.plan.validate sources == input.validate sources

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

def evidence : Evidence :=
  ⟨"access.constraint-exclusion", ``constraintExclusionRule, ``sound, ``Optimizer.optimize,
   ``regression_step,
   "UNION ALL table family of CHECK-constrained VALUES branches; filter on the partition column excludes whole branches by certified bounds"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.AccessConstraintExclusion
