import SummonDB.Optimizer
import SummonDB.Verification.Coverage
import SummonDB.Rules.Stream.Join

/-!
# `stream.left-join-redundant-outer-on-elim`

Production rule `Rules.Stream.leftRedundantRule`, registered in
`DAG.streamCandidateRules` as topic id
`stream.left-join-redundant-outer-on-elim` (priority 65, `cleanupPhases`).

Production shape (confirmed in `SummonDB/Rules/Stream/Join.lean`):

```
  apply g n := match n with
  | .filter p k =>
    match prior g k with
    | .join (.left w) (.and t q) i j =>
      if p == t && onLeft g i p then
        ⟨[.filter p 0, .join (.left w) q i j], 0⟩
      else .keep n
    | _ => .keep n
  | _ => .keep n
```

So a `filter p` whose input `prior g k` is a `LEFT JOIN` node whose `ON`
predicate is the conjunction `t ∧ q` loses the conjunct `t` when `p == t`
(syntactic identity, NOT semantic equivalence) and `onLeft g i p` holds,
i.e. the join's left input node `i` has a certified row width `w` with
`predColsBelow w p = true`. The replacement prepends a fresh head
`filter p` and re-indexes the join's operands; the borrowed
`rowWidthProperty.correct` gives the left-only column bound.

Everything below is exercised through `Optimizer.optimize` and the
`MultiRoot.step` pass entry point of the REAL `Rules.Stream.leftRedundantRule`,
with independent expected tables and schemas (never `eval` as the only
expectation).
-/

namespace SummonDB.Tests.Coverage.StreamLeftJoinRedundantOuterOnElim
open DAG Verification

private def ruleId : String := "stream.left-join-redundant-outer-on-elim"

private def rule : Pass := Rules.Stream.leftRedundantRule.toPass ruleId

private def rules : List Rule :=
  streamCandidateRules.filter (·.id == ruleId)

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def sources : Schemas := fun _ => some [.number]

/-- Outer `WHERE` predicate: `t0.nr = 1`. -/
private def pEq : Pred := .eq (.col 0) (.lit 1)

/-- Join predicate that must survive: `t0.nr = t1.nr`. -/
private def pMatch : Pred := .eq (.col 0) (.col 1)

/-- A conjunction conjunct that is NOT the outer predicate (must not be stripped). -/
private def pGt : Pred := .gt (.col 0) (.lit 0)

/-- Predicate referencing a right-side column (fails `onLeft`). -/
private def pRight : Pred := .gt (.col 1) (.lit 0)

/-- A conjunction whose second operand equals the outer predicate, but whose first
    operand does not (the rule only strips the FIRST conjunct). -/
private def pSwap : Pred := .and pMatch pEq

/-- The graph under test: `filter p (left-join (p ∧ q) (project [col 0] lhs) rhs)`.
    The left input is wrapped in `.project [.col 0] 0` so `rowWidthProperty.derive`
    certifies its row width as `some 1` (enabling `onLeft`). -/
private def input (p : Pred) (q : Pred) (kind : JoinKind) : MultiRoot :=
  ⟨[.filter p 0, .join kind (.and p q) 0 2, .project [.col 0] 0, .scan "lhs", .scan "rhs"],
    [0, 4, 0]⟩

/-- What `Rules.Stream.leftRedundantRule` produces after `MultiRoot.step` on the positive
    shape: the head `filter p` is re-created over a join whose ON lost the redundant
    conjunct, the superseded join slot is pruned to `.values [] []`, and the shared
    root index shifts from `4` to `5`. -/
private def expectedShape (p q : Pred) (w : Nat) : MultiRoot :=
  ⟨[.filter p 0, .join (.left w) q 1 3, .values [] [], .project [.col 0] 0,
    .scan "lhs", .scan "rhs"], [0, 5, 0]⟩

private def request (p q : Pred) (kind : JoinKind) (strategy : Strategy)
    (enabled : Bool) : OptimizationRequest :=
  { plan := input p q kind, sources, strategy,
    disabled := if enabled then [] else [ruleId] }

/-! ## Independent data and expected tables -/

private def data : DB := fun name =>
  if name == "lhs" then [[1], [.null], [4], [4]]
  else [[1], [.null], [4]]

/-- Hand-computed `LEFT JOIN` output for `input pEq pMatch (.left 1)`, then `filter pEq`.
    Only the left row of width 1 with `nr = 1` survives the outer filter; the left
    rows `NULL`, `4`, `4` are dropped by `test pEq` (= FALSE / UNKNOWN). -/
private def expectedPositive : Table := [[1, 1]]

/-- A right-side row that only matches the `NULL` left row: with `pEq` on the left
    alone, the right row `[.null]` can never be paired (SQL 3VL `NULL = NULL`). -/
private def expectedPositiveNoNull : Table := [[1, 1]]

/-! ## Registration -/

private theorem registry_create_rules {rs : List Rule} {h} :
    ((Registry.create rs).get h).rules = rs := by
  unfold Registry.create at h ⊢
  split at h <;> try contradiction
  split at h <;> try contradiction
  simp [*]

theorem registered : ruleId ∈ standardRegistry.rules.map (·.id) := by
  unfold standardRegistry
  rw [registry_create_rules]
  simp only [standardRules, List.flatten, List.append_assoc, List.mem_append, List.map_append]
  repeat (first | exact Or.inl (by decide) | apply Or.inr)

/-! ## Soundness (production theorems) -/

/-- `Rules.Stream.leftRedundantRule` is an `Expansion` whose `sound` field is the
    production proof `leftRedundant`; registered via `ofExpansion`, it is therefore a
    DAG-equivalence rule. We also record the underlying row-level statement. -/
theorem sound :
    ruleId ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB),
      ((Rules.Stream.leftRedundantRule.toPass ruleId).run m).eval db = m.eval db) ∧
    (∀ (p q : Pred) (w : Nat) (l r : Table),
      (∀ a ∈ l, predColsBelow a.length p = true) →
      (joinRows (.left w) q l r).filter (test p) =
        (joinRows (.left w) (.and p q) l r).filter (test p)) ∧
    ∀ (q : OptimizationRequest) (r : OptimizationResult opt q) (db : DB)
      (backend : Execution),
      db.Conforms q.sources →
      r.plan.validate q.sources = q.plan.validate q.sources ∧
      r.execute db backend = q.plan.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, ?_, ?_, ?_⟩
  · intro m db
    exact (Rules.Stream.leftRedundantRule.toPass ruleId).preserves db m
  · intro p q w l r h
    exact Rules.Stream.leftRedundant p q w l r h
  · intro q r db backend hd
    refine ⟨r.typed, r.execute_correct db backend, ?_⟩
    rw [r.execute_correct db backend, ← r.original]
    exact r.input.eval_sound hd

/-! ## Explicit positive, boundary and negative regressions

These are pure `decide` facts about the production pass; each expected value is
spelled out independently of evaluation.
-/

/-- The production rewrite fires on the documented shape and preserves root
    order/multiplicity (`[0, 5, 0]`) with the dead join slot pruned. -/
private theorem fires_on_documented_shape :
    MultiRoot.step rule (input pEq pMatch (.left 1)) =
      expectedShape pEq pMatch 1 := by decide

/-- Root multiplicity and expanded-plus-pruned node count are exact. -/
private theorem preserved_roots_and_length :
    (MultiRoot.step rule (input pEq pMatch (.left 1))).roots = [0, 5, 0] ∧
    (MultiRoot.step rule (input pEq pMatch (.left 1))).graph.length = 6 := by
  decide

/-- The `LEFT` join kind and its right-padding width `1` are untouched by the rule. -/
private theorem preserved_join_kind :
    (MultiRoot.step rule (input pEq pMatch (.left 1))).graph =
      [.filter pEq 0, .join (.left 1) pMatch 1 3, .values [] [],
       .project [.col 0] 0, .scan "lhs", .scan "rhs"] := by decide

/-- Negative 1: `p != t` (outer predicate is not the first conjunct) → no rewrite. -/
private theorem negative_predicate_mismatch :
    MultiRoot.step rule
        (⟨[.filter pGt 0, .join (.left 1) (.and pEq pMatch) 0 2,
           .project [.col 0] 0, .scan "lhs", .scan "rhs"], [0]⟩ : MultiRoot) =
      (⟨[.filter pGt 0, .join (.left 1) (.and pEq pMatch) 0 2,
         .project [.col 0] 0, .scan "lhs", .scan "rhs"], [0]⟩ : MultiRoot) := by decide

/-- Negative 2: `onLeft` fails when the surviving predicate references a right-side
    column of the join's left input schema (width 1 only). -/
private theorem negative_not_left_only :
    MultiRoot.step rule
        (⟨[.filter pRight 0, .join (.left 1) (.and pRight pMatch) 0 2,
           .project [.col 0] 0, .scan "lhs", .scan "rhs"], [0]⟩ : MultiRoot) =
      (⟨[.filter pRight 0, .join (.left 1) (.and pRight pMatch) 0 2,
         .project [.col 0] 0, .scan "lhs", .scan "rhs"], [0]⟩ : MultiRoot) := by decide

/-- Negative 3: the rule strips only the FIRST conjunct; when the outer predicate is
    the second conjunct, nothing is removed (structural, not semantic, matching). -/
private theorem negative_target_is_second_conjunct :
    MultiRoot.step rule
        (⟨[.filter pEq 0, .join (.left 1) pSwap 0 2,
           .project [.col 0] 0, .scan "lhs", .scan "rhs"], [0]⟩ : MultiRoot) =
      (⟨[.filter pEq 0, .join (.left 1) pSwap 0 2,
         .project [.col 0] 0, .scan "lhs", .scan "rhs"], [0]⟩ : MultiRoot) := by decide

/-- Negative 4: an `INNER` join with the same predicate is a different node shape and
    is left alone by this rule (it is `stream.streamjoin-on-pushdown`'s matter). -/
private theorem negative_inner_join_untouched :
    MultiRoot.step rule
        (⟨[.filter pEq 0, .join .inner (.and pEq pMatch) 0 2,
           .project [.col 0] 0, .scan "lhs", .scan "rhs"], [0]⟩ : MultiRoot) =
      (⟨[.filter pEq 0, .join .inner (.and pEq pMatch) 0 2,
         .project [.col 0] 0, .scan "lhs", .scan "rhs"], [0]⟩ : MultiRoot) := by decide

/-- Negative 5: a `LEFT` join whose `ON` is a single predicate (not a conjunction) is
    not matched. -/
private theorem negative_non_conjunctive_on :
    MultiRoot.step rule
        (⟨[.filter pEq 0, .join (.left 1) pMatch 0 2,
           .project [.col 0] 0, .scan "lhs", .scan "rhs"], [0]⟩ : MultiRoot) =
      (⟨[.filter pEq 0, .join (.left 1) pMatch 0 2,
         .project [.col 0] 0, .scan "lhs", .scan "rhs"], [0]⟩ : MultiRoot) := by decide

/-- Negative 6: `onLeft` fails when the join's left input is a bare `.scan` (unknown
    width metadata), so even the syntactically matching shape is left alone. -/
private theorem negative_unknown_left_width :
    MultiRoot.step rule
        (⟨[.filter pEq 0, .join (.left 1) (.and pEq pMatch) 0 1,
           .scan "lhs", .scan "rhs"], [0]⟩ : MultiRoot) =
      (⟨[.filter pEq 0, .join (.left 1) (.and pEq pMatch) 0 1,
         .scan "lhs", .scan "rhs"], [0]⟩ : MultiRoot) := by decide

/-- `onLeft` is a real metadata gate: `rowWidthProperty.derive` certifies width `1`
    for a `.project [.col 0] 0` left input and returns `none` for a bare `.scan`. -/
private theorem width_metadata_gate :
    read (tabulate rowWidthProperty.derive
        [.project [.col 0] 0, .scan "lhs", .scan "rhs"]) 0 = some 1 ∧
    read (tabulate rowWidthProperty.derive
        [.scan "lhs", .scan "rhs"]) 0 = none := by decide

/-- Explicit regression of the production rule: rewrite shape, root multiplicity,
    valid-against-schema and node-count preservation. -/
theorem regression :
    MultiRoot.step rule (input pEq pMatch (.left 1)) = expectedShape pEq pMatch 1 ∧
    (MultiRoot.step rule (input pEq pMatch (.left 1))).roots = [0, 5, 0] ∧
    (MultiRoot.step rule (input pEq pMatch (.left 1))).validate sources =
      some [[.number, .number], [.number], [.number, .number]] ∧
    (MultiRoot.step rule (input pEq pMatch (.left 1))).graph.length = 6 ∧
    MultiRoot.step rule (input pEq pMatch (.left 1)) ≠ input pEq pMatch (.left 1) := by
  refine ⟨fires_on_documented_shape, preserved_roots_and_length.1, ?_, ?_, ?_⟩
  · decide
  · exact preserved_roots_and_length.2
  · decide

/-- Independent expected table: hand-computed result of the positive rewrite on
    `data`, spelled out as a literal table rather than by evaluating the input. -/
private theorem expected_table_positive :
    (MultiRoot.step rule (input pEq pMatch (.left 1))).eval data =
      [expectedPositive, data "rhs", expectedPositive] := by decide

theorem execute_sound_positive :
    (MultiRoot.step rule (input pEq pMatch (.left 1))).eval data =
      (input pEq pMatch (.left 1)).eval data ∧
    (MultiRoot.step rule (input pEq pMatch (.left 1))).eval data =
      [expectedPositive, data "rhs", expectedPositive] ∧
    expectedPositive = [[1, 1]] := by
  refine ⟨MultiRoot.step_sound rule _ data, expected_table_positive, rfl⟩

/-- `NULL` rows: the right `NULL` row can never match any left row under
    `pMatch` (`NULL = NULL` is UNKNOWN), and left `NULL`/`4` rows fail `pEq`, so
    only `[1, 1]` survives — the same table before and after the rewrite. -/
private theorem null_rows_exact :
    (MultiRoot.step rule (input pEq pMatch (.left 1))).eval data =
      [expectedPositiveNoNull, data "rhs", expectedPositiveNoNull] ∧
    (input pEq pMatch (.left 1)).eval data =
      [expectedPositiveNoNull, data "rhs", expectedPositiveNoNull] := by
  decide

/-- Duplicate left rows: `[4]` appears twice in `data "lhs"`; both copies are
    rejected by the outer `WHERE pEq`, so the bag-preserving rewrite yields no
    duplicated output. -/
private theorem duplicate_rows_eliminated :
    (MultiRoot.step rule (input pEq pMatch (.left 1))).eval data =
      [expectedPositive, data "rhs", expectedPositive] ∧
    expectedPositive.length = 1 := by
  decide

/-- Shared consumers: when the join node itself is also a root (`roots = [0, 1, 0]`),
    its unfiltered table is preserved alongside the rewritten root `[1, 1]`. -/
private theorem shared_consumer_table :
    let m : MultiRoot :=
      ⟨[.filter pEq 0, .join (.left 1) (.and pEq pMatch) 0 2,
        .project [.col 0] 0, .scan "lhs", .scan "rhs"], [0, 1, 0]⟩
    ((MultiRoot.step rule m).eval data)[1]! =
      [[1, 1], [.null, .null], [4, .null], [4, .null]] := by decide

/-- Empty inputs: an empty right table yields one `NULL`-padded row per left row,
    and the outer `pEq` filter keeps only the `nr = 1` row. -/
private theorem empty_right_table :
    (MultiRoot.step rule (input pEq pMatch (.left 1))).eval
        (fun n => if n == "lhs" then [[1], [.null], [4]] else []) =
      [[[1, .null]], [], [[1, .null]]] := by decide

/-- Empty left table: both filtered roots yield `[]` while the shared `rhs` root
    keeps its rows. -/
private theorem empty_left_table :
    (MultiRoot.step rule (input pEq pMatch (.left 1))).eval
        (fun n => if n == "lhs" then [] else [[1], [.null]]) =
      [[], [[1], [.null]], []] := by decide

/-! ## `#guard` never-hit and never-fired boundary checks -/

-- The guard is an explicit decision procedure; these check the production rule does
-- NOT fire when it must not, and DOES fire on the documented shape.
#guard MultiRoot.step rule (input pEq pMatch (.left 1)) == expectedShape pEq pMatch 1
#guard MultiRoot.step rule (input pEq pMatch (.left 1)) != input pEq pMatch (.left 1)
#guard MultiRoot.step rule
    (⟨[.filter pGt 0, .join (.left 1) (.and pEq pMatch) 0 2,
       .project [.col 0] 0, .scan "lhs", .scan "rhs"], [0]⟩ : MultiRoot) ==
  (⟨[.filter pGt 0, .join (.left 1) (.and pEq pMatch) 0 2,
     .project [.col 0] 0, .scan "lhs", .scan "rhs"], [0]⟩ : MultiRoot)
#guard MultiRoot.step rule
    (⟨[.filter pRight 0, .join (.left 1) (.and pRight pMatch) 0 2,
       .project [.col 0] 0, .scan "lhs", .scan "rhs"], [0]⟩ : MultiRoot) ==
  (⟨[.filter pRight 0, .join (.left 1) (.and pRight pMatch) 0 2,
     .project [.col 0] 0, .scan "lhs", .scan "rhs"], [0]⟩ : MultiRoot)
#guard MultiRoot.step rule
    (⟨[.filter pEq 0, .join (.left 1) pSwap 0 2,
       .project [.col 0] 0, .scan "lhs", .scan "rhs"], [0]⟩ : MultiRoot) ==
  (⟨[.filter pEq 0, .join (.left 1) pSwap 0 2,
     .project [.col 0] 0, .scan "lhs", .scan "rhs"], [0]⟩ : MultiRoot)
#guard MultiRoot.step rule
    (⟨[.filter pEq 0, .join .inner (.and pEq pMatch) 0 2,
       .project [.col 0] 0, .scan "lhs", .scan "rhs"], [0]⟩ : MultiRoot) ==
  (⟨[.filter pEq 0, .join .inner (.and pEq pMatch) 0 2,
     .project [.col 0] 0, .scan "lhs", .scan "rhs"], [0]⟩ : MultiRoot)
#guard MultiRoot.step rule
    (⟨[.filter pEq 0, .join (.left 1) pMatch 0 2,
       .project [.col 0] 0, .scan "lhs", .scan "rhs"], [0]⟩ : MultiRoot) ==
  (⟨[.filter pEq 0, .join (.left 1) pMatch 0 2,
     .project [.col 0] 0, .scan "lhs", .scan "rhs"], [0]⟩ : MultiRoot)
#guard MultiRoot.step rule
    (⟨[.filter pEq 0, .join (.left 1) (.and pEq pMatch) 0 1,
       .scan "lhs", .scan "rhs"], [0]⟩ : MultiRoot) ==
  (⟨[.filter pEq 0, .join (.left 1) (.and pEq pMatch) 0 1,
     .scan "lhs", .scan "rhs"], [0]⟩ : MultiRoot)

/-! ## Optimizer integration: exact, bounded 1, hep 1 and disabled control -/

/-- The optimizer accepts the plan, returns the documented rewritten shape when the
    rule is enabled, keeps the input shape when disabled, preserves schemas and
    executes to the independently computed tables. -/
private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let m := input pEq pMatch (.left 1)
  let some r := opt.optimize (request pEq pMatch (.left 1) strategy enabled) | return false
  let want := if enabled then expectedShape pEq pMatch 1 else m
  let shape := r.plan == want
  let costOK := r.cost ≤ opt.objective m
  let schemaOK := r.plan.validate sources == some [[.number, .number], [.number], [.number, .number]]
  return shape && costOK && schemaOK &&
    r.execute data == [expectedPositive, data "rhs", expectedPositive]

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

-- Disabled control must actually disable: the optimizer returns the original plan.
#guard Id.run do
  let m := input pEq pMatch (.left 1)
  let some r := opt.optimize (request pEq pMatch (.left 1) .exact false) | return false
  return r.plan == m && r.execute data == m.eval data

-- The rewrite strictly lowers the modeled objective on this plan.
#guard opt.objective (expectedShape pEq pMatch 1) < opt.objective (input pEq pMatch (.left 1))

/-- For the exact strategy the optimizer's own search is complete on this input:
    the selected candidate is the minimum over all enumerated candidates. -/
theorem exact_search_sound :
    ∀ (r : OptimizationResult opt (request pEq pMatch (.left 1) .exact true))
      (y : Optimizer.Candidate opt (request pEq pMatch (.left 1) .exact true) r.input)
      (_ : DP.Reaches (Optimizer.Candidate.steps opt _ r.input)
            (Optimizer.Candidate.initial opt _ r.input) y),
      r.cost ≤ opt.objective y.logical.output.dag y.policy :=
  fun r y hy => r.exact_minimum rfl y hy

-- Negative optimizer control: with the predicate referencing the right column,
-- the optimizer must NOT change the plan graph (the rule does not fire).
#guard Id.run do
  let m : MultiRoot :=
    ⟨[.filter pRight 0, .join (.left 1) (.and pRight pMatch) 0 2,
      .project [.col 0] 0, .scan "lhs", .scan "rhs"], [0]⟩
  let some r := opt.optimize
      { plan := m, sources, strategy := .exact, disabled := [] } | return false
  return r.plan.graph == m.graph && r.execute data == m.eval data

def evidence : Evidence :=
  ⟨ruleId, ``Rules.Stream.leftRedundantRule, ``sound, ``Optimizer.optimize, ``regression,
   "Redundant outer WHERE conjunct elimination from LEFT JOIN ON: exact, bounded 1, hep 1, \
    disabled control, NULL and duplicate rows, shared roots [0,4,0], empty inputs"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.StreamLeftJoinRedundantOuterOnElim
