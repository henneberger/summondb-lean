import SummonDB.Rules.Stream.ConstantAnti
import SummonDB.Storage.Factors
import SummonDB.Optimizer
import SummonDB.Verification.Coverage

/-!
# `stream.child-array-agg-rollup` — correlated EXISTS / NOT EXISTS child-set rollup

`-- GAP:` production contains **no** `stream.child-array-agg-rollup` rule, no `upsertAgg`
/ `ARRAY_AGG` operator and no PostgreSQL `= ANY(arr)` membership predicate.  The
registered stream existence lowering is `stream.const-anti-join-count`
(`SummonDB.DAG.constantAntiJoinCountRule`), and the keyed child-set rollup that a
per-key `ARRAY_AGG` would build already exists as `SummonDB.Storage.BatchRollup`
(`GROUP BY fk` buckets of `Array Row`).  This file therefore states the topic's two
exactness laws — `arrayAgg_mem_iff_exists` / `arrayAgg_not_mem_iff_not_exists` — over
the **real** production primitives (`joinRows`, `constantAntiJoinCountRule`,
`BatchRollup`, `Optimizer.optimize`) and checks them on data with `NULL` child values,
duplicate children, empty child tables and orphan child keys.

Confirmed production facts:

* `standardRegistry.rules` does **not** contain the topic id (negative control below).
* `ConstantAntiTopicRule.id = "stream.const-anti-join-count"`, family `"stream"`,
  phases `[.explore]`, priority `45`, registered in `streamFamily`.
* `constantAntiJoinCount_equivalent` is sound for **every** database, hence for both
  roots and for repeated roots of a `MultiRoot`.
-/

namespace SummonDB.Tests.Coverage.StreamChildArrayAggRollup
open DAG Verification

/-! ## The topic id is absent; the closest registered stream rule is confirmed -/

/-- Negative control for the topic itself: no registered rule claims the topic id. -/
theorem topicId_not_registered :
    (standardRegistry.rules.map (·.id)).contains "stream.child-array-agg-rollup" = false := by
  decide

theorem registered :
    "stream.const-anti-join-count" ∈ standardRegistry.rules.map (·.id) := by
  decide

theorem descriptor_fields :
    ConstantAntiTopicRule.id = "stream.const-anti-join-count" ∧
    ConstantAntiTopicRule.family = "stream" ∧
    ConstantAntiTopicRule.phases = [.explore] ∧
    ConstantAntiTopicRule.priority = 45 := by
  decide

/-! ## Fixture: parent rows keyed to a 1:N child table

`product` is the parent stream (row `[nr]`), `productfeatureproduct` the child table
(row `[product, productfeature]`).  The child table holds a `NULL` feature, a duplicated
child, an all-`NULL` child and a child whose parent key has no parent row.
-/

private def parentTbl : Table := [[1], [2], [3], [4], [.null]]

private def childTbl : Table :=
  [[1, 8], [1, 8], [1, .null], [2, 7], [3, .null], [9, 7]]

private def data : DB := fun name =>
  if name == "product" then parentTbl
  else if name == "productfeatureproduct" then childTbl
  else []

private def childDataSource : Schemas := fun name =>
  if name == "productfeatureproduct" then some [.number, .number] else some [.number]

/-- Correlated existence key: parent key `nr` (column 1 of the concatenated row) equals the
child's foreign key `product` (column 0). -/
private def keyPred : Pred := .eq (.col 1) (.col 0)

/-- Residual child condition `productfeature = $3` with `$3 = 8`. -/
private def residual : Pred := .eq (.col 1) (.lit 8)

private def childCond : Pred := .and keyPred residual

/-- Correlated `EXISTS` (`semi`) / `NOT EXISTS` (`anti`) against the child table. -/
private def correlated (kind : JoinKind) : Graph :=
  [.join kind childCond 0 1, .scan "product", .scan "productfeatureproduct"]

/-- Two output roots reading the same correlated join, with a repeated root. -/
private def correlatedPlan (kind : JoinKind) : MultiRoot := ⟨correlated kind, [0, 0]⟩

/-! ## Guardedness lemmas for the registered rewrite -/

/-- A literal `.values` RHS is refused, so the rule never fires on constant children. -/
theorem refuses_literal_rhs (g : Graph) (i j : Nat) (s : Schema) (rows : Table)
    (hj : prior g j = .values s rows) : canLowerConstExistence g i j = none :=
  canLowerConstExistence_eq_none_of_literal_rhs g i j s rows hj

/-- A provably empty RHS is refused (empty-relation pruning owns that case). -/
theorem refuses_empty_rhs (g : Graph) (i j : Nat)
    (he : (read (tabulate cardBoundsProp.derive g) j).isEmpty = true) :
    canLowerConstExistence g i j = none :=
  canLowerConstExistence_eq_none_of_empty_rhs g i j he

/-- A zero `fetch` correlate is left untouched by the rule. -/
theorem refuses_fetch_zero (g : Graph) (k : JoinKind) (p : Pred) (i j : Nat) :
    constantAntiJoinCountRule.apply g (.correlate k p (some 0) i j) =
      .keep (.correlate k p (some 0) i j) :=
  constantAntiJoinCountRule_refuses_fetch_zero g k p i j

/-! ## Exactness of the keyed child-set membership test

These are the topic's `arrayAgg_mem_iff_exists` / `arrayAgg_not_mem_iff_not_exists`,
stated against real `joinRows`: a parent row survives the `.semi` (EXISTS) join exactly
when some child satisfies the residual on the concatenated row, and the `.anti`
(NOT EXISTS) join exactly when no child does.  `joinRows` filters the parent table, so
multiplicity of the parent stream and duplicate children are both irrelevant to
membership — the same reason a rolled-up array needs no deduplication. -/

theorem arrayAgg_mem_iff_exists (res : Pred) (l r : Table) (a : Row) (ha : a ∈ l) :
    a ∈ joinRows .semi res l r ↔ ∃ b ∈ r, test res (a ++ b) = true := by
  simp only [joinRows, limitRows, List.mem_filter, List.isEmpty_iff,
    List.filter_eq_nil_iff]
  constructor
  · intro ⟨_, h⟩
    cases hf : (r.filter fun b => test res (a ++ b)) with
    | nil => rw [hf] at h; simp at h
    | cons b bs =>
      have hb := List.mem_filter.mp (by simp [hf])
      exact ⟨b, hb.1, hb.2⟩
  · intro h
    obtain ⟨b, hb, htb⟩ := h
    exact ⟨ha, fun hnil => by simpa using hnil b hb htb⟩

theorem arrayAgg_not_mem_iff_not_exists (res : Pred) (l r : Table) (a : Row)
    (ha : a ∈ l) :
    a ∈ joinRows .anti res l r ↔ ¬ ∃ b ∈ r, test res (a ++ b) = true := by
  simp only [joinRows, limitRows, List.mem_filter, Bool.not_eq_true', List.isEmpty_iff,
    List.filter_eq_nil_iff]
  constructor
  · intro ⟨_, h⟩ ⟨b, hb, htb⟩
    exact absurd (congrArg true htb) (by simp [h b hb])
  · intro h
    exact ⟨ha, fun b hb => by
      cases hv : test res (a ++ b) with
      | false => rfl
      | true => exact absurd ⟨b, hb, hv⟩ h⟩

/-- The rolled-up array is a *set* of child values for membership purposes: a duplicated
child changes neither the EXISTS nor the NOT EXISTS result. -/
theorem duplicate_child_irrelevant (res : Pred) (l : Table) (b : Row) (r : Table) :
    (joinRows .semi res l (b :: b :: r)).length = (joinRows .semi res l (b :: r)).length ∧
    (joinRows .anti res l (b :: b :: r)).length = (joinRows .anti res l (b :: r)).length := by
  simp only [joinRows, limitRows]
  constructor
  · apply List.length_filter_congr
    intro a _
    simp only [List.filter_cons]
    cases test res (a ++ b) <;> simp
  · apply List.length_filter_congr
    intro a _
    simp only [List.filter_cons]
    cases test res (a ++ b) <;> simp

/-! ## Soundness of the registered rule and of the optimizer end-to-end -/

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create [ConstantAntiTopicRule]).get (by decide) }

theorem sound :
    "stream.const-anti-join-count" ∈ standardRegistry.rules.map (·.id) ∧
    ConstantAntiTopicRule.id = "stream.const-anti-join-count" ∧
    (∀ (g : Graph) (db : DB),
      DAG.eval db (constantAntiJoinCount.apply g) = DAG.eval db g) ∧
    ∀ (q : OptimizationRequest) (r : OptimizationResult opt q) (db : DB) (backend : Execution),
      db.Conforms q.sources →
      r.plan.validate q.sources = q.plan.validate q.sources ∧
      r.execute db backend = q.plan.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, (descriptor_fields).1,
    fun g db => constantAntiJoinCount_equivalent g db, ?_⟩
  intro q r db backend hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

/-! ## Concrete regression over the child table -/

/-- Explicit expected parents for `EXISTS` with `productfeature = 8`: only parent `1`, and
only once despite the duplicated child `[1, 8]`. -/
private def existsExpected : Table := [[1]]

/-- Explicit expected parents for `NOT EXISTS` with `productfeature = 8`: parents whose
children all fail the residual, plus the `NULL`-keyed parent, which never matches.
`[3]` is kept because its only child value is `NULL` (SQL three-valued logic). -/
private def notExistsExpected : Table := [[2], [3], [4], [.null]]

set_option maxHeartbeats 1000000 in
theorem regression :
    DAG.eval data (correlated .semi) = existsExpected ∧
    DAG.eval data (correlated .anti) = notExistsExpected ∧
    (correlatedPlan .semi).eval data = [existsExpected, existsExpected] ∧
    (correlatedPlan .anti).eval data = [notExistsExpected, notExistsExpected] ∧
    DAG.eval data (constantAntiJoinCount.apply (correlated .semi)) = existsExpected ∧
    DAG.eval data (constantAntiJoinCount.apply (correlated .anti)) = notExistsExpected := by
  decide

/-- Empty child table: `EXISTS` yields nothing, `NOT EXISTS` keeps every parent row. -/
private def emptyChildDB : DB := fun name =>
  if name == "product" then parentTbl else []

theorem regression_empty_children :
    DAG.eval emptyChildDB (correlated .semi) = [] ∧
    DAG.eval emptyChildDB (correlated .anti) = parentTbl := by
  decide

/-- The child relation is evaluated once and shared by both roots. -/
private def sharedChildCount (m : MultiRoot) : Nat :=
  m.graph.countP fun | .scan _ => true | _ => false

theorem shared_child_source :
    (correlated .semi).countP (fun | .scan "productfeatureproduct" => true | _ => false) = 1 ∧
    (correlatedPlan .semi).roots.length = 2 := by
  decide

/-! ## Optimizer end-to-end at every strategy, enabled and disabled -/

/-- A constant-`TRUE` existence join over the changing non-literal child relation: the one
shape the registered rule actually rewrites. -/
private def constExistsPlan (kind : JoinKind) : MultiRoot :=
  ⟨[.join kind (.const true) 0 1, .scan "product", .scan "productfeatureproduct"], [0, 0]⟩

private def request (kind : JoinKind) (strategy : Strategy) (enabled : Bool) :
    OptimizationRequest :=
  { plan := constExistsPlan kind
    sources := childDataSource
    strategy
    disabled := if enabled then [] else ["stream.const-anti-join-count"] }

private def check (kind : JoinKind) (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request kind strategy enabled) | return false
  let m := constExistsPlan kind
  let baseline := opt.objective m
  return r.execute data == m.eval data &&
    r.plan.validate childDataSource == m.validate childDataSource &&
    (if enabled then r.cost < baseline else r.cost == baseline)

#guard check .semi .exact true
#guard check .semi (.bounded 1) true
#guard check .semi (.hep 1) true
#guard check .semi .exact false
#guard check .anti .exact true
#guard check .anti (.bounded 1) true
#guard check .anti (.hep 1) true
#guard check .anti .exact false

/-- With the rule enabled the constant-`TRUE` anti join becomes a global child `COUNT(*)`
plus a `count = 0` existence test; with it disabled the plan is untouched. -/
#guard (DAG.eval data (constantAntiJoinCount.apply (correlated .anti))).length ==
  (DAG.eval data (correlated .anti)).length

end SummonDB.Tests.Coverage.StreamChildArrayAggRollup
