import SummonDB.Tests.Integration.Harness
import SummonDB.Stream.Maintenance
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.StreamSkewSaltedJoin

open DAG SummonDB.Stream Verification

/-!
# `stream.skew-salted-join` — Salted + replicated streaming inner join

The production feature is a *streaming serving* primitive, not a registered logical rewrite:
`"stream.skew-salted-join"` occurs in production only in the docstring of `saltedReplicatedJoin`,
and no rule with that id exists in `standardRegistry`.  The implemented surface is

* `saltedReplicatedJoin B saltL p l r` (`SummonDB/Stream/Updates/Aggregate.lean`): salt left rows
  by `saltL a % B`, replicate the right side `B` times, join on equal salt and `p`;
* `saltedReplicatedJoin_eq`: exact row-sequence equality with `joinRows .inner p l r` for `B ≥ 1`;
* `Maintenance.salt` / `Maintenance.offer` (`SummonDB/Stream/Maintenance.lean`): the streaming
  inner-join path that picks the salt count from the observed left size and, after the serving
  fast paths (`sharedJoin`, `parents`, `indexedRewrite`, `event.frontier`, `probe`), answers the
  node with `saltedReplicatedJoin (m.salt l) rowBucket p l r`, transporting the
  `saltedReplicatedJoin_eq` proof inside the subtype.

This file exercises that actual production path: the optimizer runs over real requests
(exact / bounded 1 / hep 1 / all-disabled), the optimized plan is executed through
`Execution.stream := some m`, and every streamed root is compared with an independent,
hand-written expected table.
-/

/-! ## Fixtures: multi-root, repeated consumers, NULL and duplicate rows -/

private def source : String := "orders"
private def other : String := "tenants"

/-- Equi-join predicate on the two source columns. -/
private def eq : Pred := .eq (.col 0) (.col 1)

/-- Root 0 is the inner join; the root vector re-uses the scans and repeats root 0, so root
count, order and duplicates must all survive optimization. -/
private def joinPlan : Graph := [.join .inner eq 0 1, .scan source, .scan other]
private def input : MultiRoot := ⟨joinPlan, [0, 0, 1, 0]⟩
private def sources : Schemas := fun _ => some [.number]

/-- Left input: skewed on key `1` (three rows) plus a `NULL` row that must never join. -/
private def leftData : Table := [[1], [2], [1], [.null], [1]]
/-- Right input: `1` and `2` match; `NULL` must not match the left `NULL`. -/
private def rightData : Table := [[1], [2], [.null]]

private def db : DB := fun name =>
  if name == source then leftData else rightData

/-- Independent, explicitly written expected result of the inner join
(`1 x 1` three times, `2 x 2` once, no NULL match). -/
private def expectedJoin : Table := [[1, 1], [2, 2], [1, 1], [1, 1]]

/-- Independent expectation for the whole multi-root plan, in root order. -/
private def expectedRoots : List Table :=
  [expectedJoin, expectedJoin, leftData, expectedJoin]

/-- Independent expected schema of every root of `input`. -/
private def expectedSchemas : List Schema :=
  [[.number, .number], [.number, .number], [.number], [.number, .number]]

theorem expectedJoin_correct : joinRows .inner eq leftData rightData = expectedJoin := by decide +kernel

private def opt : Optimizer := {stats := {rows := fun _ => 100}}

/-- Hot configuration: the left input has `5 ≥ 2` rows, so `salt` returns `extraShards + 1 = 4`. -/
private def hot : Maintenance := {hotRows := 2, batchSize := 2, extraShards := 3}

/-- Cold control: the same left input is below the threshold, so `salt` returns `1`. -/
private def cold : Maintenance := {hotRows := 100, batchSize := 2, extraShards := 3}

/-- Independent, hand-written expected salted/replicated join of the fixture data with `B = 4`. -/
private def expectedSalted4 : Table := [[1, 1], [2, 2], [1, 1], [1, 1]]

/-- The production salted join at the hot salt count equals the hand-written table, and that
table is the ordinary inner join. -/
theorem expectedSalted_value :
    hot.salt leftData = 4 ∧ cold.salt leftData = 1 ∧
    saltedReplicatedJoin (hot.salt leftData) rowBucket eq leftData rightData = expectedSalted4 ∧
    expectedSalted4 = expectedJoin := by
  refine ⟨by decide +kernel, by decide +kernel, ?_, by decide +kernel⟩
  rw [saltedReplicatedJoin_eq (by decide +kernel) rowBucket eq leftData rightData, expectedJoin_correct]
  rfl

/-! ## Bag equivalence of the salted + replicated join (production theorem) -/

/-- `salt` is always positive: `1` for a cold left input, `extraShards + 1` when the left input
reaches `hotRows`. -/
theorem salt_positive (m : Maintenance) (rows : Table) :
    0 < m.salt rows ∧ (m.salt rows = 1 ∨ m.salt rows = m.extraShards + 1) := by
  unfold Maintenance.salt
  split <;> omega

/-- For any positive bucket count, salted + replicated joining is *exactly* the ordinary inner
join, so the salt/replication transformation is unconditionally bag equivalent. -/
theorem salted_join_bag_equiv (m : Maintenance) (rows l r : Table) :
    saltedReplicatedJoin (m.salt rows) rowBucket eq l r = joinRows .inner eq l r :=
  saltedReplicatedJoin_eq (salt_positive m rows).1 rowBucket eq l r

theorem maintenance_join_equiv (m : Maintenance) (l r : Table) :
    saltedReplicatedJoin (m.salt l) rowBucket eq l r = joinRows .inner eq l r :=
  saltedReplicatedJoin_eq (salt_positive m l).1 rowBucket eq l r

/-- Boundaries: `B = 1` (the cold path, no replication) is still exactly the inner join, while
`B = 0` annihilates the output — the `0 < B` guard of `saltedReplicatedJoin_eq` is necessary. -/
theorem salt_boundary (l r : Table) :
    saltedReplicatedJoin 1 rowBucket eq l r = joinRows .inner eq l r ∧
    saltedReplicatedJoin 0 rowBucket eq l r = [] := by
  refine ⟨saltedReplicatedJoin_eq (by decide +kernel) rowBucket eq l r, ?_⟩
  simp [saltedReplicatedJoin]

/-! ## The actual `offer` salted fallback, isolated from all serving fast paths -/

/-- The node served by the salted fallback of `Maintenance.offer`. -/
private def joinNode : Node := .join .inner eq 0 1

/-- A `Maintenance` with every serving fast path of the inner-join branch disabled
(`sharedJoin`, `parents`, `indexedRewrite`, `event.frontier`, `probe` all absent), so `offer`
must answer through the salted + replicated branch. -/
private def saltedOnly (m : Maintenance) : Maintenance :=
  {m with projection := none, ranking := none, rolling := none, firstBy := none,
          grouped := none, branches := none, parents := none, sharedJoin := none,
          versions := none, lookup := none, commit := none,
          schema := [], event := {}, keys := []}

/-- The served table of `saltedOnly` at `joinNode` is literally
`saltedReplicatedJoin (m.salt l) rowBucket p l r`, with the `saltedReplicatedJoin_eq` proof
carried inside the subtype — this is the production salted branch, not another algorithm. -/
theorem offer_salted_fallback (m : Maintenance) (l r : Table)
    (hl : ¬ ∀ x ∈ l, Schema.accepts [] x = true) :
    (saltedOnly m).offer (fun name => if name == source then l else r)
      (fun i => if i == 0 then l else r) joinNode =
    some ⟨saltedReplicatedJoin ((saltedOnly m).salt l) rowBucket eq l r,
      saltedReplicatedJoin_eq (salt_positive (saltedOnly m) l).1 rowBucket eq l r⟩ := by
  simp [Maintenance.offer, joinNode, saltedOnly, Serving.indexedRewrite, Maintenance.probe, hl]

/-- The offered value also meets the node's own semantics: the served table equals the ordinary
DAG evaluation of `joinNode` on the same inputs. -/
theorem offer_is_node_exec (m : Maintenance) (l r : Table)
    (hl : ¬ ∀ x ∈ l, Schema.accepts [] x = true) :
    ∀ v : {out : Table // out = joinNode.exec (fun _ => l) (fun i => if i == 0 then l else r)},
      (saltedOnly m).offer (fun name => if name == source then l else r)
        (fun i => if i == 0 then l else r) joinNode = some v →
      v.val = joinRows .inner eq l r := by
  intro v h
  rw [offer_salted_fallback m l r hl] at h
  obtain ⟨rfl, _⟩ := Option.some.inj h
  exact saltedReplicatedJoin_eq (salt_positive (saltedOnly m) l).1 rowBucket eq l r

/-- The hot served table at `joinNode` for the fixture data is the hand-written salted table. -/
theorem offer_value :
    (saltedOnly hot).offer db (fun i => if i == 0 then leftData else rightData) joinNode =
      some ⟨expectedSalted4,
        (expectedJoin_correct.trans (rfl : expectedJoin = expectedSalted4)).symm⟩ := by
  unfold db
  rw [offer_salted_fallback hot leftData rightData (by decide +kernel)]
  simp only [Option.some.injEq, Subtype.mk.injEq]
  exact expectedSalted_value.2.2.1

/-! ## Optimizer selection and execution over the streamed multi-root plan -/

/-- All registered rule ids: disabling them forces the identity plan. -/
private def allIds : List String := standardRegistry.rules.map (·.id)

private def request (strategy : Strategy) (disabled : List String) : OptimizationRequest :=
  {plan := input, sources, strategy, disabled}

/-- For each strategy the optimized plan must keep the root vector (count, order and
duplicates), validate to the independent expected schemas, and — under ordinary execution and
under both hot and cold streamed execution — produce exactly the independent expected root
tables.  The schema contract must hold for the streamed backend, and the optimized cost may not
silently undercut the baseline objective. -/
private def checkAll (strategy : Strategy) (disabled : List String) : Bool := Id.run do
  let some out := opt.optimize (request strategy disabled) | return false
  return out.plan.roots == input.roots &&
    out.plan.graph.length == input.graph.length &&
    out.plan.validate sources == some expectedSchemas &&
    out.input.schemas == expectedSchemas &&
    out.execute db == expectedRoots &&
    out.execute db {stream := some hot} == expectedRoots &&
    out.execute db {stream := some cold} == expectedRoots &&
    out.cost ≤ (Optimizer.Candidate.initial opt (request strategy disabled) out.input).price

#guard checkAll .exact []
#guard checkAll (.bounded 1) []
#guard checkAll (.hep 1) []
#guard checkAll .exact allIds

/-- Disabled registry: nothing is rewritten, so the plan *is* the input plan — yet the streamed
execution still produces the independent expected root tables. -/
private def checkDisabled : Bool := Id.run do
  let some out := ({opt with registry := standardRegistry} :
      Optimizer).optimize (request .exact allIds) | return false
  return out.plan == input &&
    out.execute db {stream := some hot} == expectedRoots &&
    out.plan.validate sources == some expectedSchemas

#guard checkDisabled

/-- Streaming-only assertions: the hot configuration really salts (`salt = 4`), the cold control
really does not (`salt = 1`), and both served tables equal the independent join table. -/
private def checkStream : Bool := Id.run do
  let get : Nat → Table := fun i => if i == 0 then leftData else rightData
  let some h := (saltedOnly hot).offer db get joinNode | return false
  let some c := (saltedOnly cold).offer db get joinNode | return false
  return hot.salt leftData == 4 && cold.salt leftData == 1 &&
    h.val == expectedJoin && c.val == expectedJoin &&
    h.val == expectedSalted4 &&
    h.val == saltedReplicatedJoin 4 rowBucket eq leftData rightData

#guard checkStream

/- Guard: with all fast paths present, `offer` intercepts the inner join before the salted
branch, and the intercepted result still agrees with the independent join table. -/
#guard
  (hot.offer db (fun i => if i == 0 then leftData else rightData) joinNode).any
    (fun x => x.val == expectedJoin)

/-! ## Independent concrete regression (exact, hand-written expectations) -/

theorem regression :
    hot.salt leftData = 4 ∧ cold.salt leftData = 1 ∧
    saltedReplicatedJoin 4 rowBucket eq leftData rightData = [[1, 1], [2, 2], [1, 1], [1, 1]] ∧
    saltedReplicatedJoin 1 rowBucket eq leftData rightData = [[1, 1], [2, 2], [1, 1], [1, 1]] ∧
    saltedReplicatedJoin 2 rowBucket eq [[1], [1]] [[1], [2]] = [[1, 1], [1, 1]] ∧
    saltedReplicatedJoin 3 rowBucket eq [] rightData = [] ∧
    saltedReplicatedJoin 3 rowBucket eq leftData [] = [] ∧
    saltedReplicatedJoin 3 rowBucket eq [[1], [1], [1]] [[1]] = [[1, 1], [1, 1], [1, 1]] ∧
    saltedReplicatedJoin 2 (fun _ => 0) eq leftData rightData = [[1, 1], [2, 2], [1, 1], [1, 1]] ∧
    saltedReplicatedJoin 3 rowBucket eq [[.null]] [[.null]] = [] ∧
    saltedReplicatedJoin 3 rowBucket eq [[1], [1], [1]] [[1], [.null]] =
      [[1, 1], [1, 1], [1, 1]] := by
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (rw [saltedReplicatedJoin_eq (by decide +kernel)]; decide)

/-- The served-table regression at the `offer` boundary. -/
theorem regression_offer :
    (saltedOnly hot).offer db (fun i => if i == 0 then leftData else rightData) joinNode =
      some ⟨expectedSalted4,
        (expectedJoin_correct.trans (rfl : expectedJoin = expectedSalted4)).symm⟩ :=
  offer_value

/-! ## Coverage register -/

def evidence : Evidence :=
  ⟨"stream.skew-salted-join", ``saltedReplicatedJoin, ``maintenance_join_equiv,
   ``Maintenance.offer, ``regression,
   "Salted + replicated streaming inner join: the offer fallback serves \
    saltedReplicatedJoin (m.salt l) rowBucket over a 4-root plan with shared scans, repeated \
    root indices, NULL and duplicate rows; exact equality with the handwritten join table under \
    exact, bounded 1, hep 1 and fully-disabled strategies."⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.StreamSkewSaltedJoin
