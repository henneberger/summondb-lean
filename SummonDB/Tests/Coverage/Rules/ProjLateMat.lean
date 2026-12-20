import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.ProjLateMat
open DAG Verification

private def rules := projectionRules.filter (·.id == "proj.lift-above-sort")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def sources : Schemas := fun _ => some [.number, .number, .number]

private def wide : Schema := [.number, .string]

private def data : DB := fun _ =>
  [[4, 2, .string "d"], [1, 8, .string "a"], [3, 5, .string "c"],
   [2, 3, .string "b"], [1, 8, .string "a"], [.null, 1, .string "e"]]

/-- Project a sort: keeps only the sort key and one payload-style expression. -/
private def es : List Expr := [.col 0, .col 2]

private def keys : List SortKey := [{ col := 0 }, { col := 1 }]

/-- Sort descending on the first two columns, skip one row, keep three. -/
private def input : MultiRoot :=
  ⟨[.sort keys 1 (some 3) 0, .project es 0, .scan "rows"], [0, 1, 0]⟩

/-- The lifted form: project first so the sort keys are remapped through the projection. -/
private def lifted : MultiRoot :=
  ⟨[.project es 0, .sort [{ col := 0 }, { col := 1 }] 1 (some 3) 0, .scan "rows"], [0, 2, 0]⟩

private def expectedRows : Table :=
  [[3, .string "c"], [4, .string "d"], [1, .string "a"]]

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else ["proj.lift-above-sort"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem registered : "proj.lift-above-sort" ∈ standardRegistry.rules.map (·.id) := by decide

/-- Late materialization semantics: the projection evaluated after the slice produces
exactly the same rows as evaluating it before the slice. -/
theorem sound :
    "proj.lift-above-sort" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB),
      (liftProjectAboveSortExpansion.apply m m.roots.head!).exec db = m.eval db) ∧
    (∀ (es : List Expr) (keys : List SortKey) (ks : List SortKey) (o f : Nat) (t : Table),
      ProjectionLaws.remapSortKeys es keys = some ks →
      (limitRows f ((orderRows ks t).drop o)).map (project es) =
        limitRows f ((orderRows keys (t.map (project es))).drop o)) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources =
          input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, ?_, ?_, ?_⟩
  · intro m db
    exact liftProjectAboveSortExpansion.sound db m.roots head!_eq_getElem m 0
  · intro es keys ks o f t hremap
    exact ProjectionLaws.project_sortSlice_comm es keys ks hremap o f t
  · intro strategy db backend r hd
    refine ⟨r.typed, r.execute_correct db backend, ?_⟩
    rw [r.execute_correct db backend, ← r.original]
    exact r.input.eval_sound hd

/-- Near miss: sorting on a column that the projection drops cannot be remapped, so the
rule must refuse to fire. -/
private def nearMiss : MultiRoot :=
  ⟨[.sort [{ col := 1 }] 0 (some 5) 0, .project [.col 0] 0, .scan "rows"], [0, 1, 0]⟩

/-- Two projection columns keep every sort key, so remapping succeeds. -/
private def remapOK : Bool :=
  (ProjectionLaws.remapSortKeys es keys).isSome

private def remapBad : Bool :=
  (ProjectionLaws.remapSortKeys [.col 0] [{ col := 1 }]).isNone

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem subclass :
    remapOK = true ∧ remapBad ∧
    (ProjectionLaws.remapSortKeys es keys = some [{ col := 0 }, { col := 1 }]) := by decide

#guard remapOK
#guard remapBad

/-- The pinned rewrite shape: sort over a project becomes project over a sort with
the keys remapped through the projection. -/
private def stepOK : Bool :=
  match liftProjectAboveSortExpansion.apply input input.roots.head! with
  | .keep n =>
      n == (⟨[.project es 0, .sort [{ col := 0 }, { col := 1 }] 1 (some 3) 0, .scan "rows"],
             [0, 2, 0]⟩ : MultiRoot)
  | _ => false

private def stepMiss : Bool :=
  match liftProjectAboveSortExpansion.apply nearMiss nearMiss.roots.head! with
  | .keep n => n == nearMiss || match n with
      | .sort [{ col := 1 }] 0 (some 5) 0 => true
      | _ => false
  | _ => false

/-- The refused near miss leaves the sort untouched (still sorting on a dropped column). -/
private def nearMissUntouched : Bool :=
  (liftProjectAboveSortExpansion.apply nearMiss nearMiss.roots.head!).keep == nearMiss

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem regression : stepOK ∧ nearMissUntouched ∧
    (liftProjectAboveSortExpansion.apply input input.roots.head!).keep.validate sources =
      some [wide, wide, wide] ∧
    (liftProjectAboveSortExpansion.apply input input.roots.head!).keep.eval data =
      [expectedRows, expectedRows, data "rows"] := by decide

/-- Every strategy must accept the transformation; the disabled control must not. -/
private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let shape := r.plan == lifted
  let costOK := r.cost < opt.objective input
  let rows := r.execute data
  let rowsOK := rows == [expectedRows, expectedRows, data "rows"]
  let schemas := r.plan.validate sources == some [wide, wide, wide]
  return shape && costOK && rowsOK && schemas

private def checkDisabled (strategy : Strategy) : Bool := Id.run do
  let some r := opt.optimize (request strategy false) | return false
  return r.plan == input && r.cost == opt.objective input &&
    r.execute data == [expectedRows, expectedRows, data "rows"] &&
    r.plan.validate sources == some [wide, wide, wide]

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard checkDisabled .exact
#guard checkDisabled (.bounded 1)
#guard checkDisabled (.hep 1)

/-- Empty and duplicate-only inputs: the late-materialized plan keeps every duplicate and
preserves the empty result. -/
private def emptyData : DB := fun _ => []

private def dupData : DB := fun _ => [[1, 2, .string "x"], [1, 2, .string "x"], [0, 9, .string "y"]]

private def dupExpected : Table := [[1, .string "x"], [1, .string "x"]]

set_option maxHeartbeats 2000000 in
private def edgeCases : Bool := Id.run do
  let some rE := opt.optimize (request .exact true) | return false
  let some rD := opt.optimize (request .exact true) | return false
  return rE.execute emptyData == [[], [], []] &&
    rD.execute dupData == [dupExpected, dupExpected, dupData "rows"]

#guard edgeCases

def evidence : Evidence :=
  ⟨"proj.late-mat", ``liftProjectAboveSortRule, ``sound, ``Optimizer.optimize, ``regression,
   "Sort-slice over a projection lifted above the sort with remapped keys; near miss on dropped sort key; repeated scan root; NULL, duplicate and empty rows"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.ProjLateMat
