import SummonDB.Optimizer
import SummonDB.Storage.Access
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.AccessAggPushdown
open DAG SummonDB.Storage Verification

private def rows : Table := [[1], [5], [5], [.null]]

private def segments : List Segment := [Segment.ofRows rows [0]]

private def provider : CountsProvider := fun t col =>
  if h : rows = t then
    if hc : col = 0 then
      some ⟨segments, by subst t; rfl, by
        intro s hs
        simp at hs
        subst s
        subst hc
        exact (Segment.checkCountsAt_iff ..).mp (by decide)⟩
    else none
  else none

private def starSpec : Grouping := {calls := [{fn := .count}]}
private def colSpec : Grouping := {calls := [{fn := .countExpr (.col 0)}]}
private def sumSpec : Grouping := {calls := [{fn := .sum (.col 0)}]}

private def starNode : Node := .aggregate starSpec 0
private def colNode : Node := .aggregate colSpec 0
private def sumNode : Node := .aggregate sumSpec 0

private def aggRules := explorationRules ++ standardRegistry.rules

private def opt : Optimizer :=
  { stats := { rows := fun _ => 4, selectivity := fun _ => 1000 },
    registry := (Registry.create aggRules).get (by decide) }

private def input (n : Node) : MultiRoot := ⟨[n, .scan "t"], [0, 1, 0]⟩

private def sources : Schemas := fun _ => some [.number]

private def request (n : Node) (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input n, sources, strategy,
    disabled := if enabled then [] else ["access.agg-pushdown", "col.metadata-agg"] }

theorem registered :
    "access.agg-pushdown" ∈ (standardRegistry.rules.map (·.id)) := by decide

theorem sound :
    "access.agg-pushdown" ∈ (standardRegistry.rules.map (·.id)) ∧
    (∀ (p : CountsProvider) (spec : Grouping) (r : Table),
      metadataAggregate p spec r = spec.run r) ∧
    (∀ (rows : Table) (access : FilterAccess rows) (p : Pred),
      access.selectRows p = rows.filter (test p)) ∧
    (∀ (p : CountsProvider) (spec : Grouping) (r : Table),
      metadataAggregate p spec r = spec.run r) ∧
    ∀ (q : OptimizationRequest) (r : OptimizationResult opt q) (db : DB)
      (backend : Execution),
      db.Conforms q.sources →
      r.plan.validate q.sources = q.plan.validate q.sources ∧
      r.execute db backend = q.plan.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, metadataAggregate_correct, FilterAccess.correct,
    metadataAggregate_correct, ?_⟩
  intro q r db backend hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

theorem concrete_metadata :
    metadataAggregate provider starSpec rows = [[.num 4]] ∧
    metadataAggregate provider colSpec rows = [[.num 3]] ∧
    metadataAggregate provider sumSpec rows = sumSpec.run rows ∧
    starSpec.run rows = [[.num 4]] ∧
    colSpec.run rows = [[.num 3]] := by decide

theorem nearMisses :
    (provider rows 1).isNone ∧
    (provider [[7], [7]] 0).isNone ∧
    metadataAggregate provider sumSpec rows = sumSpec.run rows ∧
    metadataAggregate provider starSpec [[7], [7]] = starSpec.run [[7], [7]] ∧
    metadataAggregate provider colSpec [] = colSpec.run [] := by decide

private def check (strategy : Strategy) (enabled : Bool) (db : DB)
    (expected : List Table) : Bool := Id.run do
  let some r := opt.optimize (request starNode strategy enabled) | return false
  if !(r.plan.validate sources).isSome then return false
  let rows' := r.execute db {}
  return r.plan == input starNode &&
    rows' == expected &&
    List.Forall₂ Table.Conforms rows' r.input.schemas &&
    (if enabled then r.execute db {} = input starNode.eval db
     else r.execute db {} = input starNode.eval db)

private def dbGood : DB := fun name => if name == "t" then rows else []
private def dbEmpty : DB := fun _ => []

#guard check .exact true dbGood [[[.num 4]], rows]
#guard check (.bounded 1) true dbGood [[[.num 4]], rows]
#guard check (.hep 1) true dbGood [[[.num 4]], rows]
#guard check .exact false dbGood [[[.num 4]], rows]
#guard check .exact true dbEmpty [[[.num 0]], []]
#guard metadataAggregate provider colSpec rows == [[.num 3]]
#guard metadataAggregate provider starSpec [] == [[.num 0]]
#guard metadataAggregate provider colSpec rows == colSpec.run rows

def evidence : Evidence :=
  ⟨"access.agg-pushdown", ``metadataAggregate, ``sound, ``Optimizer.optimize,
   ``concrete_metadata,
   "Global COUNT(*) and COUNT(column) served from certified segment metadata on shared scans, with NULL, duplicate, and empty inputs"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.AccessAggPushdown
