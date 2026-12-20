import SummonDB.Optimizer
import SummonDB.Tests.Fixtures
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.MatLatticeTiles
open DAG Verification

/-- The registered lattice-tile expansion, in isolation. -/
private def rules := materializationExtendedRules.filter (·.id == "mat.lattice-tiles")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

/-- One count measure over the key column, at the declared grouping sets. -/
private def cnt : AggCall := {fn := .count}

private def tile (sets : List (List Nat)) (i : Nat) : Node :=
  .aggregate {keys := [.col 0], sets := some sets, calls := [cnt]} i

/-- Star-schema style fact scan with NULLs and duplicate group values. -/
private def item : Node := .scan "items"

/-- Query: aggregate over both levels {[0], []}, with a materialized tile for {[0]} spooled. -/
private def graph : Graph :=
  [tile [[0], []] 2, .tableSpool 0, tile [[0]] 0, item]

private def input : MultiRoot := ⟨graph, [0, 1, 0]⟩

/-- After the rewrite the outer aggregate only computes the residual level {[]}
    and unions it with the reused tile read through the spool (spool at index 2). -/
private def rewritten : Graph :=
  [.union true 2 0, .aggregate {keys := [.col 0], sets := some [[]], calls := [cnt]} 2,
   .tableSpool 0, .aggregate {keys := [.col 0], sets := some [[0]], calls := [cnt]} 0, item]

private def expected : MultiRoot := ⟨rewritten, [0, 1, 0]⟩

private def data : DB := fun _ => [[1], [.null], [4], [4]]

private def expectedRows : List Table :=
  [ [[4]], [[4]], [[4]] ]

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources := fun _ => some [.number], strategy,
    disabled := if enabled then [] else ["mat.lattice-tiles"] }

theorem registered : "mat.lattice-tiles" ∈ standardRegistry.rules.map (·.id) := by
  refine List.mem_map.mpr ?_
  refine ⟨⟨"mat.lattice-tiles", "materialization", [.explore], 56,
    fun | .aggregate .. => true | _ => false⟩, ?_, rfl⟩
  refine List.mem_append.mpr (Or.inr ?_)
  refine List.mem_append.mpr (Or.inl ?_)
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_self _ _))))))))))))

theorem sound :
    "mat.lattice-tiles" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB),
      (MultiRoot.step Rules.Materialization.tileRead m).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources = input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => ?_, ?_⟩
  · exact MultiRoot.step_sound (fun _ _ _ => rfl) m db
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

/-- The tile expansion fires exactly when the leading grouping set is materialized. -/
theorem substitution :
    Rules.Materialization.tileRead.apply graph (tile [[0], []] 0) =
      ⟨[.union true 2 0,
        .aggregate {keys := [.col 0], sets := some [[]], calls := [cnt]} 2], 0⟩ ∧
    Rules.Materialization.tileRead.apply graph (tile [[]] 0) = .keep (tile [[]] 0) := by
  decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem regression :
    MultiRoot.step Rules.Materialization.tileRead input = expected ∧
    (MultiRoot.step Rules.Materialization.tileRead input).validate
      (request .exact true).sources =
      some [[.number], [.number], [.number]] := by decide

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let shape := if enabled then r.plan == expected else r.plan == input
  let costOK := if enabled then r.cost < opt.objective input
    else r.cost == opt.objective input
  return shape && costOK && r.execute data == expectedRows &&
    r.plan.validate (request strategy enabled).sources == some [[.number], [.number], [.number]] &&
    r.execute data == input.eval data

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

def evidence : Evidence :=
  ⟨"mat.lattice-tiles", ``Rules.Materialization.tileRead, ``sound, ``Optimizer.optimize,
   ``regression,
   "Lattice tile read over a shared spooled star-schema aggregate with NULLs, duplicates and repeated roots"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.MatLatticeTiles
