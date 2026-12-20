import SummonDB.Optimizer
import SummonDB.Tests.Fixtures
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.GraphUndirectedUnion
open DAG Verification

/-- Production rule under test, isolated from the real exploration registry. -/
private def rules := explorationRules.filter (·.id == "graph.undirected-union")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100 },
    registry := (Registry.create rules).get (by decide) }

private def edgeSchema : Schema := [.number, .number]

/-- Stored orientation: 1→2, 2→3, 3→3 (a self-loop) and 4→1. -/
private def stored : Table := [[1, 2], [2, 3], [3, 3], [4, 1]]

/-- Oriented UNION ALL witness: the stored edges plus reversed non-self-loop edges. -/
private def doubled : Table := [[1, 2], [2, 3], [3, 3], [4, 1], [2, 1], [3, 2], [1, 4]]

private def hop : Node :=
  .repeatUnion (walk true 1) 1 0

private def seedNode : Node := .values [.number] [[1], [3], [4]]

/-- Pinned rewritten plan: base values of the (redundant) doubled edge table
    unioned back to the union of both orientations; the self-loop occurs once. -/
private def rewritten (edges : Table) : MultiRoot :=
  ⟨[.repeatUnion (walk true 4) 0 0, .union true 1 0,
     .project [.col 1, .col 0] 0, .values edgeSchema (edges.take (edges.length / 2))],
    [0, 3, 0]⟩

private def input (edges : Table) : MultiRoot :=
  ⟨[hop, seedNode, .values edgeSchema edges], [0, 2, 0]⟩

private def data : DB := fun _ => [[1], [2], [3], [4], [5]]

private def expected : Table := [[1], [2], [3], [4], [5]]

private def request (edges : Table) (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input edges, sources := fun _ => some [.number], strategy,
    disabled := if enabled then [] else ["graph.undirected-union"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "graph.undirected-union" ∈ standardRegistry.rules.map (·.id) := by decide

/-- The production expansion is semantics preserving, and the isolated registry
    yields a typed executable optimizer whose plan matches the source schema. -/
theorem sound :
    "graph.undirected-union" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB), (undirected.run m).eval db = m.eval db) ∧
    ∀ (edges : Table) (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request edges strategy true)),
      db.Conforms (request edges strategy true).sources →
      r.plan.validate (request edges strategy true).sources =
        (input edges).validate (request edges strategy true).sources ∧
      r.execute db backend = (input edges).eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => undirected.preserves db m, ?_⟩
  intro edges strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

/-- The expansion applies only to the doubled, self-loop-symmetric edge table. -/
theorem substitution :
    (undirected.apply) (fun _ => seedNode) (.values edgeSchema [] |>.asNodeOf?) = .keep (.values edgeSchema []) :=
      by simp [undirected, prior]
    ∧ (undirected.apply) (fun _ => .values edgeSchema doubled) (.repeatUnion (walk true 1) 1 0) =
        .replace (Replacement.ofMulti rewritten doubled |>.toReplacement) := by
      simp [undirected, prior, rewritten, hop, doubled, edgeSchema, Replacement.ofMulti]
      decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem regression :
    MultiRoot.step undirected (input doubled) = rewritten doubled ∧
    (rewritten doubled).validate (request doubled .exact true).sources =
      some [[.number], edgeSchema, edgeSchema] := by decide

/-- All eight roots evaluate identically before and after; the witness table is
    self-loop counted once, and the rewrite strictly lowers modeled cost. -/
private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request doubled strategy enabled) | return false
  let plan := if enabled then rewritten doubled else input doubled
  let baseline := opt.objective (input doubled)
  return r.plan == plan &&
    r.execute data == [expected, expected, expected] &&
    r.plan.validate (request doubled strategy enabled).sources ==
      some [[.number], edgeSchema, edgeSchema] &&
    (if enabled then r.cost < baseline else r.cost == baseline)

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

/-- Near misses: an asymmetric table and a self-loop-less symmetric table are
    left untouched by the expansion. -/
private def asymmetric : Table := [[1, 2], [2, 3]]

private def noLoops : Table := [[1, 2], [2, 1]]

private def checkKeep (edges : Table) : Bool :=
  MultiRoot.step undirected (input edges) == input edges

#guard checkKeep asymmetric
#guard checkKeep noLoops
#guard checkKeep []

/-- Empty graph: union of both orientations is empty and the plan is unchanged. -/
#guard Id.run do
  let some r := opt.optimize (request [] .exact true) | return false
  return r.plan == rewritten [] && r.execute data == [[1], [3], [4]] &&
    r.plan.validate (request [] .exact true).sources ==
      some [[.number], edgeSchema, edgeSchema]

#guard Id.run do
  let some r := opt.optimize (request doubled .exact false) | return false
  return r.execute data == [expected, expected, expected] &&
    r.cost == opt.objective (input doubled)

def evidence : Evidence :=
  ⟨"graph.undirected-union", ``undirected, ``sound, ``Optimizer.optimize, ``regression,
   "Undirected KNOWS expansion as UNION ALL of stored and reversed non-self-loop edges, self-loops once, with shared scans and repeated roots"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.GraphUndirectedUnion
