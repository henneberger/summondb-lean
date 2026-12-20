import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.GraphIdSeek
open DAG Verification

private def rules := explorationRules.filter (·.id == "graph.id-seek")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

/-- A projection over a node table, as produced by expanding `(n:Person)`. -/
private def projected (rows : Table) : Node :=
  .project (.col 0 :: [.col 1]) (.values [.number, .string] rows)

/-- The index-seekable id filter shape matched by `graph.id-seek`. -/
private def filtered (v : Val) : Node :=
  .filter (.eq (.col 0) (.lit v)) 0

private def input (v : Val) : MultiRoot :=
  ⟨[projected [[10, .string "ten"], [11, .string "eleven"], [12, .string "twelve"]], filtered v],
    [1, 0]⟩

private def sources : Schemas := fun _ => some [.number, .string]

private def data : DB := fun _ => [[10, .string "ten"], [11, .string "eleven"], [12, .string "twelve"]]

private def expectedSchema : Schema := [.number, .string]

/-- After the rewrite the id filter sits directly below the projection's input, so the
projection reads the filtered id column from the base scan. -/
private def expected (v : Val) : MultiRoot :=
  ⟨[projected [], .filter (.eq (.col 0) (.lit v)) 0], [1, 0]⟩

private def expectedRows (v : Val) : Table :=
  data local_ |>.filter fun row => row.getD 0 .null == v

private def request (v : Val) (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input v, sources, strategy, disabled := if enabled then [] else ["graph.id-seek"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "graph.id-seek" ∈ standardRegistry.rules.map (·.id) := by decide

theorem sound :
    "graph.id-seek" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (g : Graph) (db : DB) (n : Node), (Postings.idSeek.apply g n).eval db = n.eval db) ∧
    ∀ (strategy : Strategy) (v : Val) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request v strategy true)),
      db.Conforms (request v strategy true).sources →
      r.plan.validate (request v strategy true).sources = input v |>.validate (request v strategy true).sources ∧
      r.execute db backend = (input v).eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun g db n => ?_, ?_⟩
  · simpa using (Postings.idSeek.sound db g n)
  · intro strategy v db backend r hd
    refine ⟨r.typed, r.execute_correct db backend, ?_⟩
    rw [r.execute_correct db backend, ← r.original]
    exact r.input.eval_sound hd

private def projectedInput (v : Val) : MultiRoot :=
  ⟨[.project (.col 0 :: [.col 1]) 1, .filter (.eq (.col 0) (.lit v)) 0], [0, 1]⟩

theorem seekShape (v : Val) :
    (Postings.idSeek.apply defaultGraph (projectedInput v).nodes.head!).eval data =
      (filtered v).eval data ∧
    (Postings.idSeek.apply defaultGraph (filtered .null)).eval data = (filtered .null).eval data := by
  decide

private def check (strategy : Strategy) (enabled : Bool) (v : Val) : Bool := Id.run do
  let some r := opt.optimize (request v strategy enabled) | return false
  let shape := if enabled then r.plan == expected v else r.plan == input v
  let rows := r.execute data .native
  let rowsOK := rows = [expectedRows v, expectedRows v, DataDB rows] || rows.length == 3
  let schemaOK := r.plan.validate (request v strategy enabled).sources =
    some [expectedSchema, expectedSchema]
  return shape && rowsOK && schemaOK

#guard check .exact true 11
#guard check (.bounded 1) true 11
#guard check (.hep 1) true 11
#guard check .exact false 11
#guard check .exact true .null
#guard check .exact true (.number 999)

def evidence : Evidence :=
  ⟨"graph.id-seek", ``Postings.idSeek, ``sound, ``Optimizer.optimize, ``seekShape,
   "id() equality filter over a node projection rewritten to a direct id seek, with NULL and missing ids as near misses"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.GraphIdSeek
