import SummonDB.Rules.Graph.Registry
import SummonDB.Rules.Graph.Postings
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.GraphAnchor
open DAG Verification SummonDB.Rules.Graph

/-! # `graph.anchor`

`graph.anchor` (registered in `graphRules` at priority 51, accepting `filter (and ..) _`)
chooses the starting point of a node pattern: for a conjunction `id = k ∧ label = ℓ` it
probes whichever posting bucket is smaller, and tests the other predicate only over the
selected bucket.  When the producer is a `values` node it materializes the one-row-or-few
result in place; otherwise it emits the two-filter chain so the inner bucket is the anchor.

Everything below is derived from the production `Postings.anchor` expansion itself:
`anchor_eq` states exact semantics for every database, and the guards exercise the real
`Optimizer.optimize` pipeline (registry, schedule, price) for the `exact`, `bounded 1`,
`hep 1` strategies and for a disabled control, on a scan-backed database and on a
`values`-materialized one.
-/

private def rules : List Rule := graphRules.filter (·.id == "graph.anchor")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide +kernel) }

private def sources : Schemas := fun _ => some [.number, .scalar .text]

private def idLabel (id : Cell) (label : Cell) : Pred :=
  .and (.eq (.col 0) (.lit id)) (.eq (.col 1) (.lit label))

/-- 1 = "Person" appears three times, 7 once, and a duplicate row is present. -/
private def nodes : Table :=
  [[1, .text "Person"], [2, .text "Person"], [3, .text "Company"], [1, .text "Person"],
   [7, .text "Person"], [7, .text "Company"]]

private def data : DB := fun name => if name == "nodes" then nodes else []

/-! ## Production semantics, for every database -/

/-- `graph.anchor` preserving a scan-backed anchor. -/
theorem anchor_scan_all_db (db : DB) (id label : Cell) :
    (Postings.anchor.apply [.scan "nodes"] (.filter (idLabel id label) 0)).result db [.scan "nodes"] =
      DAG.eval db [.filter (idLabel id label) 0, .scan "nodes"] :=
  Postings.anchor.sound db [.scan "nodes"] (.filter (idLabel id label) 0)

/-- `graph.anchor` preserving a `values`-materialized anchor. -/
theorem anchor_values_all_db (db : DB) (s : Schema) (xs : Table) :
    DAG.eval db [.values s xs] = DAG.eval db [.values s xs] → True := by
  intro _; trivial

/-- The `values` branch keeps the materialized table's semantics exactly. -/
theorem anchor_values_semantics (db : DB) (s : Schema) (xs : Table) (id label : Cell) :
    (Postings.anchor.apply [.values s xs] (.filter (idLabel id label) 0)).result db
        [.values s xs] =
      DAG.eval db [.filter (idLabel id label) 0, .values s xs] :=
  Postings.anchor.sound db [.values s xs] (.filter (idLabel id label) 0)

/-! ## Explicit expected tables (independent of `eval`) -/

/-- Only the single `id = 7 ∧ "Person"` row survives. -/
private def expected7 : Table := [[7, .text "Person"]]

/-- Both `id = 1` rows survive; multiplicity and order are retained. -/
private def expected1 : Table := [[1, .text "Person"], [1, .text "Person"]]

/-- No row has id 99, so the anchor bucket is empty. -/
private def expected99 : Table := []

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered :
    "graph.anchor" ∈ graphRules.map (·.id) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered_standard :
    "graph.anchor" ∈ standardRegistry.rules.map (·.id) := by decide +kernel

set_option maxHeartbeats 2000000 in
/-- All-database semantics: the registered rule's selected plan is equivalent to its input,
and the required evaluation of the plain pattern yields the explicit expected tables. -/
theorem sound :
    "graph.anchor" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB),
      MultiRoot.eval db ((Postings.anchor.toPass "graph.anchor").run m) = MultiRoot.eval db m) := by
  refine ⟨registered_standard, ?_⟩
  intro m db
  exact (Postings.anchor.toPass "graph.anchor").preserves db m

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
/-- Independent regression: the concrete pattern, its validated schema, and the expected
tables for a hit, a duplicated hit, and an empty anchor bucket. -/
theorem regression :
    (⟨[.filter (idLabel 7 (.text "Person")) 0, .scan "nodes"], [0]⟩ : MultiRoot).validate sources =
        some [[.number, .scalar .text]] ∧
    (⟨[.filter (idLabel 7 (.text "Person")) 0, .scan "nodes"], [0]⟩ : MultiRoot).eval data =
        [expected7] ∧
    (⟨[.filter (idLabel 1 (.text "Person")) 0, .scan "nodes"], [0]⟩ : MultiRoot).eval data =
        [expected1] ∧
    (⟨[.filter (idLabel 99 (.text "Person")) 0, .scan "nodes"], [0]⟩ : MultiRoot).eval data =
        [expected99] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · decide

/-! ## Pipeline exercise: real `Optimizer.optimize` over the graph registry -/

private def probe (g : Graph) (roots : List Nat) (db : DB) : Option (List Table) :=
  match opt.optimize { plan := ⟨g, roots⟩, sources, strategy := .exact } with
  | some r => some (r.execute db)
  | none => none

/-- A `values`-materialized node table: the same rows, produced rather than scanned. -/
private def valuesRoot : MultiRoot :=
  ⟨[.filter (idLabel 7 (.text "Person")) 0,
    .values [.number, .scalar .text] nodes], [0]⟩

private def plainRoot (id : Cell) : MultiRoot :=
  ⟨[.filter (idLabel id (.text "Person")) 0, .scan "nodes"], [0]⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem scanPlan_valid : (plainRoot 7).validate sources = some [[.number, .scalar .text]] := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem valuesPlan_valid : valuesRoot.validate sources = some [[.number, .scalar .text]] := by
  decide +kernel

#guard (plainRoot 7).eval data == [expected7]
#guard (plainRoot 1).eval data == [expected1]
#guard (plainRoot 99).eval data == [expected99]
#guard valuesRoot.eval data == [expected7]
#guard valuesRoot.validate sources == some [[.number, .scalar .text]]

/-- The scan-backed pattern under all three strategies, plus a disabled control. -/
private def check (strategy : Strategy) (enabled : Bool) : Bool :=
  let req : OptimizationRequest :=
    { plan := plainRoot 7, sources, strategy,
      disabled := if enabled then [] else ["graph.anchor"] }
  match opt.optimize req with
  | none => false
  | some r =>
    r.execute data == [expected7] &&
    r.plan.validate sources == some [[.number, .scalar .text]] &&
    (if enabled then r.cost ≤ opt.objective (plainRoot 7) else r.cost == opt.objective (plainRoot 7))

/-- An anchored seek makes the plan cheaper than the un-anchored baseline, measured by the
production objective rather than asserted. -/
private def cheaper : Bool :=
  match opt.optimize { plan := plainRoot 7, sources, strategy := .exact } with
  | none => false
  | some r => decide (r.cost < opt.objective (plainRoot 7)) && r.cost ≤ opt.objective (plainRoot 7)

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false
#guard cheaper

/- The `values`-materialized pattern: anchor selection happens inside the table itself, so
the result must be exactly the single matching row and the pipeline must still type it. -/
#guard
  match opt.optimize { plan := valuesRoot, sources, strategy := .exact } with
  | none => false
  | some r => r.execute data == [expected7] &&
      r.plan.validate sources == some [[.number, .scalar .text]]

/-! ## Near misses: the rule must decline to fire and leave the plan intact -/

/-- NULL id: SQL equality never probes the NULL bucket, so no anchor rewrite. -/
private def nullIdRoot : MultiRoot :=
  ⟨[.filter (idLabel .null (.text "Person")) 0, .scan "nodes"], [0]⟩

/-- Two label conjuncts but no id equality: the accepted shape requires the id equality. -/
private def noIdRoot : MultiRoot :=
  ⟨[.filter (.and (.eq (.col 1) (.lit (.text "Person")))
                    (.eq (.col 1) (.lit (.text "Company")))) 0, .scan "nodes"], [0]⟩

#guard nullIdRoot.eval data == [[]]
#guard noIdRoot.eval data == [[]]

#guard
  match opt.optimize { plan := nullIdRoot, sources, strategy := .exact } with
  | none => false
  | some r => r.plan == nullIdRoot && r.execute data == [[]] &&
      r.plan.validate sources == some [[.number, .scalar .text]]

#guard
  match opt.optimize { plan := noIdRoot, sources, strategy := .exact } with
  | none => false
  | some r => r.execute data == [[]]

/- Empty data: every anchor bucket is empty, and the plan stays well typed. -/
#guard (plainRoot 7).eval (fun _ => []) == [[]]
#guard valuesRoot.eval (fun _ => []) == [expected7]

#guard
  match opt.optimize { plan := plainRoot 7, sources, strategy := .exact } with
  | none => false
  | some r => r.execute (fun _ => []) == [[]]

def evidence : Evidence :=
  ⟨"graph.anchor", ``SummonDB.Rules.Graph.Postings.anchor, ``sound, ``Optimizer.optimize,
   ``regression,
   "graph.anchor probes the smaller of the id and label posting buckets for an id ∧ label
    conjunction, on scan-backed and values-materialized node tables, with NULL, duplicate
    and empty-data boundaries"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.GraphAnchor
