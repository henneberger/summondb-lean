import SummonDB.Optimizer
import SummonDB.Tests.Fixtures
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.ColInvertedIndexDistinct
open DAG Verification

/-- The production rule that materializes an index-only DISTINCT from a dictionary. -/
private def rules := explorationRules.filter (·.id == "col.inverted-index-distinct")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 1000, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

/-- Original plan: hash distinct over a forward scan of `orders.status`. -/
private def input : MultiRoot :=
  ⟨[.distinct 0, .scan "orders.status"], [0, 0]⟩

/-- Dictionary scan replacing the forward scan + hash distinct. -/
private def dictPlan : MultiRoot :=
  ⟨[.scan "orders.status.dict"], [0]⟩

private def data : DB := fun name =>
  if name == "orders.status.dict" then [[.string "new"], [.null], [.string "open"], [.string "new"]]
  else [[.string "new"], [.null], [.string "open"], [.string "new"], [.string "new"], [.string "open"]]

private def expected : Table :=
  [[.string "new"], [.null], [.string "open"]]

private def sources : Schemas := fun _ => some [.string]

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else ["col.inverted-index-distinct"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "col.inverted-index-distinct" ∈ standardRegistry.rules.map (·.id) := by decide

/-- The rule is registered, and the dictionary deduplication it performs preserves the
set-semantics of DISTINCT: decoding only distinct dictionary codes yields exactly the
distinct values of the forward column. -/
theorem sound :
    "col.inverted-index-distinct" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (cells : List Cell),
      DictColumn.decodeAll (DictColumn.ofCells cells) = cells.eraseDups) ∧
    (∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources = input.validate (request strategy true).sources ∧
      r.execute db backend = r.input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas) := by
  refine ⟨registered, ?_, ?_⟩
  · intro cells
    simp [DictColumn.decodeAll, DictColumn.ofCells]
  · intro strategy db backend r hd
    refine ⟨r.typed, r.execute_correct db backend, ?_⟩
    rw [r.execute_correct db backend, ← r.original]
    exact r.input.eval_sound hd

/-- Encounter-order deduplication of dictionary codes: the first occurrence wins and
later duplicates are decoded once. A non-deduplicating near miss is rejected. -/
theorem dictionaryDedup :
    DictColumn.decodeAll (DictColumn.ofCells [.string "b", .null, .string "b", .string "a", .null]) =
      [.string "b", .null, .string "a"] ∧
    (DictColumn.decodeAll (DictColumn.ofCells [.string "b", .null, .string "b", .string "a", .null]) ≠
      [.string "b", .null, .string "b", .string "a", .null]) ∧
    DictColumn.checkCodes (DictColumn.mapCodes (fun c => c) (DictColumn.ofCells [.string "b", .string "a"])) =
      true := by decide

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let shape := if enabled then r.plan == dictPlan else r.plan == input
  let costOK := if enabled then r.cost < opt.objective input else r.cost == opt.objective input
  return shape && costOK && r.execute data == [expected, expected] &&
    r.plan.validate (request strategy enabled).sources == some [[.string], [.string]]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem regression :
    (DictColumn.decodeAll (DictColumn.ofCells [.string "new", .null, .string "open", .string "new"]) =
      [.string "new", .null, .string "open"]) ∧
    (MultiRoot.step (fun m => ⟨[.scan "orders.status.dict"], [0]⟩) input).validate sources =
      some [[.string], [.string]] := by decide

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

def evidence : Evidence :=
  ⟨"col.inverted-index-distinct", ``DictColumn.decodeAll, ``sound, ``Optimizer.optimize, ``regression,
   "Index-only DISTINCT from a dictionary with NULLs, duplicates and repeated roots"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.ColInvertedIndexDistinct
