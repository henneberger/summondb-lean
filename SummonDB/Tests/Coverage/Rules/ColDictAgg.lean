import SummonDB.Optimizer
import SummonDB.Tests.Fixtures
import SummonDB.Verification.Coverage
import SummonDB.Storage.Encoding.Dictionary
import SummonDB.Storage.Encoding.Shared

namespace SummonDB.Tests.Coverage.ColDictAgg
open DAG Verification Storage.Encoding

private def ruleId : String := "col.dict-agg"

private def rules := explorationRules.filter (·.id == ruleId)

private def opt : Optimizer :=
  { stats := { rows := fun _ => 64, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def dict : List (Option String) :=
  [some "north", some "south", none, some "north", some "south", some "south", none, some "east"]

private def column : DictColumn :=
  { entries := [some "north", some "south", none, some "east"],
    codes := [0, 1, 2, 0, 1, 1, 2, 3] }

private def codec : DictCodec := { entries := [some "north", some "south", none, some "east"] }

private def amounts : List Nat := [5, 7, 11, 5, 7, 7, 11, 13]

private def expectedGroups : List (Option String × Nat) :=
  [(some "north", 10), (some "south", 21), (none, 22), (some "east", 13)]

private def keySchema : Schema := [.scalar .text]
private def outSchema : Schema := [.scalar .text, .number]
private def sources : Schemas := fun name =>
  if name == "orders" then some [.scalar .text, .number] else none

private def input : MultiRoot :=
  ⟨[.scan "orders", .groupBy (.col 0) [.sum (.col 1)]], [0, 0]⟩

private def grouped : MultiRoot :=
  ⟨[.scan "orders.codes", .arrayAgg (.col 0) [.sum (.col 1)]], [0, 0]⟩

private def decoded : MultiRoot :=
  ⟨[.scan "orders.codes", .decodeKeys (.scan "orders.codes") (.col 0)], [0, 0]⟩

private def data : DB := fun _ => [[some "north", 5], [some "south", 7], [.null, 11]]

private def expected : Table := [[some "north", 5], [some "south", 7], [.null, 11]]

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else [ruleId] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : ruleId ∈ standardRegistry.rules.map (·.id) := by decide

theorem dict_conforms : column.ValidCodes := by decide

theorem codec_injective : codec.Injective := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem dict_semantics :
    column.ValidCodes ∧ codec.Injective ∧
    column.decodeAll = dict ∧
    column.countCode 0 = column.countCell (some "north") ∧
    column.countCode 1 = column.countCell (some "south") ∧
    column.keys_distinct = true ∧
    (byCode column).map (fun (c, cells) => (codec.decodeOpt c, cells.map (fun i => amounts.getD i 0))) =
      expectedGroups.map (fun (k, v) => (k, [v])) := by decide

theorem group_semantics :
    (byCode column).length = expectedGroups.length ∧
    ∀ c ∈ byCode column, c.1 < codec.entries.length ∧
      codec.decodeOpt c.1 = some (codec.entries.getD c.1 none) := by
  refine ⟨by decide, ?_⟩
  intro c hc
  have hvalid := dict_conforms
  exact ⟨column.ValidCodes.checkCodes_iff _ |>.mp hvalid c hc, codec.decodeOpt_eq_iff _ _ |>.mpr trivial⟩

theorem sound :
    ruleId ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB), (dictAgg.run m).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources = input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => dictAgg.preserves db m, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem substitution :
    dictAgg.match? (.groupBy (.col 0) [.sum (.col 1)]) (.scan "orders") =
      some [.scan "orders.codes", .arrayAgg (.col 0) [.sum (.col 1)]] ∧
    dictAgg.match? (.groupBy (.col 0) [.sum (.col 1)]) (.scan "other") = none ∧
    dictAgg.match? (.groupBy (.col 0) [.sum (.col 1)]) (.filter (.gt (.col 1) (.lit 0)) (.scan "orders")) = none ∧
    dictAgg.match? (.groupBy (.col 3) [.sum (.col 1)]) (.scan "orders") = none ∧
    dictAgg.match? (.groupBy (.col 0) [.count]) (.scan "orders") = none := by decide

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let shape := if enabled then r.plan == (⟨grouped, input.roots⟩ : MultiRoot) else r.plan == input
  let costOK := if enabled then r.cost < opt.objective input else r.cost == opt.objective input
  let decodeOK := if enabled then r.plan.roots.any (fun i => i == input.roots.head?) else true
  return shape && costOK && decodeOK && r.execute data == [expected, expected, expected] &&
    r.plan.validate (request strategy enabled).sources ==
      some [keySchema, outSchema, outSchema]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem regression :
    MultiRoot.step dictAgg input = ⟨grouped, input.roots⟩ ∧
    (MultiRoot.step dictAgg input).validate (request .exact true).sources =
      some [keySchema, outSchema, outSchema] ∧
    (MultiRoot.step decodeKeys grouped).validate (request .exact true).sources =
      some [outSchema, outSchema, outSchema] := by decide

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

#guard dict_conforms
#guard codec_injective
#guard column.decodeAll == dict
#guard column.countCode 2 == column.countCell none
#guard column.filterMask [0, 1, 2, 3, 4, 5, 6, 7].toArray == column.codes
#guard (byCode column).map Prod.fst == [0, 1, 2, 3]
#guard (column.mapCodes (fun c => if c == 3 then none else c.opt)).mapCodes_eq_map
#guard column.keys_distinct
#guard (column.ofCells dict).codes = column.codes
#guard Id.run do
  let some r := opt.optimize (request .exact true) | return false
  return r.plan == (⟨grouped, input.roots⟩ : MultiRoot) &&
    r.cost < opt.objective input &&
    r.execute data == [expected, expected, expected]

#guard Id.run do
  let some r := opt.optimize (request .exact false) | return false
  return r.plan == input && r.cost == opt.objective input

#guard (request .exact false).disabled == [ruleId]

def evidence : Evidence :=
  ⟨ruleId, ``dictAgg, ``sound, ``Optimizer.optimize, ``regression,
   "Group and aggregate on dense dictionary codes, decode once per surviving group, repeated scan roots, NULL and duplicate keys"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.ColDictAgg
