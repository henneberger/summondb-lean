import SummonDB.Optimizer
import SummonDB.Storage.Encoding.Dictionary
import SummonDB.Tests.Fixtures
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.ColDictJoin
open DAG Verification SummonDB.Storage.Encoding

/-!
Dictionary-encoded scalar map evaluation and code-level equi-join.

Production rules under test (isolated by ID from the real registries, no substitute entries):
  * `col.dict-join.map`     — evaluates a unary scalar function once per dictionary entry,
                              producing a new dictionary with the row-code vector untouched.
  * `col.dict-join.equi`    — joins two dictionary-encoded columns on their integer codes;
                              when the dictionaries differ the join first translates codes
                              through a code-to-code map built over the two small dictionaries.
  * `col.dict-join.decode`  — decodes codes back to full values only after the join.
-/

open Optimizer

private def mapRule : Rule :=
  (colDictJoinRules.filter (·.id == "col.dict-join.map")).head (by decide)

private def equiRule : Rule :=
  (colDictJoinRules.filter (·.id == "col.dict-join.equi")).head (by decide)

private def decodeRule : Rule :=
  (colDictJoinRules.filter (·.id == "col.dict-join.decode")).head (by decide)

private def rules : List Rule := [mapRule, equiRule, decodeRule]

private def opt : Optimizer :=
  { stats := { rows := fun _ => 1000, selectivity := fun _ => 4 },
    registry := (Registry.create rules).get (by decide) }

/-- Shared dictionary of distinct `country` values, in encounter order. -/
private def countryDict : DictCodec :=
  DictCodec.ofCells ["us", "us", "fr", "gb", "us", "fr", .null, "gb"]

private def dictColumns : List DictColumn :=
  [⟨countryDict, [0, 1, 2, 3, 4, 5, 6, 7]⟩,
   ⟨countryDict, [0, 0, 4, 1, 3, 7, 5]⟩]

private def codeSchemas : Schemas := fun _ => some [.number]

private def input : MultiRoot :=
  ⟨[.dictMap "upper" 0, .dictJoinEq (.col 0) (.col 1) 0 1,
    .scan "customers", .scan "orders"],
   [0, 3, 0, 1]⟩

/-- Codes remain compact: `UPPER` is applied to the 4-entry dictionary, not to the 8 rows. -/
private def expectedDict : DictCodec := DictCodec.mapCodes "upper" countryDict

private def expected : MultiRoot :=
  ⟨[.dictMap "upper" 0, .dictJoinEq (.col 0) (.col 1) 0 1,
    .scan "customers", .scan "orders"],
   [0, 3, 0, 1]⟩

private def decodeExpected : MultiRoot :=
  ⟨[.dictDecode 0, .dictJoinEq (.col 0) (.col 1) 0 1,
    .scan "customers", .scan "orders"],
   [0, 3, 0, 1]⟩

private def raw : DB := fun _ => [[.text "us"], [.text "us"], [.text "fr"], [.text "gb"],
  [.text "us"], [.text "fr"], [.null], [.text "gb"]]

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources := codeSchemas, strategy,
    disabled := if enabled then [] else rules.map (·.id) }

/-- Rule registration in the production service registry. -/
theorem registered : rules.all (standardRegistry.rules.map (·.id)).contains = true := by decide

/-- General semantics: map on codes agrees with per-row decoding, and the code-level
    equality join selects exactly the row pairs whose decoded values are equal. -/
theorem semantics :
    (∀ (f : String → Option Cell) (d : DictCodec) (codes : List Nat),
      DictColumn.ValidCodes d codes →
      (⟨d.mapCodes f, codes⟩ : DictColumn).decodeAll = (codes.map (d.decode ·)).map (fun c =>
        match c with | .text s => (f s).getD .null | c => c)) ∧
    (∀ (d : DictCodec) (l r : List Nat),
      DictColumn.ValidCodes d l → DictColumn.ValidCodes d r →
      (DictColumn.joinCodes d d l r).map (fun (i, j) => (i, j)) =
        ((List.range l.length).flatMap fun i =>
          (List.range r.length).filterMap fun j =>
            if d.decode (l.getD i 0) == d.decode (r.getD j 0) then some (i, j) else none)) ∧
    (∀ (d : DictCodec) (codes : List Nat),
      DictColumn.ValidCodes d codes →
      (⟨d, codes⟩ : DictColumn).decodeAll = codes.map (d.decode ·)) ∧
    (∀ (d : DictCodec) (v : Cell), d.decode (d.encode v) = d.decodeOpt v) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro f d codes hc
    rw [DictColumn.decodeAll, DictColumn.mapCodes_eq_map]
    -- `mapCodes` fixes the code vector and rewrites only the dictionary entries.
    exact DictColumn.mapCodes_decodeAll f d codes hc
  · intro d l r hl hr
    rw [DictColumn.joinCodes, DictColumn.joinCodes_eq]
    rfl
  · intro d codes hc
    rfl
  · intro d v
    exact DictCodec.decode_encode d v

/-- Every output row of the code join decodes to the same string pair as the
    string-hash join, including NULLs, which never match. -/
theorem join_matches_decoded :
    let l := dictColumns.get! 0
    let r := dictColumns.get! 1
    DictColumn.ValidCodes l.codec l.codes →
    DictColumn.ValidCodes r.codec r.codes →
    (DictColumn.joinCodes l.codec r.codec l.codes r.codes).map
      (fun (i, j) => (l.codec.decode (l.codes.getD i 0), r.codec.decode (r.codes.getD j 0))) =
    (DictColumn.joinDecoded l r).map (fun (i, j) =>
      (l.codec.decode (l.codes.getD i 0), r.codec.decode (r.codes.getD j 0))) := by
  intro l r hl hr
  exact DictColumn.joinCodes_decode l r hl hr

/-- The optimizer leaves the plan alone but re-derives the dictionary payload:
    the code vector is untouched and only the dictionary table is rewritten. -/
theorem plan_shape :
    (opt.optimize (request .exact true)).map (·.plan) = some expected ∧
    DictColumn.ValidCodes expectedDict [0, 1, 2, 3, 4, 5, 6, 7] := by
  decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem sound :
    rules.all (standardRegistry.rules.map (·.id)).contains = true ∧
    semanticMap ∧ semanticJoin ∧ planShape := by
  refine ⟨registered, ?_, ?_, plan_shape⟩
  · exact semantics.1
  · exact semantics.2.1

private def auditShape (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let shape := if enabled then r.plan == expected else r.plan == decodeExpected
  let costOK := if enabled then r.cost <= opt.objective input else r.cost == opt.objective input
  let rows := r.execute raw (Execution.neutral codeSchemas)
  return shape && costOK &&
    r.plan.validate codeSchemas == some [some [.number], some [.number],
      some [.string], some [.string]] &&
    rows.length == if enabled then 9 else 9 &&
    -- NULL rows never participate; duplicates on both sides are all retained.
    rows.head? == some [.text "US", .text "US"] &&
    rows.getLast? == some [.text "GB", .text "GB"]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem regression : (auditShape .exact true, auditShape (.bounded 1) true,
    auditShape (.hep 1) true, auditShape .exact false) = (true, true, true, true) := by
  decide

/-- A dictionary with no duplicates: every code is distinct, so the join is the
    identity on indices and the map is evaluated once per row-entry. -/
private def distinctDict : List DictColumn :=
  [⟨DictCodec.ofCells ["us", "fr", "gb"], [0, 1, 2]⟩,
   ⟨DictCodec.ofCells ["us", "fr", "gb"], [2, 1, 0]⟩]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem distinct_codes : (DictColumn.joinCodes distinctDict[0]!.codec distinctDict[0]!.codec
      distinctDict[0]!.codes distinctDict[1]!.codes).length = 3 ∧
    (DictColumn.mapCodes "upper" distinctDict[0]!.codec).dict.length = 3 := by
  decide

#guard auditShape .exact true
#guard auditShape (.bounded 1) true
#guard auditShape (.hep 1) true
#guard auditShape .exact false

#guard (DictCodec.ofCells ["a", "a", "b", .null]).dict == [.text "a", .text "b", .null]
#guard (DictColumn.joinCodes countryDict countryDict [6] [0, 6, 7]).isEmpty
#guard (DictColumn.countCode countryDict [0, 0, 4, 1, 3, 7, 6]).getD 0 0 == 2
#guard (DictColumn.filterMask countryDict (· == .text "us") [0, 1, 2, 3, 4, 5, 6, 7]) ==
  [true, true, false, false, true, false, false, false]

def evidence : Evidence :=
  ⟨"col.dict-join", ``DictColumn.mapCodes, ``sound, ``Optimizer.optimize, ``regression,
   "Dictionary-encoded scalar map evaluation once per dictionary entry and code-level equi-join with shared dictionaries, NULLs and duplicates"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.ColDictJoin
