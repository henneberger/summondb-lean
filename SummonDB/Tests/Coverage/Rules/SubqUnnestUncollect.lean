import SummonDB.Optimizer
import SummonDB.Rules.Decorrelation.Unnest
import SummonDB.Tests.Fixtures
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.SubqUnnestUncollect
open DAG Verification

/-!
# Coverage for `subq.unnest-uncollect`

Production rewrite (`SummonDB/Rules/Decorrelation/Unnest.lean`): a correlated lateral
`UNNEST` — an `.uncollect c ord` whose input is a `.correlate .inner (.const true) none i j`
node, where `i` is a certified single-row (`isExactOneRow`) source of width `w ≤ c` — is
decorrelated into `.uncollect (c - w) ord j` (a generalized `UNNEST` over the inner collection,
with the outer row's `w` columns already embedded as a passthrough prefix).

`prior g k` reports an *older* node as a `Node.shift`-embedded node (all refs incremented), so a
`.uncollect c ord (k+1)` matches `prior g k = .correlate ..`.

The registry schedules the rule in `[.normalize, .cleanup]`. The graphs below use only
`.correlate`/`.uncollect`/`.scan`/`.values`/`.project`, and the `.project` nodes avoid
duplicating a multi-node expression, so no other rule in the registry can change them.
-/

private def rules := standardRegistry.rules.filter (·.id == "subq.unnest-uncollect")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def sources : Schemas := fun
  | "parents" => some [.scalar .number, .array .number]
  | "side" => some [.scalar .number]
  | "collections" => some [.array .number]
  | _ => none

/-! ## Concrete graphs -/

/-- Baseline with a singleton `side` (width 1) as the correlated driver at index 0 and the
outer `parents` relation at index 1 (width 2): `unnest 2` reads the parent array column. -/
private def baseGraph (c : Nat) (ord : Bool) : Graph :=
  [.uncollect c ord 2, .correlate .inner (.const true) none 0 1, .scan "side", .scan "parents"]

private def input (c : Nat) (ord : Bool) : MultiRoot := ⟨baseGraph c ord, [0, 2, 0]⟩

/-- Rewritten: generalized `UNNEST` over the inner collection with the outer row's single
passthrough column at the front, so the column index drops by the passthrough width. -/
private def rewGraph (c : Nat) (ord : Bool) : Graph :=
  [.uncollect (c - 1) ord 1, .scan "side", .scan "parents"]

private def expected (c : Nat) (ord : Bool) : MultiRoot := ⟨rewGraph c ord, [1, 2, 1]⟩

/-- The same collection, but the singleton driver is a `.project` of a one-row `.scan`. -/
private def projGraph (c : Nat) (ord : Bool) : Graph :=
  [.uncollect c ord 3, .correlate .inner (.const true) none 0 2, .scan "collections",
   .project [.col 0] 1, .scan "side"]

private def projInput (c : Nat) (ord : Bool) : MultiRoot := ⟨projGraph c ord, [0, 2, 0]⟩

private def projExpected (c : Nat) (ord : Bool) : MultiRoot :=
  ⟨[.uncollect (c - 1) ord 1, .scan "collections", .project [.col 0] 1, .scan "side"], [1, 2, 1]⟩

/-- Singleton driver is a one-row `.values` relation (width 1). -/
private def valGraph (c : Nat) (ord : Bool) : Graph :=
  [.uncollect c ord 2, .correlate .inner (.const true) none 0 1,
   .values [.scalar .number] [[.num 8]], .scan "parents"]

private def valInput (c : Nat) (ord : Bool) : MultiRoot := ⟨valGraph c ord, [0, 2, 0]⟩

private def valExpected (c : Nat) (ord : Bool) : MultiRoot :=
  ⟨[.uncollect (c - 1) ord 1, .values [.scalar .number] [[.num 8]], .scan "parents"], [1, 2, 1]⟩

/-- Two consumers of one shared singleton driver on a shared outer scan: both uncollects fire
(`3 - 1 = 2` and `5 - 1 = 4`), and the rewritten nodes both read the single outer `.scan`. -/
private def pairGraph : Graph :=
  [.uncollect 3 false 4, .uncollect 5 false 4, .correlate .inner (.const true) none 0 3,
   .scan "side", .values [.scalar .number] [[.num 2]]]

private def pairInput : MultiRoot := ⟨pairGraph, [0, 1, 4, 0]⟩

private def pairExpected : MultiRoot :=
  ⟨[.uncollect 2 false 3, .uncollect 4 false 3, .scan "side",
    .values [.scalar .number] [[.num 2]]], [1, 2, 4, 1]⟩

/-- Boundary negative for `w ≤ c`: the single-row driver `side` has width 1, but the uncollect's
column bound is 0 (`1 ≤ 0` is false), so the rewrite must decline. -/
private def boundNegGraph : Graph :=
  [.uncollect 0 false 4, .correlate .inner (.const true) none 0 1, .scan "side", .scan "parents"]

private def boundNegInput : MultiRoot := ⟨boundNegGraph, [0, 2, 0]⟩

/-- Boundary negative for `isExactOneRow`: the `.values` driver has two rows, so the
single-row identity test fails and the rewrite must decline. -/
private def notSingletonGraph : Graph :=
  [.uncollect 2 false 3, .correlate .inner (.const true) none 0 2,
   .values [.scalar .number] [[.num 1], [.num 2]], .scan "parents"]

private def notSingletonInput : MultiRoot := ⟨notSingletonGraph, [0, 3, 0]⟩

/-- Boundary negative for the correlate predicate: `.unknown` is not `.const true`. -/
private def unknownPredGraph : Graph :=
  [.uncollect 2 false 2, .correlate .inner .unknown none 0 1, .scan "side", .scan "parents"]

private def unknownPredInput : MultiRoot := ⟨unknownPredGraph, [0, 2, 0]⟩

/-- Boundary negative for the correlate kind: an anti correlate is not the inner-correlate form. -/
private def kindNegGraph : Graph :=
  [.uncollect 2 false 2, .correlate .anti (.const true) none 0 1, .scan "side", .scan "parents"]

private def kindNegInput : MultiRoot := ⟨kindNegGraph, [0, 2, 0]⟩

/-- Boundary negative for the driver relation: a two-row `.scan` is not exact-one-row. -/
private def scanNotSingletonGraph : Graph :=
  [.uncollect 2 false 2, .correlate .inner (.const true) none 0 1, .scan "parents", .scan "side"]

private def scanNotSingletonInput : MultiRoot := ⟨scanNotSingletonGraph, [0, 2, 0]⟩

/-! ## Independent, hand-computed tables -/

private def parents : Table :=
  [[1, .array [.num 10, .num 20]], [2, .array []], [3, .null],
   [4, .array [.num 40, .num 40]], [5, .array [.num 50]]]

private def sideRows : Table := [[9]]

/-- `side ++ parents` rows, in the order the `.correlate .inner (.const true)` emits them. -/
private def joined : Table := sideRows.flatMap fun s => parents.map fun p => s ++ p

private def expFirst (ord : Bool) : Table := joined.flatMap (unnest 2 ord)

private def expRows (ord : Bool) : List Table := [expFirst ord, joined, expFirst ord]

/-- Hand-computed `expFirst false` for `parents` with a one-row `side`: rows with an empty
array or NULL contribute nothing, duplicate array entries are preserved, and the array entries
of `parents` are column 2 of the joined row. -/
private def expFirstFalse : Table :=
  [[.num 10], [.num 20], [.num 40], [.num 40], [.num 50]]

private def expFirstTrue : Table :=
  [[.num 10, .num 1], [.num 20, .num 2], [.num 40, .num 1], [.num 40, .num 2], [.num 50, .num 1]]

private def data (parents' : Table) : DB := fun
  | "parents" => parents'
  | "side" => sideRows
  | "collections" => [[.array [.num 7, .num 3], .array [.num 6, .num 6]]]
  | _ => []

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input 2 false, sources, strategy,
    disabled := if enabled then [] else ["subq.unnest-uncollect"] }

/-! ## Registration, soundness, and the concrete regression -/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
theorem registered : "subq.unnest-uncollect" ∈ standardRegistry.rules.map (·.id) := by decide

set_option maxHeartbeats 8000000 in
theorem sound :
    "subq.unnest-uncollect" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB),
      (uncollectCorrelate.toPass "subq.unnest-uncollect").run m |>.eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources =
        (input 2 false).validate (request strategy true).sources ∧
      r.execute db backend = (input 2 false).eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, ?_, ?_⟩
  · intro m db
    exact (uncollectCorrelate.toPass "subq.unnest-uncollect").preserves db m
  · intro strategy db backend r hd
    refine ⟨r.typed, r.execute_correct db backend, ?_⟩
    rw [r.execute_correct db backend, ← r.original]
    exact r.input.eval_sound hd

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem regression :
    MultiRoot.step (uncollectCorrelate.toPass "subq.unnest-uncollect") (input 2 false) =
      expected 2 false ∧
    (MultiRoot.step (uncollectCorrelate.toPass "subq.unnest-uncollect") (input 2 false)).validate
        sources =
      some [[.scalar .number], [.scalar .number, .array .number], [.scalar .number]] := by
  decide

/-! ## Optimizer selection, execution, and near-miss controls -/

private def outSchema : List Schema :=
  [[.scalar .number], [.scalar .number, .array .number], [.scalar .number]]

private def checkSel (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let plan := if enabled then expected 2 false else input 2 false
  return r.plan == plan &&
    r.plan.validate sources == some outSchema &&
    (if enabled then r.cost < opt.objective (input 2 false)
     else r.cost == opt.objective (input 2 false))

private def checkRows : Bool := Id.run do
  let some r := opt.optimize (request .exact true) | return false
  return r.execute (data parents) == expRows false

private def checkEmpty : Bool := Id.run do
  let some r := opt.optimize (request .exact true) | return false
  return r.execute (data []) == [[], [], []] && r.plan == expected 2 false

private def checkNullOnly : Bool := Id.run do
  let some r := opt.optimize (request .exact true) | return false
  let parents' : Table := [[1, .array []], [2, .null]]
  return r.execute (data parents') ==
      [[], parents'.map fun p => [9] ++ p, []] &&
    r.plan == expected 2 false

/-- Two consumers of the same single-row driver: both uncollects fire, and the outer `.values`
row is consumed through both rewritten nodes. -/
private def checkPair : Bool := Id.run do
  let q : OptimizationRequest := { plan := pairInput, sources, strategy := .exact, disabled := [] }
  let some r := opt.optimize q | return false
  return r.plan == pairExpected &&
    r.plan.validate sources ==
      some [[.scalar .number], [.scalar .number, .scalar .number],
            [.scalar .number, .scalar .number], [.scalar .number]] &&
    r.cost < opt.objective pairInput

/-- Ordinality variant: `unnest` with ordinality appends the 1-based position. -/
private def checkOrd : Bool := Id.run do
  let q : OptimizationRequest := { plan := input 2 true, sources, strategy := .exact, disabled := [] }
  let some r := opt.optimize q | return false
  let exp1 : Table := joined.flatMap (unnest 2 true)
  return r.plan == expected 2 true &&
    r.execute (data parents) == [exp1, joined, exp1] &&
    r.cost < opt.objective (input 2 true)

/-- The `.project`-based single-row driver: width 1, same rewrite, same rows. -/
private def checkProj : Bool := Id.run do
  let q : OptimizationRequest := { plan := projInput 2 false, sources, strategy := .exact,
    disabled := [] }
  let some r := opt.optimize q | return false
  return r.plan == projExpected 2 false &&
    r.cost < opt.objective (projInput 2 false)

/-- The `.values` single-row driver: width 1, same rewrite. -/
private def checkVal : Bool := Id.run do
  let q : OptimizationRequest := { plan := valInput 2 false, sources, strategy := .exact,
    disabled := [] }
  let some r := opt.optimize q | return false
  return r.plan == valExpected 2 false &&
    r.cost < opt.objective (valInput 2 false)

private def checkDecline (g : MultiRoot) : Bool := Id.run do
  let q : OptimizationRequest := { plan := g, sources, strategy := .exact, disabled := [] }
  let some r := opt.optimize q | return false
  return r.plan == g && r.plan.validate sources == g.validate sources

#guard checkSel .exact true
#guard checkSel (.bounded 1) true
#guard checkSel (.hep 1) true
#guard checkSel .exact false
#guard checkRows
#guard checkEmpty
#guard checkNullOnly
#guard checkPair
#guard checkOrd
#guard checkProj
#guard checkVal
#guard checkDecline boundNegInput
#guard checkDecline notSingletonInput
#guard checkDecline unknownPredInput
#guard checkDecline kindNegInput
#guard checkDecline scanNotSingletonInput

def evidence : Evidence :=
  ⟨"subq.unnest-uncollect", ``uncollectCorrelate, ``sound, ``Optimizer.optimize, ``regression,
   "Correlated lateral UNNEST replaced by a generalized uncollect over the inner collection with the outer row as passthrough columns, with a certified single-row correlate driver and duplicate/NULL/empty collections, repeated roots and shared scans"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.SubqUnnestUncollect
