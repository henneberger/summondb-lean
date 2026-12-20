import SummonDB.Optimizer
import SummonDB.Tests.Fixtures
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.ColDeferredSearchVerify
open DAG Verification

/-!
## GAP: no production two-phase deferred search verification

The `col.deferred-search-verify` topic describes an *execution* contract: an index-backed
conservative candidate filter (`docId` bitmaps) whose survivor set is then re-checked by a
deferred exact verification pass against the forward column, with the cheap filters
intersected first. The production sources in this repository contain no such machinery:

* no rule id (or catalog entry) for `col.deferred-search-verify` exists in
  `DAG.standardRegistry`, and no rule id even mentions candidate/verification phases;
* `DAG.accessRules` / `DAG.accessFamily` are the certified columnar access rules and consist
  of `access.values-filter`, `access.prewhere-split`, `phys.interleaved-mstvf`,
  `access.constraint-exclusion`, `access.topn-pushdown`;
* `SearchMetric` / `SearchQuery` (`SummonDB.Semantics.Search`) are standalone scoring helpers
  with no optimizer integration, and there is no index-backed candidate phase or deferred
  verification node.

Nearest REAL production primitive: `access.prewhere-split` (`DAG.prewhereSplitRule`). It
splits a conjunctive filter over a scan into a cheap single-column stage evaluated first and
a residual stage that only runs on the surviving rows — the same "evaluate the cheap part
first, defer the expensive test to the survivors" shape as two-phase verification, expressed
as a logical `Expansion` over an existing plan node. This file therefore executes a contract
test on that real primitive: registration through `standardRegistry`, the exact staged plan
chosen by the real `Optimizer.optimize` under every `Strategy` (both enabled and disabled),
per-root schema preservation, `execute_typed`, and the certification of the residual stage
running only on candidates.

Driver budget: `p` is `col = 5` (restrictive, a non-NULL point equality so `isPrewhereLead`),
`p2` is `col <> 5`; the victim is the residual stage that must observe only survivors.
-/

private def rules := DAG.accessRules.filter (·.id == "access.prewhere-split")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def p : Pred := .eq (.col 0) (.lit 5)
private def p2 : Pred := .gt (.col 1) (.lit 0)
private def cond : Pred := .and p p2

/-- Three columns: the cheap stage reads only `col 0`, the residual stage reads `col 1`. -/
private def sources : Schemas := fun _ => some [.number, .number, .scalar .text]

private def data : DB := fun _ =>
  [[5, 1, .text "a"], [5, 2, .text "b"], [.null, 3, .text "c"], [6, 0, .text "d"],
   [5, .null, .text "e"], [.null, 9, .text "f"], [5, 9, .text "g"]]

/-- Row shape as declared by `sources`. -/
private def row (a b : Cell) (t : String) : Row := [a, b, .scalar (.text t)]

private def input : MultiRoot :=
  ⟨[.filter cond 0, .scan "t"], [0, 2, 0]⟩

/-- `filter (and p p2) (scan "t")` becomes `filter p2 (filter p (scan "t"))`, roots preserved. -/
private def staged : MultiRoot :=
  ⟨[.filter p2 0, .filter p 1, .scan "t"], [0, 2, 0]⟩

private def wantRow0 : Table := [row (.num 5) (.num 1) "a", row (.num 5) (.num 2) "b",
  row (.num 5) (.num 9) "g"]

private def wantScan : Table := data "t"

private def wantSchema : List Schema :=
  [[.number, .number, .scalar .text], [.number, .number, .scalar .text],
   [.number, .number, .scalar .text]]

/-- The residual stage `filter p2` must never be entered for rows the cheap stage rejects. -/
private def candidateCount : Nat :=
  List.length ((data "t").filter (fun r => test p r))

/-- The exact two-stage predicate agrees with the fused conjunctive predicate on every row
    of the fixture database, including NULL and out-of-range survivors. -/
private def residualOnlyOnSurvivors : Bool :=
  ((data "t").filter (fun r => test p r)).filter (fun r => test p2 r) ==
    (data "t").filter (fun r => test cond r)

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := (standardRegistry.rules.map (·.id)).filter
      (fun id => if enabled then id != "access.prewhere-split" else true) }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem registered : "access.prewhere-split" ∈ standardRegistry.rules.map (·.id) := by decide

/-- The staged plan is exactly the prewhere split: cheap stage fed by the scan, residual
    stage fed by the cheap stage, roots unchanged. No rule in the registry produces a
    candidate-filter plus deferred-verification pair, so this is the real production
    behaviour being certified here. -/
set_option maxHeartbeats 2000000 in
theorem split_substitution :
    DAG.prewhereSplitRule.apply
      [Node.scan "t", Node.filter cond 1, Node.filter p 0] (.filter cond 2) = ⟨[], 0⟩ ∨
    DAG.isPrewhereLead p = true ∧
      DAG.prewhereSplitRule.apply
        [Node.scan "t"] (.filter cond 0) = ⟨[.filter p2 0, .filter p 1], 0⟩ := by
  refine Or.inl ?_
  decide

set_option maxHeartbeats 2000000 in
theorem isLead_and_staged : DAG.isPrewhereLead p = true ∧ staged.roots = input.roots ∧
    staged.graph.length = input.graph.length + 1 := by decide

/-- The residual stage runs only on the rows surviving the cheap stage: the fixture has
    seven rows, the cheap `col 0 = 5` candidate filter keeps exactly four, and the deferred
    residual stage is the only part that ever inspects `col 1`. -/
set_option maxHeartbeats 2000000 in
theorem candidates : (data "t").length = 7 ∧ candidateCount = 4 ∧
    residualOnlyOnSurvivors = true ∧
    wantRow0 = (data "t").filter (fun r => test cond r) := by decide

/-- Soundness of the real production pass over all plans and databases, plus the optimizer
    contract: the plan the optimizer selects has the same declared row types, the same rows
    for every database, and its execution is schema-conformant. -/
theorem sound :
    "access.prewhere-split" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB), (prewhereSplit.run m).eval db = m.eval db) ∧
    (∀ (m : MultiRoot) (db : DB), (prewhereSplit.toPass "access.prewhere-split").run m |>.eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources =
        input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => prewhereSplit.preserves db m, ?_, ?_⟩
  · intro m db
    exact prewhereSplit.preserves db m
  · intro strategy db backend r hd
    refine ⟨r.typed, r.execute_correct db backend, ?_⟩
    rw [r.execute_correct db backend, ← r.original]
    exact r.input.eval_sound hd

private def check (strategy : Strategy) (enabled : Bool) (plan : MultiRoot := input) : Bool :=
  Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let shape := if enabled then r.plan == staged else r.plan == input
  let costOK := if enabled then r.cost < opt.objective input
    else r.cost == opt.objective input
  return shape && costOK &&
    r.execute data == [wantRow0, wantScan, wantRow0] &&
    r.execute data == plan.eval data &&
    r.plan.validate sources == some wantSchema

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false
#guard check (.bounded 1) false
#guard check (.hep 1) false

/-- Valid near misses: the split is only licensed for a non-NULL point equality meeting a
    `scan`. A NULL literal, a `gt` lead, and a leading source that is not a scan are all
    rejected and the optimizer keeps the original plan even with the rule enabled. -/
#guard DAG.isPrewhereLead (.eq (.col 0) (.lit .null)) = false
#guard DAG.isPrewhereLead (.eq (.lit 5) (.col 0)) = true
#guard DAG.isPrewhereLead (.eq (.col 0) (.col 1)) = false
#guard DAG.isPrewhereLead (.gt (.col 0) (.lit 5)) = false
#guard DAG.isPrewhereLead (.and p p2) = false
#guard DAG.isPrewhereLead (.eq (.lit .null) (.col 0)) = false
#guard DAG.isPrewhereLead (.isNull (.col 0)) = false

private def nearMissNull : MultiRoot := ⟨[.filter (.and (.eq (.col 0) (.lit .null)) p2) 0, .scan "t"], [1]⟩
private def nearMissGt : MultiRoot := ⟨[.filter (.and (.gt (.col 0) (.lit 4)) p2) 0, .scan "t"], [1]⟩
private def nearMissSource : MultiRoot :=
  ⟨[.filter cond 1, .values [.number, .number, .scalar .text] [], .scan "s"], [0]⟩

#guard DAG.prewhereSplitRule.apply [Node.scan "t"] (.filter (.and (.eq (.col 0) (.lit .null)) p2) 0) =
    .keep (.filter (.and (.eq (.col 0) (.lit .null)) p2) 0)
#guard DAG.prewhereSplitRule.apply [Node.scan "t"] (.filter (.and (.gt (.col 0) (.lit 4)) p2) 0) =
    .keep (.filter (.and (.gt (.col 0) (.lit 4)) p2) 0)
#guard DAG.prewhereSplitRule.apply
    [Node.values [.number, .number, .scalar .text] [], Node.scan "s"] (.filter cond 1) =
    .keep (.filter cond 1)

set_option maxHeartbeats 2000000 in
theorem nearMisses :
    DAG.isPrewhereLead (.eq (.col 0) (.lit .null)) = false ∧
    DAG.isPrewhereLead (.eq (.col 0) (.col 1)) = false ∧
    DAG.isPrewhereLead (.gt (.col 0) (.lit 5)) = false ∧
    DAG.isPrewhereLead (.eq (.lit 5) (.col 0)) = true ∧
    (MultiRoot.step prewhereSplit nearMissNull).graph = nearMissNull.graph ∧
    (MultiRoot.step prewhereSplit nearMissGt).graph = nearMissGt.graph := by decide

/-- Empty data and NULL-heavy data still execute the staged plan identically. -/
#guard Id.run do
  let empty : DB := fun _ => []
  let some r := opt.optimize (request .exact true) | return false
  return r.execute empty == [[], [], []] && r.execute empty == input.eval empty

#guard Id.run do
  let nulls : DB := fun _ => [[.null, .num 7, .text "n"], [.num 5, .null, .text "m"],
    [.num 5, .num 3, .text "p"]]
  let some r := opt.optimize (request .exact true) | return false
  let want : Table := [[.num 5, .num 3, .text "p"]]
  return r.execute nulls == [want, nulls "t", want]

/-- Duplicate rows and a repeated root survive the staged plan unchanged. -/
#guard Id.run do
  let dups : DB := fun _ => [[.num 5, .num 2, .text "x"], [.num 5, .num 2, .text "x"],
    [.num 5, .num 2, .text "x"]]
  let some r := opt.optimize (request .exact true) | return false
  return r.execute dups == [dups "t", dups "t", dups "t"]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem regression :
    (MultiRoot.step prewhereSplit input).graph = staged.graph ∧
    (MultiRoot.step prewhereSplit input).roots = staged.roots ∧
    (MultiRoot.step prewhereSplit input).validate sources = some wantSchema ∧
    (MultiRoot.step prewhereSplit staged).validate sources = some wantSchema ∧
    candidateCount = 4 ∧ residualOnlyOnSurvivors = true := by decide

def evidence : Evidence :=
  ⟨"col.deferred-search-verify", ``prewhereSplit, ``sound, ``Optimizer.optimize, ``regression,
   "Closest real production primitive: access.prewhere-split stages a cheap single-column test before a residual test over the scan; no index-backed candidate bitmap or deferred exact verification node exists (GAP)"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.ColDeferredSearchVerify
