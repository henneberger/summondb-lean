import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.ProjPrune
open DAG Verification

/-! ## Production rule, isolated registry and optimizer

`proj.prune` lives in `projectionFamily`, which is part of the production
`standardRegistry`.  We filter that registry by id only — no substitute rule — so
`Optimizer.optimize` runs the real production rule while every unrelated id is off. -/

private def rules := standardRegistry.rules.filter (·.id == "proj.prune")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 10000, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

/-! ## Graph convention

`Graph` is head-first: the last element is id 0 and the head is id `n-1`.  Node references
are offsets relative to the node's own bottom-up id; `prior g i` looks up node by its
bottom-up id.  So a head node at offset 0 (bottom-up id `n-1`) that wants its tail node
at bottom-up id `n-2` uses ref `1`, and generally ref `k` reaches id `n-1-k`.

Every fixture is valid: `validate sources = some …`. -/

private def calcPred : Pred := .gt (.col 0) (.lit 0)
private def projCols : List Expr := [.col 0]

private def sources3 : Schemas := fun name =>
  if name == "items" ∨ name == "items2" then some [.number, .number, .number] else none

private def data : DB := fun _ => [[0], [1], [2], [2], [.null]]
private def kept : Table := [[1], [2], [2]]
private def unionRows : Table := kept ++ kept

/-! ## Fixture A — `.calc` over a union of two branches sharing one scan

Bottom-up ids: `0 = union true 1 1`, `1 = calc…`, `2 = scan "items"`.

```
index  bottom-up id  node
  0        2          .calc P [.col 0] 0     (ref 0 → tail union at id 1)
  1        1          .union true 1 1       (refs 1, 1 → scan id 0 twice)
  2        0          .scan "items"
```
Root `[0]` is the calc.

`prior graphA 0` = `.union true 1 1`, so `a = b = 1`; the block emitted by
`pruneUnionExpansion.apply` for the head calc is:
`⟨[.union true 0 1, .calc p es (a+1)=2, .calc p es b=1], 0⟩`.

`Expansion.rebuild` iterates the graph tail-first, deciding at the head calc to
prepend this 3-node block and translating the tail union/scan accordingly.  I pin both
the node-level `apply` result and the whole pass `run` result below with `decide`. -/

private def graphA : Graph :=
  [ .calc calcPred projCols 0
  , .union true 1 1
  , .scan "items" ]

private def inputA : MultiRoot := ⟨graphA, [0]⟩
private def inputA2 : MultiRoot := ⟨graphA, [0, 0]⟩

/-- Fixture B — `.project` over a union of two distinct scans (positive, narrow).

Bottom-up ids: `0 = items2`, `1 = items`, `2 = union 1 2`, `3 = project 0`.
Union refs: relative ref `1` lands on id 0 (`items2`), ref `2` on tail id 1...
For a union at bottom-up id `k`, ref `r` lands at id `k - 1 - r`.  Here `k = 2`: ref 1
→ id 0 (`items2`), ref 2 → id -1 (out of range → default empty).  To target ids 1 and 0
we need refs `0` (→ id 1, `items`) and `1` (→ id 0, `items2`).  Recompute: -/

private def graphB : Graph :=
  [ .project projCols 0
  , .union true 0 1
  , .scan "items"
  , .scan "items2" ]

private def inputB : MultiRoot := ⟨graphB, [0]⟩

private def dataB : DB := fun name =>
  if name == "items" then [[0], [1], [2]]
  else if name == "items2" then [[2], [.null], [3]] else []

private def keptItems : Table := [[1], [2]]
private def keptItems2 : Table := [[2], [3]]
private def unionB : Table := keptItems ++ keptItems2

/-! ## Fixture C — non-narrow `.project` (same width) → NOT rewritten -/

private def sources2 : Schemas := fun name =>
  if name == "tiny" then some [.number, .number] else none

private def graphC : Graph :=
  [ .project [.col 0, .col 1] 0
  , .union true 1 1
  , .scan "tiny" ]

private def inputC : MultiRoot := ⟨graphC, [0]⟩
private def dataC : DB := fun _ => [[1, 2], [1, 2], [.null, 3]]
private def unionC : Table :=
  [[1, 2], [1, 2], [.null, 3], [1, 2], [1, 2], [.null, 3]]

/-! ## Fixture D — unknown schema source → `isNarrowFor` false → NOT rewritten -/

private def graphD : Graph :=
  [ .project projCols 0
  , .union true 1 1
  , .scan "missing" ]

private def inputD : MultiRoot := ⟨graphD, [0]⟩

/-! ## Fixture E — `.calc` filtering everything out (empty result) -/

private def graphE : Graph :=
  [ .calc (.const false) projCols 0
  , .union true 1 1
  , .scan "items" ]

private def inputE : MultiRoot := ⟨graphE, [0]⟩

/-! ## Registered -/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "proj.prune" ∈ standardRegistry.rules.map (·.id) := by decide

/-! ## Full all-db preservation for this exact pass, and the optimizer contract -/

private def request (m : MultiRoot) (s : Schemas) (strategy : Strategy) (enabled : Bool) :
    OptimizationRequest :=
  { plan := m, sources := s, strategy,
    disabled := if enabled then [] else ["proj.prune"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem sound :
    "proj.prune" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (s : Schemas) (m : MultiRoot) (db : DB),
      ((pruneUnionExpansion s).toPass "proj.prune").run m |>.eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request inputA sources3 strategy true)),
      db.Conforms (request inputA sources3 strategy true).sources →
      r.plan.validate (request inputA sources3 strategy true).sources =
        inputA.validate (request inputA sources3 strategy true).sources ∧
      r.execute db backend = inputA.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas ∧
      r.execute_typed db (by assumption) backend = r.execute db backend := by
  refine ⟨registered, ?_, ?_⟩
  · intro s m db
    exact (pruneUnionExpansion s).toPass_correct db m
  · intro strategy db backend r hd
    refine ⟨r.typed, r.execute_correct db backend, ?_, rfl⟩
    rw [r.execute_correct db backend, ← r.original]
    exact r.input.eval_sound hd

/-! ## Hand-derived rewrite shapes

Block emitted by `apply` for A's head calc (prior union `a = b = 1`):
`[.union true 0 1, .calc p es 2, .calc p es 1]`.  After `Expansion.rebuild` prepends
this block, the tail scan (originally id 0) is shifted to id 3 and both branch calcs
(targeting relative refs 2 and 1 inside the block) resolve to it.  I pin the full
rewrite by `decide` — that proof is the authority on the exact numbering. -/

private def blockA : Graph :=
  [ .union true 0 1
  , .calc calcPred projCols 2
  , .calc calcPred projCols 1 ]

private def rewrittenA : MultiRoot :=
  ⟨[ .union true 1 2
   , .calc calcPred projCols 3
   , .calc calcPred projCols 3
   , .scan "items" ], [0]⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem shapeA :
    (pruneUnionExpansion sources3).apply graphA (.calc calcPred projCols 0) =
      ⟨blockA, 0⟩ ∧
    (pruneUnionExpansion sources3).apply graphA (.scan "items") =
      .keep (.scan "items") := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem runA :
    (pruneUnionExpansion sources3).toPass "proj.prune" |>.run inputA = rewrittenA ∧
    rewrittenA.validate sources3 = some [[.number]] ∧
    inputA.validate sources3 = some [[.number]] := by decide

set_option maxHeartbeats 800000 in
/-- Fixture C: non-narrow project → `.keep`. -/
theorem narrow_guard_C :
    (pruneUnionExpansion sources2).apply graphC (.project [.col 0, .col 1] 0) =
      .keep (.project [.col 0, .col 1] 0) := by decide

set_option maxHeartbeats 800000 in
/-- Fixture D: missing schema source → `isNarrowFor` false → `.keep`. -/
theorem missing_schema_D :
    (pruneUnionExpansion (fun _ => none)).apply graphD (.project projCols 0) =
      .keep (.project projCols 0) := by decide

/-! ## Executable optimizer regressions -/

private def checkA (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request inputA sources3 strategy enabled) | return false
  let baseline := opt.objective inputA
  return r.plan == (if enabled then rewrittenA else inputA) &&
    r.execute data == [unionRows] &&
    r.plan.validate sources3 == some [[.number]] &&
    (if enabled then r.cost < baseline else r.cost == baseline)

private def checkA2 (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request inputA2 sources3 strategy enabled) | return false
  let plan := if enabled then ⟨rewrittenA.graph, [0, 0]⟩ else inputA2
  return r.plan == plan && r.execute data == [unionRows, unionRows] &&
    r.plan.validate sources3 == some [[.number], [.number]]

private def checkB (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request inputB sources3 strategy enabled) | return false
  return r.execute dataB == [unionB]

private def checkC (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request inputC sources2 strategy enabled) | return false
  let baseline := opt.objective inputC
  return r.plan == inputC && r.execute dataC == [unionC] &&
    r.cost == baseline

private def checkD (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request inputD (fun _ => none) strategy enabled) | return false
  return r.plan == inputD && r.execute data == []

private def checkE (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request inputE sources3 strategy enabled) | return false
  return r.execute data == [[]]

#guard checkA .exact true
#guard checkA (.bounded 1) true
#guard checkA (.hep 1) true
#guard checkA .exact false

#guard checkA2 .exact true
#guard checkA2 (.bounded 1) true
#guard checkA2 (.hep 1) true
#guard checkA2 .exact false

#guard checkB .exact true
#guard checkB (.bounded 1) true
#guard checkB (.hep 1) true
#guard checkB .exact false

#guard checkC .exact true
#guard checkC (.bounded 1) true
#guard checkC (.hep 1) true
#guard checkC .exact false

#guard checkD .exact true
#guard checkD (.bounded 1) true
#guard checkD (.hep 1) true
#guard checkD .exact false

#guard checkE .exact true
#guard checkE (.bounded 1) true
#guard checkE (.hep 1) true
#guard checkE .exact false

/-! ## Boundary: empty root list (no output tables). -/

#guard Id.run do
  let some r := opt.optimize (request ⟨graphA, []⟩ sources3 .exact true) | return false
  return r.execute data == []

/-! ## Evidence -/

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem regression :
    (pruneUnionExpansion sources3).apply graphA (.calc calcPred projCols 0) =
      ⟨blockA, 0⟩ ∧
    rewrittenA.validate sources3 = some [[.number]] ∧
    (pruneUnionExpansion sources3).toPass "proj.prune" |>.run inputA = rewrittenA := by decide

def evidence : Evidence :=
  ⟨"proj.prune", ``pruneUnionExpansion, ``sound, ``Optimizer.optimize, ``regression,
   "narrow project/calc pushed through UNION ALL over shared scans, repeated roots, NULL, duplicates, empty, guards"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.ProjPrune
