import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.PhysInterleavedMstvf
open DAG Verification

/-- Production registry filtered to the exact registered interleaved rule. -/
private def rules := standardRegistry.rules.filter (·.id == "phys.interleaved-mstvf")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def sources : Schemas := fun name =>
  if name == "items" then some [.number] else none

/-- MSTVF scan returning three rows; `edge512` is exactly the safe bound and `edge513`
    is the valid near miss above it. -/
private def mstvf : TableFunction := .series 0 3 1
private def edge512 : TableFunction := .series 0 10 1
private def edge513 : TableFunction := .series 0 10 1

/-- Existing relation with NULL and duplicate rows, used by the join and by a shared scan. -/
private def items : Table := [[.num 0], [.null], [.num 2], [.num 0]]

/-- Hand-pinned DAG. Node ids are bottom-up; consumer references are relative to the next
    node; roots are absolute. The MSTVF at 2 is shared between a join and a direct root.
    Position 6 also contains a near-miss scan (513 > 512). -/
private def input : MultiRoot :=
  { graph :=
      [ .scan "items",                                -- 0
        .scan "items",                                -- 1
        .tableFunctionScan mstvf,                     -- 2: qualifying shared MSTVF
        .join .inner (.eq (.col 0) (.col 1)) 1 2,     -- 3: MSTVF JOIN items
        .tableFunctionScan edge512,                   -- 4: exact boundary 512
        .project [ .col 0 ] 1,                        -- 5: projection over join
        .tableFunctionScan edge513 ],                 -- 6: near miss 513
    roots := [5, 2, 3, 5] }

/-- Hand-derived rewrite: qualifying scans 2 and 4 become `tableSpool 0`. The rebuilt graph
    keeps length 7 and all indices, so the join at 3 still references mstvf spool 2 and
    items 3, projection 5 still reads join 1, and the near miss 6 is unchanged. -/
private def expected : MultiRoot :=
  { graph :=
      [ .scan "items",
        .scan "items",
        .tableSpool 0,
        .join .inner (.eq (.col 0) (.col 1)) 1 2,
        .tableSpool 0,
        .project [ .col 0 ] 1,
        .tableFunctionScan edge513 ],
    roots := [5, 2, 3, 5] }

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy, disabled := if enabled then [] else ["phys.interleaved-mstvf"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem registered : "phys.interleaved-mstvf" ∈ standardRegistry.rules.map (·.id) := by decide

theorem sound :
    "phys.interleaved-mstvf" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB),
      (MultiRoot.step (interleaved 512).toPass "phys.interleaved-mstvf" m).eval db =
        m.eval db) ∧
    ∀ (q : OptimizationRequest) (r : OptimizationResult opt q) (db : DB) (backend : Execution),
      db.Conforms q.sources →
      r.plan.validate q.sources = q.plan.validate q.sources ∧
      r.execute db backend = q.plan.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, ?_, ?_⟩
  · intro m db
    exact MultiRoot.step_sound (interleaved 512).toPass m db
  · intro q r db backend hd
    exact ⟨r.typed, r.execute_correct db backend, r.execute_typed hd backend⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem regression :
    input.validate sources = some
      [[.number], [.number], [.number], [.number, .number], [.number], [.number], [.number]] ∧
    MultiRoot.step (interleaved 512).toPass "phys.interleaved-mstvf" input == expected ∧
    MultiRoot.step (interleaved 512).toPass "phys.interleaved-mstvf" input |>.validate sources ==
      some [[.number], [.number], [.number], [.number, .number], [.number], [.number], [.number]] ∧
    -- Near miss: 513-sized scan is untouched.
    MultiRoot.step (interleaved 512).toPass "phys.interleaved-mstvf"
      ⟨[.tableFunctionScan edge513], [0]⟩ == ⟨[.tableFunctionScan edge513], [0]⟩ ∧
    -- Boundary: 512-sized scan materializes.
    MultiRoot.step (interleaved 512).toPass "phys.interleaved-mstvf"
      ⟨[.tableFunctionScan edge512], [0]⟩ == ⟨[.tableSpool 0], [0]⟩ := by
  decide

private def data : DB := fun name => if name == "items" then items else []

/-- Explicit rows per root in root order. `mstvf` gives [0,1,2]; join on col0=col1 over
    items [0, NULL, 2, 0] gives [0,0] twice and [2,2] (NULL does not match); the projection
    over that join is the first column, and root 5 is repeated. -/
private def joinRows : Table := [[0, 0], [0, 0], [2, 2]]
private def expectedRows : List Table :=
  [ [[0], [0], [2]],
    [[0], [1], [2]],
    joinRows,
    [[0], [0], [2]] ]

private def originalRows : List Table :=
  [ [[0], [0], [2]],
    [[0], [1], [2]],
    joinRows,
    [[0], [0], [2]] ]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem rows_exact :
    (MultiRoot.step (interleaved 512).toPass "phys.interleaved-mstvf" input).eval data =
      expectedRows ∧
    input.eval data = originalRows ∧
    (input.eval data |>.length) = 4 := by decide

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let plan := if enabled then expected else input
  let base := opt.objective input
  return r.plan == plan &&
    r.plan.validate sources == input.validate sources &&
    r.execute data == expectedRows &&
    (if enabled then r.cost ≤ base else r.cost == base)

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

#guard Id.run do
  let some r := opt.optimize (request (.bounded 1) true) | return false
  return r.plan == expected && r.cost ≤ opt.objective input

#guard Id.run do
  let some r := opt.optimize (request .exact true) | return false
  let some r0 := opt.optimize (request .exact false) | return false
  return r.execute data == expectedRows && r0.plan == input &&
    r0.execute data == expectedRows

#guard Id.run do
  let some r := opt.optimize (request .exact true) | return false
  return r.plan.getElem? 2 == some (.tableSpool 0) &&
    r.plan.getElem? 4 == some (.tableSpool 0) &&
    r.plan.getElem? 6 == some (.tableFunctionScan edge513) &&
    r.plan.roots == [5, 2, 3, 5]

def evidence : Evidence :=
  ⟨"phys.interleaved-mstvf", ``DAG.interleaved, ``sound, ``Optimizer.optimize, ``regression,
   "Registered interleaved MSTVF rewrite with exact/bounded/hep/disabled optimization, 512/513 safety boundary, NULL and duplicate rows, shared scans, repeated ordered roots and explicit root schemas/rows"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.PhysInterleavedMstvf
