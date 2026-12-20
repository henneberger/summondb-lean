import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.SubqMagicDecorrelate
open DAG Verification
open SummonDB.Rules.Decorrelation

/-! ## `subq.magic-decorrelate`

Registered in the decorrelation family (priority 30, explore phase) with implementation
`restrictDomainRule`.  For a bounded (`some (n + 1)`) `.semi` / `.anti` correlate whose
correlation predicate stays below the combined row width, the rewrite replaces the correlate
by a residual join whose right side is a `.semi` join of the inner block against the
deduplicated outer domain `(l ++ l).eraseDups` — the distinct outer bindings (magic set).

The rewrite is guarded by row widths from `rowWidthProperty`, so the outer/inner inputs here
are `values` nodes with declared widths (a scan carries no width and is left untouched).
-/

private def corrPred : Pred := .eq (.col 0) (.col 1)

private def sources : Schemas := fun name =>
  if name == "outer" then some [.number]
  else if name == "inner" then some [.number]
  else none

/-- Outer rows: a NULL key and a duplicated key (`4`). -/
private def outerRows : Table := [[1], [.null], [4], [4], [5]]
/-- Inner rows sharing the key column, with NULL and duplicates. -/
private def innerRows : Table := [[1], [4], [4], [.null], [5]]

private def data : DB := fun name =>
  if name == "outer" then outerRows
  else if name == "inner" then innerRows
  else []

/-- Nodes: 0 = correlate (semi, fetch 1), 1 = outer values (shared, repeated root),
    2 = inner values.  Roots: 0 (the result), 1 (the shared outer scan). -/
private def input : MultiRoot :=
  ⟨[.correlate .semi corrPred (some 1) 1 2,
    .values [.number] outerRows,
    .values [.number] innerRows], [0, 0, 1]⟩

/-- Independently specified surviving outer rows for the bounded semijoin correlation over
    NULL and duplicate keys: the two `4` rows and the `5` row; `1` has no inner match and the
    NULL key never matches `=`. -/
private def expectedRows : Table := [[4], [4], [5]]

private def magicRule : Rule :=
  (decorrelationRules.filter (·.id == "subq.magic-decorrelate")).head!

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100 }, registry := (Registry.create [magicRule]).get (by decide) }

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources := sources, strategy,
    disabled := if enabled then [] else ["subq.magic-decorrelate"] }

theorem registered : "subq.magic-decorrelate" ∈ standardRegistry.rules.map (·.id) := by decide

/-- The rule's own local rewrite on the correlate node, with node indices before shifting. -/
theorem localShape :
    restrictDomainRule.apply [.values [.number] [[0]], .values [.number] [[0]]]
      (.correlate .semi corrPred (some 1) 0 1) =
      ⟨[.join .semi corrPred 3 0,
        .join .semi (predSwapSides 1 1 corrPred) 2 0,
        .union false 0 0], 0⟩ := by decide

/-- The magic set of the concrete outer domain: distinct bindings, NULL excluded by `=`. -/
theorem magicSetShape :
    (outerRows ++ outerRows).eraseDups.filter (fun b => test corrPred (([4] : Row) ++ b)) =
      ([4] : Table) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem sound :
    "subq.magic-decorrelate" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB),
      ((restrictDomainRule.toPass "subq.magic-decorrelate").run m).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms sources →
      r.plan.validate sources = input.validate sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered,
    fun m db => (restrictDomainRule.toPass "subq.magic-decorrelate").preserves db m, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  exact r.execute_typed hd backend

/-- Concrete regression independent of the optimizer: the correlate validates to three number
    columns and yields exactly the independently specified rows over the shared outer block. -/
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem regression :
    input.validate sources = some [[.number], [.number], [.number]] ∧
    input.eval data = [expectedRows, outerRows, expectedRows] := by decide

def evidence : Evidence :=
  ⟨"subq.magic-decorrelate", ``restrictDomainRule, ``sound, ``Optimizer.optimize, ``regression,
   "Bounded (1) semi correlate: distinct outer bindings semi-joined into the inner block, " ++
   "with NULL and duplicate keys, a shared outer block and repeated roots."⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.SubqMagicDecorrelate
