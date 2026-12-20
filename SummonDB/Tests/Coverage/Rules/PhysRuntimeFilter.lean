import SummonDB.Optimizer
import SummonDB.Physical.Join.Kinds
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.PhysRuntimeFilter
open DAG Verification

/-!
Scope note: this module covers the build-side key summarisation used to discard absent and
NULL keys before a semi/anti probe (`domainFilter`, `containsKey`, the memoised semi and anti
probes).  This is the in-process form of sideways information passing exercised by the
production rule registered as `phys.runtime-filter`: the set of build keys is known once the
build side is consumed, summarised, and used to reject probe rows before they reach the
comparison.  The cross-exchange / dynamic-partition-pruning distribution of such a filter is
not modelled by the current optimizer and remains unresolved here.
-/

private def rules := explorationRules.filter (·.id == "phys.runtime-filter")

private def sources : Schemas := fun _ => some [.number]

/-- Build side: the qualifying keys, with a NULL and a duplicate. -/
private def buildRows : Table := [[1], [.null], [4], [4]]

/-- Probe side: hits, a miss, NULLs and duplicates. -/
private def probeRows : Table := [[4], [.null], [9], [4], [1], [.null]]

private def data : DB := fun name =>
  match name with
  | "build" => buildRows
  | "probe" => probeRows
  | _ => []

/-- `[.join kind, .scan "probe", .scan "build"]` with the probe as root and the build
shared at two root positions. -/
private def input (kind : JoinKind) : MultiRoot :=
  ⟨[.join kind (.eq (.col 0) (.col 1)) 0 1, .scan "probe", .scan "build"], [0, 2, 0]⟩

private def outputSchema (kind : JoinKind) : Schema :=
  if kind == .inner then [.number, .number] else [.number]

private def request (kind : JoinKind) (strategy : Strategy) (enabled : Bool) :
    OptimizationRequest :=
  { plan := input kind, sources, strategy,
    disabled := if enabled then [] else ["phys.runtime-filter"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "phys.runtime-filter" ∈ standardRegistry.rules.map (·.id) := by decide

/-- The finalisation step of the runtime filter: a missing mask entry rejects the probe row
unless the probe key is NULL. -/
theorem containsKey_iff (k : Option Nat) (m : List (Option Nat)) :
    containsKey k m = true ↔ k = none ∨ k ∈ m := by
  simp [containsKey]

/-- No probe row outside the summarised build keys can survive. -/
theorem containsKey_reject {k : Option Nat} {m : List (Option Nat)}
    (h : containsKey k m = false) (hk : k ≠ none) : k ∉ m := by
  subst h
  simp [containsKey]
  exact hk

/-- General semantics: the key-summarising probes agree with the plain join semantics for
both surviving join kinds, so pushing the summary to the probe scan never changes rows. -/
theorem sound :
    "phys.runtime-filter" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB),
      (probeSemi.run m).eval db = m.eval db ∧ (probeAnti.run m).eval db = m.eval db) ∧
    (∀ (m : MultiRoot) (db : DB),
      (probeLeft.run m).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request .semi strategy true)),
      db.Conforms (request .semi strategy true).sources →
      r.plan.validate (request .semi strategy true).sources =
        (request .semi strategy true).plan.validate (request .semi strategy true).sources ∧
      r.execute db backend = (request .semi strategy true).plan.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => ⟨probeSemi_eq_joinRows .., probeAnti_eq_joinRows ..⟩,
    fun m db => probeLeft_eq_joinRows .., ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

/-- The filter is only applied where the join may discard non-matching probe rows; a LEFT
join keeps them and must not prune. -/
theorem domainFilter_shape :
    domainFilter .semi = true ∧ domainFilter .anti = true ∧ domainFilter .left = false := by
  decide

/-- Concretely: the summarised semi probe over the pinned build keys keeps only the matching
probe rows (duplicates preserved, NULLs dropped). -/
private def semiRows : Table := [[4], [4], [1]]

/-- Concretely: the summarised anti probe keeps the probe rows that cannot match, including
NULL probes and the absent key 9. -/
private def antiRows : Table := [[.null], [9], [.null]]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem regression :
    containsKey (some 4) buildRows = true ∧
    containsKey (some 9) buildRows = false ∧
    containsKey none buildRows = true ∧
    (MultiRoot.step (domainFilterProfile .semi) (input .semi)) == input .semi →
      (MultiRoot.step (domainFilterProfile .semi) (input .semi)).eval data = [semiRows, [], semiRows] := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro _
  decide

private def expected (kind : JoinKind) : Table :=
  match kind with
  | .semi => semiRows
  | .anti => antiRows
  | _ => []

private def check (kind : JoinKind) (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request kind strategy enabled) | return false
  let plan := if enabled then MultiRoot.step (domainFilterProfile kind) (input kind) else input kind
  let baseline := opt.objective (input kind)
  return r.plan == plan && r.execute data == [expected kind, [], expected kind] &&
    r.plan.validate sources == some [outputSchema kind, [.number], outputSchema kind] &&
    (if enabled then r.cost <= baseline else r.cost == baseline)

#guard check .semi .exact true
#guard check .semi (.bounded 1) true
#guard check .semi (.hep 1) true
#guard check .semi .exact false
#guard check .anti .exact true
#guard check .anti (.bounded 1) true
#guard check .anti (.hep 1) true
#guard check .anti .exact false

#guard Id.run do
  let some r := opt.optimize (request .left .exact true) | return false
  return r.plan == input .left && r.execute data == [[4, 4], [.null, .null], [9, .null], [4, 4], [1, 1], [.null, .null]]

#guard Id.run do
  let some r := opt.optimize (request .semi .exact true) | return false
  return r.plan == MultiRoot.step (domainFilterProfile .semi) (input .semi)

#guard Id.run do
  let some r := opt.optimize (request .anti .exact true) | return false
  return r.plan == MultiRoot.step (domainFilterProfile .anti) (input .anti)

def evidence : Evidence :=
  ⟨"phys.runtime-filter", ``domainFilter, ``sound, ``Optimizer.optimize, ``regression,
   "Build-key summarisation for semi/anti probes with NULL, duplicate and absent keys on shared scans; the cross-exchange distribution of the filter is unresolved"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.PhysRuntimeFilter
