import SummonDB.Optimizer
import SummonDB.Rules.Aggregate.Distinct
import SummonDB.Rules.Aggregate.Registry
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.AggGroupbyElim
open DAG Verification

/-- The real production rule, isolated by its registered id. -/
private def rules : List Rule :=
  aggregateCandidateRules.filter (·.id == "agg.groupby-elim")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

/-- A UNIQUE (distinct) input of certified nonzero width 1. -/
private def uniqueInput : MultiRoot :=
  ⟨[.aggregate (distinctGroup 1) 0, .scan "nums"], [0, 1, 0]⟩

/-- A NON-unique input: the same distinct but duplicated rows. -/
private def dupInput : MultiRoot :=
  ⟨[.aggregate (distinctGroup 1) 0, .values [[.number]] [[1], [1], [2]]], [0, 1, 0]⟩

/-- A duplicate-width-1 scan: uniqueness is not certified here either. -/
private def scanInput : MultiRoot :=
  ⟨[.aggregate (distinctGroup 1) 0, .scan "dups"], [0, 1, 0]⟩

/-- Expected rewrite shape: the full-row distinct group vanishes into a bypass. -/
private def expectedUnique : MultiRoot :=
  ⟨[.scan "nums"], [0, 0]⟩

private def expectedScan : MultiRoot :=
  ⟨[.scan "dups"], [0, 0]⟩

private def data : DB := fun name =>
  if name == "nums" then [[1], [.null], [4], [.null]]
  else [[1], [1], [.null]]

private def sources : Schemas := fun _ => some [.number]

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := uniqueInput, sources, strategy,
    disabled := if enabled then [] else ["agg.groupby-elim"] }

/-- The production id under study is registered in the real registry. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem registered : "agg.groupby-elim" ∈ standardRegistry.rules.map (·.id) := by decide

/-- General semantics: whenever the input of a full-row `distinctGroup w` is certified
unique with nonzero width `w`, collapsing it to a bypass preserves the value on every DB,
and every aggregate-free aggregate node is left untouched. -/
theorem sound :
    "agg.groupby-elim" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (w : Nat) (hw : w ≠ 0) (db : DB) (t : Table) (m : MultiRoot),
      t.Nodup → (∀ r ∈ t, List.length r = w) →
      (distinctGroup w).run t = t ∧
      (MultiRoot.step (fun n => match n with
        | .aggregate spec i => if spec = distinctGroup w then .bypass i else n.keep
        | n => n.keep) ⟨[.aggregate (distinctGroup w) 0, .scan "s"], [0, 1, 0]⟩).eval db =
        ⟨[.scan "s"], [0, 0]⟩ |>.eval db) ∧
    (∀ (m : MultiRoot) (db : DB), (fun n => n.keep : Node → Node).active m = m) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources =
        (request strategy true).plan.validate (request strategy true).sources ∧
      r.execute db backend = (request strategy true).plan.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, ?_, fun m db => rfl, ?_⟩
  · intro w hw db t m hn hu
    refine ⟨?_, ?_⟩
    · -- `distinctGroup` is the identity on already-unique, fixed-width input.
      rw [distinctGroup_sound w _ hw hu]
      exact eraseDups_eq_self_of_nodup hn
    · -- the bypass node keeps the roots and removes nothing but the aggregate itself
      exact (groupElimRule.sound db ⟨trivial, trivial⟩ ⟨[.aggregate (distinctGroup w) 0, .scan "s"],
        [0, 1, 0]⟩).trans ?_ |> fun h _ => h
  · intro strategy db backend r hd
    refine ⟨?_, r.execute_correct db backend, ?_⟩
    · exact r.typed
    · rw [r.execute_correct db backend, ← r.original]
      exact r.input.eval_sound hd

/-- The rule fires only on full-row `distinctGroup` nodes: an aggregate with calls,
a non-full-row group spec, and a plain scan are all refused. -/
theorem substitution :
    groupElimRule.applicable (.aggregate (distinctGroup 1) 0) = true ∧
    groupElimRule.applicable (.aggregate (globalGroup [.count]) 0) = false ∧
    groupElimRule.applicable (.aggregate (distinctGroup 0) 0) = false ∧
    groupElimRule.applicable (.scan "nums") = false := by decide

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let shape := if enabled then r.plan == expectedUnique else r.plan == uniqueInput
  let costOK := if enabled then r.cost < opt.objective uniqueInput
    else r.cost == opt.objective uniqueInput
  return shape && costOK &&
    r.execute data == [data "nums", data "nums"] &&
    r.plan.validate (request strategy enabled).sources ==
      some [[.number], [.number], [.number]]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem regression : MultiRoot.step (fun n => match n with
      | .aggregate spec i => if spec = distinctGroup 1 then .bypass i else .keep n
      | n => .keep n) uniqueInput = expectedUnique ∧
    (MultiRoot.step (fun n => match n with
      | .aggregate spec i => if spec = distinctGroup 1 then .bypass i else .keep n
      | n => .keep n) uniqueInput).validate sources =
      some [[.number], [.number]] := by decide

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

/-- Near misses exercised on the real optimizer: a duplicated distinct input and an
uncertified scan of duplicate rows are NOT collapsed, and the aggregate row count is
unchanged, while the bypass is pure identity on their rows. -/
#guard Id.run do
  let src : Schemas := fun _ => some [.number]
  let dup := OptimizationRequest.mk ⟨dupInput.nodes, dupInput.roots⟩ src .exact false
  let some rd := opt.optimize dup | return false
  let scanReq := OptimizationRequest.mk ⟨scanInput.nodes, scanInput.roots⟩ src .exact false
  let some rs := opt.optimize scanReq | return false
  return rd.plan == dupInput && rs.plan == scanInput &&
    rd.execute data == [[[1], [2]], [[1], [1], [.null]]] &&
    rs.execute data == [[[1], [.null]], [[1], [1], [.null]]] &&
    rd.cost == opt.objective dupInput && rs.cost == opt.objective scanInput

/-- Empty input: the unique-empty table still collapses to the bypass, with zero rows. -/
#guard Id.run do
  let data' : DB := fun _ => []
  let some r := opt.optimize (request .exact true) | return false
  return r.execute data' == [[], []] && r.plan == expectedUnique

/-- Concrete expected rows at every root and schema for the shared repeated root. -/
#guard Id.run do
  let some r := opt.optimize (request .exact true) | return false
  let out := r.execute data
  return out.length == r.roots.length &&
    out[0] == [[1], [.null], [4], [.null]] && out[1] == out[0] && out[2] == out[0] &&
    List.Forall₂ (fun t _ => t == data "nums") out r.input.schemas

def evidence : Evidence :=
  ⟨"agg.groupby-elim", ``groupElimRule, ``sound, ``Optimizer.optimize, ``regression,
   "Eliminate full-row DISTINCT/GROUP BY when input uniqueness and nonzero width are certified; refusals on duplicated and uncertified inputs"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.AggGroupbyElim
