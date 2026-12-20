import SummonDB.Optimizer
import SummonDB.Tests.Fixtures
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.MatOppoPlan
open DAG Verification

private def rules := explorationRules.filter (·.id == "mat.oppo-plan")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100 },
    registry := (Registry.create rules).get (by decide) }

private def sources : Schemas := fun _ => some [.number]

private def item : Node := .scan "items"

private def data : DB := fun _ => [[1], [.null], [4], [4], [7]]

private def optional (v : Lit) : Pred := .or (.isNull (.lit v)) (.eq (.col 0) (.lit v))

private def bound : Pred := .eq (.col 0) (.lit 4)

private def input (v : Lit) : MultiRoot := ⟨[.filter (optional v) 0, item], [0, 1]⟩

private def filtered : MultiRoot := ⟨[.filter bound 0, item], [0, 1]⟩

private def request (v : Lit) (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input v, sources, strategy,
    disabled := if enabled then [] else ["mat.oppo-plan"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem registered : "mat.oppo-plan" ∈ standardRegistry.rules.map (·.id) := by decide

theorem sound :
    "mat.oppo-plan" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (d : DB) (g : Graph) (n : Node),
      (optionalParam.sound d g n : (optionalParam.apply g n).eval d (g.roots n) = n.eval d (g.roots n))) ∧
    ∀ (v : Lit) (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request v strategy true)),
      db.Conforms (request v strategy true).sources →
      r.plan.validate (request v strategy true).sources = (request v strategy true).plan.validate
        (request v strategy true).sources ∧
      r.execute db backend = (request v strategy true).plan.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun d g n => optionalParam.sound d g n, ?_⟩
  intro v strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

private def rewriteShape (v : Lit) : MultiRoot :=
  if v = .null then input v else filtered

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem substitution :
    optionalParam.apply (Graph.mk [item]) (.filter (optional (.number 4)) 0) =
      .bypass 0 ∧
    optionalParam.apply (Graph.mk [item]) (.filter (optional .null) 0) =
      .filter (.eq (.col 0) (.lit .null)) 0 ∧
    optionalParam.match? (.or (.isNull (.lit (.number 4))) (.eq (.col 0) (.lit (.number 4)))) =
      some (.number 4) ∧
    optionalParam.match? (.or (.isNull (.lit .null)) (.eq (.col 0) (.lit .null))) =
      some .null ∧
    optionalParam.match? (.or (.isNull (.lit (.number 4))) (.eq (.col 1) (.lit (.number 4)))) = none ∧
    optionalParam.match? (.or (.isNull (.lit (.number 4))) (.eq (.col 0) (.lit (.number 5)))) = none := by decide

private def expectedRows (v : Lit) : Table :=
  if v = .null then data "items" else [[4], [4]]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem regression :
    let out := MultiRoot.step optionalParam (input (.number 4))
    out = filtered ∧
    (MultiRoot.step optionalParam (input .null)).roots = (input .null).roots ∧
    filtered.validate sources = some [[.number], [.number]] ∧
    (input (.number 4)).validate sources = some [[.number], [.number]] ∧
    (MultiRoot.step optionalParam (input (.number 4))).validate sources =
      (input (.number 4)).validate sources := by decide

private def check (strategy : Strategy) (enabled : Bool) (v : Lit) : Bool := Id.run do
  let some r := opt.optimize (request v strategy enabled) | return false
  let plan := if enabled then rewriteShape v else input v
  let baseline := opt.objective (input v)
  return r.plan == plan &&
    r.execute data == [expectedRows v, data "items"] &&
    r.plan.validate sources == some [[.number], [.number]] &&
    (if enabled then r.cost ≤ baseline else r.cost = baseline)

#guard check .exact true (.number 4)
#guard check (.bounded 1) true (.number 4)
#guard check (.hep 1) true (.number 4)
#guard check .exact false (.number 4)
#guard check .exact true .null
#guard check (.bounded 1) true .null
#guard check (.hep 1) true .null
#guard check .exact false .null
#guard Id.run do
  let some r := opt.optimize (request (.number 5) .exact true) | return false
  let bad := (⟨[.filter (.eq (.col 0) (.lit (.number 5))) 0, item], [0, 1]⟩ : MultiRoot)
  return r.plan == input (.number 5) && r.plan != bad &&
    r.execute data == [expectedRows (.number 5), data "items"]
#guard Id.run do
  let some r := opt.optimize (request (.number 4) .exact true) | return false
  return r.execute data == [[4], [4], data "items"] && r.execute data != [data "items", [[4], [4]]]

def evidence : Evidence :=
  ⟨"mat.oppo-plan", ``optionalParam, ``sound, ``Optimizer.optimize, ``regression,
   "Catch-all optional parameter predicates over a shared scan, including NULL and non-NULL bindings with repeated rows"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.MatOppoPlan
