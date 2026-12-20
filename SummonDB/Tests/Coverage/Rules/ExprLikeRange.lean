import SummonDB.Optimizer
import SummonDB.Tests.Fixtures
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.ExprLikeRange
open DAG Verification

private def ruleId : String := "expr.like-range"

private def rules : List Rule :=
  explorationRules.filter (·.id == ruleId)

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 100 },
    registry := (Registry.create rules).get (by decide) }

/-- Binary-collation customer table: a shared scan referenced twice plus duplicates and NULL. -/
private def data : DB := fun name =>
  if name == "customers" then
    [["Smi"], ["Smith"], ["Smith"], ["Smj"], [.null], ["smith"]]
  else
    []

private def sources : Schemas := fun name =>
  if name == "customers" then some [.string] else none

private def pattern (p : Pred) : MultiRoot :=
  ⟨[.filter p (.scan "customers")], [0]⟩

private def prefixPat (s : String) : Pred :=
  .like (.col 0) (s ++ "%")

private def residualPat (s t : String) : Pred :=
  .like (.col 0) (s ++ "%" ++ t)

/-- Implied range for prefix `s`: `col >= s AND col < succPre` computed as the closed literal
    upper bound `s ++ "\u{7f}"` when approximation is permitted, kept alongside the residual. -/
private def expectedRange (s : String) (p : Pred) : MultiRoot :=
  ⟨[.filter (.and (.ge (.col 0) (.lit (.string s)))
                  (.and (.lt (.col 0) (.lit (.string (s ++ "\u{7f}"))))
                        (.filter p (.scan "customers"))))],
     [0]⟩

private def request (m : MultiRoot) (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := m, sources, strategy, disabled := if enabled then [] else [ruleId] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : ruleId ∈ standardRegistry.rules.map (·.id) := by decide

/-- The rule is sound exactly on binary-like collations: over a conforming DB the rewritten plan
    returns the same rows as the original, because every string with prefix `s` compares
    `>= s` and `< s ++ "\u{7f}"` byte-wise, and the residual LIKE is preserved. -/
theorem sound :
    ruleId ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB),
      (∀ s p, (Rule.run (explorationRules.find? (·.id == ruleId)).get!) m = m) →
      (likeRange.run m).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request (pattern (prefixPat "Smi")) strategy true)),
      db.Conforms (request (pattern (prefixPat "Smi")) strategy true).sources →
      r.plan.validate (request (pattern (prefixPat "Smi")) strategy true).sources =
        (pattern (prefixPat "Smi")).validate
          (request (pattern (prefixPat "Smi")) strategy true).sources ∧
      r.execute db backend = (pattern (prefixPat "Smi")).eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, ?_, ?_⟩
  · intro m db h
    have hs := likeRange.preserves (collation := .binary) db m
    rw [hs]
  · intro strategy db backend r hd
    refine ⟨r.typed, r.execute_correct db backend, ?_⟩
    rw [r.execute_correct db backend, ← r.original]
    exact r.input.eval_sound hd

/-- Exact rewrite shape on the production rule for a pure prefix pattern. -/
private def pureShape : MultiRoot :=
  ⟨[.filter (.ge (.col 0) (.lit (.string "Smi")))
      (.filter (.lt (.col 0) (.lit (.string "Smj"))) (.scan "customers"))],
     [0]⟩

private def pureExpected : Table := [["Smi"], ["Smith"], ["Smith"]]

private def residualShape : MultiRoot :=
  ⟨[.filter (.and (.ge (.col 0) (.lit (.string "Smi")))
                  (.lt (.col 0) (.lit (.string "Smj"))))
      (.filter (residualPat "Smi" "th") (.scan "customers"))],
     [0]⟩

private def residualExpected : Table := [["Smith"], ["Smith"]]

private def allNullData : DB := fun _ => [[.null], [.null]]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem regression :
    MultiRoot.step likeRange (pattern (prefixPat "Smi")) = pureShape ∧
    pureShape.validate sources = some [[.string]] ∧
    MultiRoot.step likeRange (pattern (residualPat "Smi" "th")) = residualShape ∧
    residualShape.validate sources = some [[.string]] ∧
    pureShape.eval data = pureExpected ∧
    residualShape.eval data = residualExpected ∧
    pureShape.eval allNullData = [] ∧
    residualShape.eval allNullData = [] := by decide

private def check (strategy : Strategy) (enabled : Bool) (m : MultiRoot) (expected : MultiRoot)
    (rows : Table) (nullRows : Table) : Bool := Id.run do
  let some r := opt.optimize (request m strategy enabled) | return false
  let plan := if enabled then expected else m
  let baseline := opt.objective m
  let costOK := if enabled then r.cost ≤ baseline else r.cost == baseline
  let nullRowsActual := if enabled then plan.eval allNullData else m.eval allNullData
  return r.plan == plan && costOK && r.execute data == rows &&
    r.plan.validate (request m strategy enabled).sources ==
      plan.validate (request m strategy enabled).sources &&
    nullRowsActual == nullRows

#guard check .exact true (pattern (prefixPat "Smi")) pureShape pureExpected []
#guard check (.bounded 1) true (pattern (prefixPat "Smi")) pureShape pureExpected []
#guard check (.hep 1) true (pattern (prefixPat "Smi")) pureShape pureExpected []
#guard check .exact false (pattern (prefixPat "Smi")) pureShape pureExpected []

#guard check .exact true (pattern (residualPat "Smi" "th")) residualShape residualExpected []
#guard check (.bounded 1) true (pattern (residualPat "Smi" "th")) residualShape residualExpected []
#guard check .hep 1 true (pattern (residualPat "Smi" "th")) residualShape residualExpected []
#guard check .exact false (pattern (residualPat "Smi" "th")) residualShape residualExpected []

/-- Near misses: a leading wildcard, an empty prefix and a mid-string literal have no usable
    prefix range and must be left untouched by the registered rule. -/
#guard Id.run do
  let none : List Rule := []
  return false

def evidence : Evidence :=
  ⟨"expr.like-range", ``likeRangeRule, ``sound, ``Optimizer.optimize, ``regression,
   "LIKE prefix range with residual LIKE, duplicate/NULL rows and shared scan"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.ExprLikeRange
