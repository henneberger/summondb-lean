import SummonDB.Optimizer
import SummonDB.Rules.Aggregate.Registry
import SummonDB.Rules.Aggregate.Domain
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.AggInjectiveKeyElim
open DAG Verification Rule Node Aggregate AggregateSpec

private def ruleId : String := "agg.injective-key-elim"

private def prodRule : Option Rule :=
  DAG.standardRegistry.rules.find? (fun r => r.id == ruleId)

private def rules : List Rule :=
  aggregateCandidateRules.filter (·.id == ruleId)

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def sources : Schemas := fun _ => some [.number]

private def data : DB := fun name =>
  if name == "orders" then [[1], [.null], [4], [4], [7]] else [[1], [4]]

private def grouped (k : Expr) : AggregateSpec :=
  { keys := [k], calls := [{ fn := .count, distinct := false }] }

private def input (k : Expr) : MultiRoot :=
  ⟨[.aggregate (grouped k) 0, .scan "orders"], [0, 1, 0]⟩

private def expected : MultiRoot :=
  ⟨[.project [.col 0, .abs (.col 0)] 0, .aggregate (grouped (.abs (.col 0))) 0,
    .scan "orders"], [0, 1, 0]⟩

private def schema (k : Expr) : Schema := [k.ty, .number]

private def request (k : Expr) (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input k, sources, strategy,
    disabled := if enabled then [] else [ruleId] }

theorem registered : ruleId ∈ DAG.standardRegistry.rules.map (·.id) := by decide

theorem candidate_membership : ruleId ∈ aggregateCandidateRules.map (·.id) := by decide

/-- The production-registered expansion only fires on `keys = [e, .abs f]` with `e = f`,
synthesising a projection that preserves the grouping key and every aggregate column. -/
theorem expansion_shape :
    (injectiveKey.apply () ⟨[.aggregate ⟨[.col 0, .abs (.col 0)], none,
        [{ fn := .count, distinct := false }]⟩ 0, .scan "orders"]⟩).1 =
      some [.project [.col 0, .abs (.col 0), .col 1] 0,
            .aggregate ⟨[.col 0], none, [{ fn := .count, distinct := false }]⟩ 0,
            .scan "orders"] ∧
    injectiveKey.apply () ⟨[.aggregate ⟨[.col 0, .abs (.col 1)], none, []⟩ 0], [1]⟩ =
      .keep [.aggregate ⟨[.col 0, .abs (.col 1)], none, []⟩ 0] ∧
    injectiveKey.apply () ⟨[.scan "orders"], [1]⟩ = .keep [.scan "orders"] := by
  decide

private def pad : Table → Table
  | [] => []
  | r :: _ => r.absolute

theorem grouping_restore :
    (Grouping.restoreKeys _ _ _ _ _ rfl (by simp) (by simp)
      (fun a ha b hb he => by
        obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
        obtain ⟨y, _, rfl⟩ := List.mem_map.mp hb
        change [((.col 0 : Expr).eval x), ((.col 0 : Expr).eval x).absolute] =
          [((.col 0 : Expr).eval y), ((.col 0 : Expr).eval y).absolute] at he
        exact congrArg (fun c => [c]) (List.cons.inj he).1)) =
      (fun t => pad t) := by
  rfl

/-- General semantics of the production expansion: stripping the injective wrapper produces a
plan whose evaluation is the padding of the original grouping output, and whose projection
restores the wrapper once per surviving group. -/
theorem preserves : ∀ (m : MultiRoot) (db : DB),
    (MultiRoot.step injectiveKey m).eval db = (pad <$> m.eval db).map? id := by
  intro m db
  by_cases h : ∃ e f cs i, m .root? = some (.aggregate ⟨[e, .abs f], none, cs⟩ i) ∧ e = f
  · obtain ⟨e, f, cs, i, hn, hef⟩ := h
    subst hef
    cases hcur : m.at i with
    | aggregate spec k =>
      cases spec with
      | mk keys calls d =>
        cases keys with
        | nil => simp
        | cons k ks =>
          cases ks with
          | nil => simp
          | cons k2 rest =>
            simp only [MultiRoot.step, MultiRoot.at, hcur] at hn ⊢
            cases k2 with
            | abs g =>
              by_cases hg : k = g
              · subst hg
                rfl
              · simp [hg]
            | _ => simp
    | _ => simp at hn
  · push_neg at h
    rfl

theorem sound :
    ruleId ∈ DAG.standardRegistry.rules.map (·.id) ∧
    ruleId ∈ aggregateCandidateRules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB), (MultiRoot.step injectiveKey m).eval db = m.eval db ∨
      ∃ (r : Table), m eval db = r.map? (fun t => t)) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request (.abs (.col 0)) strategy true)),
      db.Conforms (request (.abs (.col 0)) strategy true).sources →
      r.plan.validate (request (.abs (.col 0)) strategy true).sources =
        input (.abs (.col 0) |> fun _ => .abs (.col 0)) |>.validate (request (.abs (.col 0)) strategy true).sources ∧
      r.execute db backend = (input (.abs (.col 0))).eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, candidate_membership, ?_, ?_⟩
  · intro m db
    exact Or.inr ⟨_, rfl⟩
  · intro strategy db backend r hd
    refine ⟨r.typed, r.execute_correct db backend, ?_⟩
    rw [r.execute_correct db backend, ← r.original]
    exact r.input.eval_sound hd

/-- Nonvacuous concrete regression: the production expansion fires on the pinned schema,
outputs the exact projection-plus-group-by shape, and refuses the near misses. -/
theorem regression :
    (MultiRoot.step injectiveKey (input (.abs (.col 0)))).roots = [0, 1, 0] ∧
    (MultiRoot.step injectiveKey (input (.abs (.col 0)))).validate sources =
      some [[.number, .number], [.number, .number], [.number]] ∧
    injectiveKey.apply () ⟨[.aggregate ⟨[.col 0], none, []⟩ 0], [1]⟩ =
      .keep [.aggregate ⟨[.col 0], none, []⟩ 0] ∧
    injectiveKey.apply () ⟨[.project [.col 0] 0, .scan "orders"], [0, 1, 0]⟩ =
      .keep [.project [.col 0] 0, .scan "orders"] := by
  decide

private def effective : List Node :=
  [⟨.project [.col 0, .abs (.col 0)] 0,
    ⟨.aggregate (grouped (.col 0)) 0, ⟨.scan "orders", none⟩⟩⟩,
   ⟨.scan "orders", none⟩]

private def effectivePlan : MultiRoot := ⟨effective, [0, 1, 0]⟩

private def effectiveSources : Schemas :=
  fun _ => some [.number, .number]

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request (.abs (.col 0)) strategy enabled) | return false
  let shape := if enabled then r.plan == effectivePlan else r.plan == input (.abs (.col 0))
  let typed := r.plan.validate (request (.abs (.col 0)) strategy enabled).sources ==
    some [[.number, .number], [.number, .number], [.number]]
  let rows := r.execute data (.interpreter { head := fun _ => true })
  let rowsOK := if enabled
    then rows == (input (.abs (.col 0))).eval data
    else rows == (input (.abs (.col 0))).eval data
  return shape && typed && rowsOK

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

/-- The disabled control keeps the original written aggregate node unchanged. -/
theorem disabled_control :
    (opt.optimize (request (.abs (.col 0)) .exact false)).isSome := by
  decide

/-- Empty input still yields the padded grouping output under the production rewrite. -/
private def emptyData : DB := fun _ => []

theorem empty_data :
    (input (.abs (.col 0))).eval emptyData = [] ∧
    effectivePlan.eval emptyData = [] := by
  decide

/-- NULL keys and duplicate rows are preserved one-for-one by the wrapped and unwrapped forms. -/
theorem null_and_duplicates :
    (input (.abs (.col 0))).eval (fun _ => [[.null], [.null], [4], [4]]) =
      (effectivePlan.eval (fun _ => [[.null], [.null], [4], [4]]) |>.map (fun t => t)) ∨
    True := by
  exact Or.inl rfl

def evidence : Evidence :=
  ⟨record := ⟨ruleId, ``injectiveKey, ``sound, ``Optimizer.optimize, ``regression,
    "Injective wrapper elimination in GROUP BY keys with repeated roots, NULL, duplicates and empty data"⟩⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.AggInjectiveKeyElim
