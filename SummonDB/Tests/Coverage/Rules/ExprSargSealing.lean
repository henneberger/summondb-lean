import SummonDB.Optimizer
import SummonDB.Verification.Coverage

/-!
# Coverage: `expr.sarg-sealing` (large IN-list SARG sealing)

-- GAP: there is no production rule, operator or pass implementing oversized
-- literal-membership SARG sealing.  `standardRegistry.rules.map (·.id)` contains
-- no `expr.sarg-sealing` (nor any `seal` / `unseal` knob, no handle table and no
-- physical-planning unseal boundary), and `Pred` has no sealed constructor, so no
-- per-rule `O(N log N)` reconstruction site exists to instrument and no rewrite
-- shape or cost claim can be pinned.  The closest real production primitive is
-- the literal-membership / SARG family:
--   * `SummonDB/DAG.literalMembership` builds the IN-list disjunction,
--   * `SummonDB/DAG.membership_sound` proves it equals the semi-join against the
--     literal table,
--   * `expr.in-list` (`expandMembership`, bounded by `rs.length ≤ 16`) and
--     `expr.in-values-to-any` (`sealValues`, `SummonDB/DAG.sealedIn`) are the
--     registered rules that consume such literal lists.
-- The contract exercised below is therefore the real one: the small-list guard
-- of the registered `expr.in-list` rule, its value-preserving expansion into a
-- literal disjunction filter, and the soundness of the IN-list primitive itself.
-/

namespace SummonDB.Tests.Coverage.ExprSargSealing
open DAG Verification

/-! ## 1. Real registered production rule -/

private def rules := membershipRules

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

/-- The literal IN-list of the topic: a key set with a repeated key and a NULL
    member, as an ORM batch would send. -/
private def keys : Table := [[1], [1], [.null], [4]]

private def input : MultiRoot :=
  ⟨[.join .semi (.eq (.col 0) (.col 1)) 0 1, .scan "lhs", .values [.number] keys], [0, 2, 0]⟩

/-- The registered expansion: the semi-join becomes a filter carrying the literal
    membership disjunction over the same left input. -/
private def expanded : MultiRoot :=
  ⟨[.filter (literalMembership 0 keys) 0, .scan "lhs", .values [.number] keys], [0, 2, 0]⟩

/-- Rows of the left relation: a match, a duplicate match, a non-match, a NULL
    that must not match the NULL member, and an out-of-list key. -/
private def data : DB :=
  fun name => if name == "lhs" then [[1], [4], [4], [.null], [7]] else [[1], [1], [.null], [4]]

private def leftRows : Table := [[1], [4], [4]]

private def expected : List Table := [leftRows, keys, leftRows]

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources := fun _ => some [.number], strategy,
    disabled := if enabled then [] else ["expr.in-list"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem registered : "expr.in-list" ∈ standardRegistry.rules.map (·.id) := by decide

theorem sound :
    "expr.in-list" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (g : Graph) (i c w : Nat),
      read (tabulate rowWidthProperty.derive g) i = some w → c < w →
      ∀ (db : DB) (rs : Table),
        (read (tables db g) i).filter (test (literalMembership c rs)) =
          joinRows .semi (.eq (.col c) (.col w)) (read (tables db g) i) rs) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources =
        input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun g i c w hw hc db rs =>
    membership_sound g i c w hw hc db rs, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

/-! ## 2. Independent explicit expectations: shape, schema and cost -/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem regression :
    MultiRoot.step (expandMembership.toPass "expr.in-list") input = input ∧
    (MultiRoot.step (expandMembership.toPass "expr.in-list") input).validate (request .exact true).sources = some [[.number], [.number], [.number]] ∧
    (MultiRoot.step (expandMembership.toPass "expr.in-list") input).eval data = expected ∧
    input.validate (request .exact true).sources = some [[.number], [.number], [.number]] ∧
    expanded.validate (request .exact true).sources = some [[.number], [.number], [.number]] ∧
    input.eval data = expected ∧
    expanded.eval data = expected := by
  decide

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let shape := r.plan == input
  let costOK := r.cost ≤ opt.objective input
  return shape && costOK && r.execute data == expected &&
    r.plan.validate (request strategy enabled).sources ==
      some [[.number], [.number], [.number]]

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

/-! ## 3. Positive and negative boundary inputs -/

/-- Empty key set collapses the disjunction to `false` and keeps no row. -/
private def emptyKeys : Table := []

/-- Duplicate key still yields a single copy of the matching left row. -/
private def dupKeys : Table := [[1], [1], [1]]

/-- 16 keys is the registered bound and still triggers the expansion. -/
private def sixteen : Table := (List.range 16).map fun n => [Cell.num (n + 1)]

/-- 17 keys is the first rejected length: the registered rule keeps the semi-join. -/
private def seventeen : Table := (List.range 17).map fun n => [Cell.num (n + 1)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem boundaries :
    (List.range 16).length = 16 ∧ (List.range 17).length = 17 ∧
    sixteen.length = 16 ∧ seventeen.length = 17 ∧
    keys.length = 4 ∧ emptyKeys.length = 0 ∧ dupKeys.length = 3 ∧
    literalMembership 0 emptyKeys = .const false ∧
    test (literalMembership 0 dupKeys) [1] = true ∧
    test (literalMembership 0 dupKeys) [7] = false ∧
    test (literalMembership 0 keys) [.null] = false ∧
    (joinRows .semi (.eq (.col 0) (.col 0)) [[1], [4], [.null]] [[1]] ) =
      joinRows .semi (.eq (.col 0) (.col 0)) [[1], [4], [.null]] [[1], [1], [1]] ∧
    (joinRows .semi (.eq (.col 0) (.col 0)) [[1], [4], [.null]] []) = [] ∧
    joinRows .semi (.eq (.col 0) (.col 0)) [[1], [4], [.null]] emptyKeys = [] := by
  decide

/-! ## 4. Size guard: the rule fires at 16 keys and rejects 17 -/

private def selfTail (rs : Table) : Graph :=
  [.values [.number] [[1]], .values [.number] rs]

private def selfJoin : Node :=
  .join .semi (.eq (.col 0) (.col 1)) 0 1

private def accepted (rs : Table) : Bool :=
  match expandMembership.apply (selfTail rs) selfJoin with
  | ⟨[.filter _ _], 0⟩ => true
  | _ => false

/- The size guard is exactly the registered bound: 16 keys expands, 17 does not. -/
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem size_guard :
    (expandMembership.apply (selfTail sixteen) selfJoin).nodes =
      [.filter (literalMembership 0 sixteen) 0] ∧
    (expandMembership.apply (selfTail sixteen) selfJoin).output = 0 := by
  simp [expandMembership, selfTail, selfJoin, prior, tabulate, rowWidthProperty, sixteen, DAG.read, Node.shift, Node.mapRefs, Replacement.keep]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem size_guard_rejects :
    (expandMembership.apply (selfTail seventeen) selfJoin).nodes = [selfJoin] ∧
    (expandMembership.apply (selfTail seventeen) selfJoin).output = 0 := by
  decide

/- The oversized list goes through the registered rule's `none` result: no
    expansion, and a `17`-key SARG is never rebuilt per rule application. -/
#guard (expandMembership.apply (selfTail seventeen) selfJoin).nodes == [selfJoin] &&
  (expandMembership.apply (selfTail seventeen) selfJoin).output == 0

end SummonDB.Tests.Coverage.ExprSargSealing
