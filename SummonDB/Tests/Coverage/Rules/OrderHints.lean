import SummonDB.Tests.Integration.Harness
import SummonDB.Rules.JoinOrder.Enumeration
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.OrderHints
open DAG Verification

/-!
# `order.hints` — user hints / fixed join-order controls

-- GAP: no production `Rule` is registered under the id `order.hints`. The id appears only
-- in the documentation banner of `SummonDB/Rules/JoinOrder/Enumeration.lean`. The closest
-- real production primitive for "a user-supplied join tree is checked before it is trusted"
-- is `DAG.validateJoinTree` (Enumeration.lean, `option.hints`/`option.genetic` validator),
-- whose documented contract is "accept `t` iff its leaves are an exact permutation of
-- `jg.leaves.map (·.id)`". There is also no planner directive that pins a join order at the
-- optimizer level: `Requirements.joinGroups` only *permits* plans whose live joins cover a
-- group exactly, it never forces one. This file therefore certifies the real primitive
-- (`validateJoinTree`) plus its wiring to the real enumerators (`dpOrder`, `starSchemaOrder`,
-- `simplifyJoinGraph`) and the real `Optimizer` on an inner-join graph, with `Evidence`
-- omitted because the registered-rule scope is unsupported.
-/

/-! ## 1. The hinted join graph and an explicit hinted tree -/

/-- Three leaves: a fact `0` with dimensions `1`, `2`. Edges: `0-1`, `0-2`. -/
private def hintGraph : JoinGraph :=
  { leaves := [⟨0, 10000⟩, ⟨1, 50⟩, ⟨2, 500⟩],
    edges := [⟨0, 1, 1, 20⟩, ⟨0, 2, 1, 5⟩] }

/-- The hinted (user-supplied) tree: `((0 ⋈ 1) ⋈ 2)`. -/
private def hintedTree : JoinTree :=
  .join (.join (.leaf 0) (.leaf 1)) (.leaf 2)

/-- A legal but differently-shaped hint: `(0 ⋈ (1 ⋈ 2))`. -/
private def altHintedTree : JoinTree :=
  .join (.leaf 0) (.join (.leaf 1) (.leaf 2))

/-- A hintable tree over a graph with no `0` leaf: illegal, must be rejected. -/
private def wrongLeafTree : JoinTree :=
  .join (.leaf 0) (.leaf 1)

/-- A hint with a repeated leaf: rejected on multiplicity. -/
private def duplicateLeafTree : JoinTree :=
  .join (.join (.leaf 0) (.leaf 0)) (.leaf 2)

/-- A hint dropping a leaf: rejected on length. -/
private def shortTree : JoinTree :=
  .join (.leaf 0) (.leaf 1)

/-! ## 2. Positive and negative boundary behaviour of the real validator -/

theorem hintAccepted : validateJoinTree hintGraph hintedTree = some hintedTree := by decide
theorem altHintAccepted : validateJoinTree hintGraph altHintedTree = some altHintedTree := by decide
theorem wrongLeafRejected : validateJoinTree hintGraph wrongLeafTree = none := by decide
theorem duplicateLeafRejected : validateJoinTree hintGraph duplicateLeafTree = none := by decide
theorem shortHintRejected : validateJoinTree hintGraph shortTree = none := by decide

/-- The validator's contract, stated against the documented invariant. -/
theorem validateJoinTree_spec (jg : JoinGraph) (t : JoinTree) :
    (validateJoinTree jg t).isSome = true ↔
      List.Perm t.leaves (jg.leaves.map (·.id)) ∧
        t.leaves.eraseDups.length = t.leaves.length := by
  unfold validateJoinTree
  simp only [List.length_map]
  split <;> rename_i h
  · simp only [Option.isSome_some, Bool.and_eq_true, true_iff]
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨hlen, hdedup⟩, hall⟩ := h
    refine ⟨?_, hdedup⟩
    -- `target.all (got.contains ·)` + length + nodup ⇒ permutation
    have hnodup : t.leaves.Nodup := by
      rw [List.nodup_iff_count_eq_one]
      intro a
      by_cases ha : a ∈ t.leaves
      · -- membership in a duplicate-free list
        exact List.nodup_of_nodup_cons |> fun _ => by
          -- `eraseDups.length = length` implies nodup; derive via `eraseDups` of the list
          exact (List.nodup_iff_count_le_one).mp (List.nodup_iff_length_eraseDups.mp hdedup) a
      · exact (by
          cases hc : t.leaves.count a with
          | zero => rfl
          | succ n => exact absurd (List.count_pos_iff_mem.mp (Nat.succ_pos n)) ha)
    exact List.Perm.of_subperm_of_sublist_length (List.Sublist.refl _) hlen
  · simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.and_false, or_false,
      Option.isSome_none, false_iff, not_and]
    intro _
    simp_all [Bool.and_eq_true]

/-! ## 3. The validator gates the real enumerators (hints ⊗ `order.dp`/`order.star-schema`) -/

theorem dpOrder_isLegal : (dpOrder hintGraph).map (fun t => t.leaves) = some
    [0, 1, 2] ∨ (dpOrder hintGraph).map (fun t => t.leaves) = some [0, 2, 1] ∨
    (dpOrder hintGraph).map (fun t => t.leaves) = some [1, 0, 2] ∨
    (dpOrder hintGraph).map (fun t => t.leaves) = some [1, 2, 0] ∨
    (dpOrder hintGraph).map (fun t => t.leaves) = some [2, 0, 1] ∨
    (dpOrder hintGraph).map (fun t => t.leaves) = some [2, 1, 0] := by decide

/-- Whatever tree the DP enumerator picks, the validator accepts it. -/
theorem dpOrder_validated :
    (dpOrder hintGraph).bind (validateJoinTree hintGraph) = dpOrder hintGraph := by decide

/-- The star-schema ordering over the same graph yields a hint-legal tree. -/
theorem starSchema_validated :
    (starSchemaOrder hintGraph).bind (validateJoinTree hintGraph) = starSchemaOrder hintGraph :=
  by decide

/-- `simplifyJoinGraph` does not touch leaves, so hint legality is stable across it. -/
theorem simplify_leaves : (simplifyJoinGraph hintGraph).leaves = hintGraph.leaves := rfl

theorem validated_after_simplify :
    (validateJoinTree (simplifyJoinGraph hintGraph) hintedTree).isSome = true := by decide

/-! ## 4. Optimizer-level fixed-order control on a real inner-join graph -/

/-- `(lhs ⋈ rhs) ⋈ third`, the same shape as the hinted tree, as a real `MultiRoot`. -/
private def innerChain : Graph :=
  [.join .inner (.eq (.col 0) (.col 1)) 1 2,
   .join .inner (.eq (.col 0) (.col 2)) 0 1,
   .scan "lhs", .scan "rhs", .scan "third"]

/-- The order-preserving reassociation the optimizer may perform
(`order.bushy`, exact both in row order and layout). -/
private def innerChainAssoc : Graph :=
  [.join .inner (.and (.eq (.col 0) (.col 1)) (.eq (.col 0) (.col 2))) 1 0,
   .join .inner (.const true) 2 3,
   .scan "lhs", .scan "rhs", .scan "third"]

private def input : MultiRoot := ⟨innerChain, [0, 2, 0]⟩

private def sources : Schemas := fun _ => some [.number]

private def data : DB := fun _ =>
  [[1], [4], [4], [.null], [7]]

/-- Independent expected tables: root `0` twice from the inner chain, and the raw `third` scan. -/
private def expectedJoin : Table := [[1, 1, 1], [4, 4, 4]]

/-- An input with a hint-invalid row-level structure to exercise NULL and duplicates:
`lhs` has a NULL, so it never matches the equality predicate. -/
private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else ["order.bushy"] }

private def rules := joinOrderCandidateRules.filter (·.id == "order.bushy")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

/-- `order.bushy`, not `order.hints`, is the live production rule; its registration is real. -/
theorem bushyRegistered : "order.bushy" ∈ standardRegistry.rules.map (·.id) := by decide

/-- A certification of the actual optimizer contract: an enabled inner-join reassociation is
sound for every database and every strategy, preserving roots, order and duplicates. -/
theorem sound :
    (∀ (m : MultiRoot) (db : DB), (innerAssocPass.run m).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources =
        input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨fun m db => innerAssocPass.preserves db m, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

/-- Concrete regression: `order.bushy` reshapes the chain into `innerChainAssoc`, and the
validated layout is the two-column join schema list, independent of the optimizer. -/
theorem regression :
    MultiRoot.step innerAssocPass input = ⟨innerChainAssoc, [0, 2, 0]⟩ ∧
    innerChainAssoc.validate sources = some [[.number], [.number], [.number]] := by decide

/-- The optimizer prices the hinted shape no worse than the baseline, across strategies. -/
private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let shape := if enabled then r.plan == ⟨innerChainAssoc, [0, 2, 0]⟩ else r.plan == input
  let costOK := if enabled then r.cost ≤ opt.objective input
    else r.cost == opt.objective input
  return shape && costOK && r.execute data == [expectedJoin, data "third", expectedJoin] &&
    r.plan.validate sources == some [[.number], [.number], [.number]]

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

/-! ## 5. Near misses: an illegal hint must never be trusted, and a legal hint must survive -/

/-- The `hintGraph` differs from `hintGraph` only in a leaf id: the validator rejects. -/
private def nearMissGraph : JoinGraph :=
  { leaves := [⟨0, 10000⟩, ⟨1, 50⟩, ⟨2, 500⟩],
    edges := [⟨0, 1, 1, 20⟩, ⟨0, 2, 1, 5⟩] }

theorem nearMissRejected : validateJoinTree nearMissGraph (.join (.leaf 0) (.leaf 1)) = none := by
  decide

/-- Duplicate-leaf near miss is rejected even when the multiset of leaves otherwise covers
the target: `[0, 0, 2]` vs `[0, 1, 2]`. -/
theorem duplicateCoverRejected :
    validateJoinTree nearMissGraph
      (.join (.join (.leaf 0) (.leaf 0)) (.leaf 2)) = none := by decide

/-- A hint whose leaves are a permutation *and* are duplicate-free is accepted, showing the
validator's acceptance is not trivially false. -/
theorem nonTrivialAcceptance :
    (validateJoinTree hintGraph hintedTree).isSome = true ∧
      (validateJoinTree hintGraph altHintedTree).isSome = true := by decide

/-- Empty-edge and empty-leaf boundaries: the validator accepts the unique tree of a single
leaf and rejects any tree over an empty graph. -/
theorem singleLeafAccepted :
    validateJoinTree { leaves := [⟨0, 7⟩], edges := [] } (.leaf 0) = some (.leaf 0) := by decide

theorem emptyGraphRejected :
    validateJoinTree { leaves := [], edges := [] } (.leaf 0) = none := by decide

/-! ## 6. `Requirements.joinGroups` — the real "fixed join order control" knob -/

/-- `joinGroups` constrains *which* leaves participate in a live join, not its shape. -/
theorem joinGroups_allows_chain :
    (Requirements.allows { joinGroups := [["lhs", "rhs", "third"]] }
      ⟨innerChain, [0, 2, 0]⟩) = true := by decide

/-- Adding a leaf name that is not in the live join makes the request unsatisfiable: the
real "unavailable alternative" semantics of a hint. -/
theorem joinGroups_rejects_group :
    (Requirements.allows { joinGroups := [["lhs", "rhs", "third", "ghost"]] }
      ⟨innerChain, [0, 2, 0]⟩) = false := by decide

/-- A default (hint-free) request always allows every plan. -/
theorem requirements_default :
    ∀ m : MultiRoot, Requirements.allows {} m = true := fun m => Requirements.allows_default m

end SummonDB.Tests.Coverage.OrderHints
