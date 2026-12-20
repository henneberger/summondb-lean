import SummonDB.Rewrite.Registry.Core

namespace SummonDB.DAG

/-!
## Physical Shuffle-Union Pushdown (`phys.shuffle-union-pushdown`)

Pushes `exchange d` through `union true` (`UNION ALL`) to its branches, guarded
so that it only fires when at least one branch already has a compatible
distribution `d` (`exchange d _` or `sortExchange d _ _`).

- If both branches already satisfy `d`, the outer `exchange d` is eliminated
  (`.bypass i`), avoiding redundant shuffles.
- If only one branch already satisfies `d`, `exchange d` is pushed solely to the
  other branch, avoiding pointless expansion and preventing cycles with
  `physical.shuffle-union` (which pulls identical `exchange d` nodes out of both
  branches of a `union` to `exchange d (union all x y)` where neither `x` nor `y`
  is exchanged with `d`).
- If neither branch satisfies `d`, or the child is `union false` (`UNION`), the
  rule leaves the node unchanged.
-/

/-- Whether a node already produces distribution `d`. -/
def hasCompatibleDistribution (d : Distribution) : Node → Bool
  | .exchange d' _ | .sortExchange d' _ _ => d' == d
  | _ => false

/-- Push `exchange d` through `union true` when at least one branch already has
    compatible distribution `d`, eliminating the exchange on compatible branches. -/
def shuffleUnionPushdownRule : Expansion where
  apply g n := match n with
    | .exchange d i =>
      match prior g i with
      | .union true a b =>
        match hasCompatibleDistribution d (prior g a), hasCompatibleDistribution d (prior g b) with
        | true, true => .bypass i
        | true, false => ⟨[.union true (a + 1) 0, .exchange d b], 0⟩
        | false, true => ⟨[.union true 0 (b + 1), .exchange d a], 0⟩
        | false, false => .keep n
      | _ => .keep n
    | _ => .keep n
  sound db g n := by
    cases n with
    | exchange d i =>
      dsimp only
      cases hi : prior g i with
      | union all a b =>
        cases all with
        | false => rfl
        | true =>
          dsimp only
          cases hasCompatibleDistribution d (prior g a) <;>
            cases hasCompatibleDistribution d (prior g b)
          · rfl
          · change setRows true (read (tables db g) a ++ read (tables db g) b) =
              read (tables db g) i
            rw [← prior_exec db g i, hi]
            rfl
          · change setRows true (read (tables db g) a ++ read (tables db g) b) =
              read (tables db g) i
            rw [← prior_exec db g i, hi]
            rfl
          · rfl
      | _ => rfl
    | _ => rfl

/-- Guardedness: `shuffleUnionPushdownRule` does not expand `exchange d (union true a b)`
    when neither branch already has compatible distribution `d`. -/
theorem shuffleUnionPushdownRule_no_expand_without_compat
    (g : Graph) (d : Distribution) (i a b : Nat)
    (hi : prior g i = .union true a b)
    (ha : hasCompatibleDistribution d (prior g a) = false)
    (hb : hasCompatibleDistribution d (prior g b) = false) :
    shuffleUnionPushdownRule.apply g (.exchange d i) = .keep (.exchange d i) := by
  simp [shuffleUnionPushdownRule, hi, ha, hb]

/-- Guardedness: `shuffleUnionPushdownRule` does not push through `union false` (`UNION`). -/
theorem shuffleUnionPushdownRule_no_union_distinct
    (g : Graph) (d : Distribution) (i a b : Nat)
    (hi : prior g i = .union false a b) :
    shuffleUnionPushdownRule.apply g (.exchange d i) = .keep (.exchange d i) := by
  simp [shuffleUnionPushdownRule, hi]

/-- Certified `phys.shuffle-union-pushdown` exploration rule. -/
def ShuffleTopicRule : Rule :=
  .ofExpansion
    ⟨"phys.shuffle-union-pushdown", "physical", [.explore], 45,
      fun | .exchange .. => true | _ => false⟩
    shuffleUnionPushdownRule

end SummonDB.DAG
