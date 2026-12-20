import SummonDB.Rewrite.Registry.Core
import SummonDB.Semantics.Refinement.Sets

namespace SummonDB.DAG

private inductive FactorBranch
  | filter (p : Pred) (a : Nat)
  | project (es : List Expr) (a : Nat)
  | «calc» (p : Pred) (es : List Expr) (a : Nat)
  | other

private def classifyFactor : Node → FactorBranch
  | .filter p a => .filter p a
  | .project es a => .project es a
  | .calc p es a => .«calc» p es a
  | _ => .other

private theorem classifyFactor_filter {n : Node} {p : Pred} {a : Nat}
    (h : classifyFactor n = .filter p a) : n = .filter p a := by
  cases n with
  | filter _ _ => cases h; rfl
  | _ => cases h

private theorem classifyFactor_project {n : Node} {es : List Expr} {a : Nat}
    (h : classifyFactor n = .project es a) : n = .project es a := by
  cases n with
  | project _ _ => cases h; rfl
  | _ => cases h

private theorem classifyFactor_calc {n : Node} {p : Pred} {es : List Expr} {a : Nat}
    (h : classifyFactor n = .«calc» p es a) : n = .calc p es a := by
  cases n with
  | «calc» _ _ _ => cases h; rfl
  | _ => cases h

private def factorUnion (g : Graph) (all : Bool) (i j : Nat) : Replacement :=
  let original := Replacement.keep (.union all i j)
  match classifyFactor (prior g i), classifyFactor (prior g j) with
  | .filter p a, .filter q b =>
    if p = q then ⟨[.filter p 0, .union all a b], 0⟩ else original
  | .project es a, .project fs b =>
    if all = true ∧ es = fs then ⟨[.project es 0, .union true a b], 0⟩ else original
  | .«calc» p es a, .«calc» q fs b =>
    if all = true ∧ p = q ∧ es = fs then ⟨[.calc p es 0, .union true a b], 0⟩ else original
  | _, _ => original

private theorem factorUnion_sound (db : DB) (g : Graph) (all : Bool) (i j : Nat) :
    (factorUnion g all i j).result db g =
      setRows all (read (tables db g) i ++ read (tables db g) j) := by
  unfold factorUnion
  dsimp only
  split
  · next p a q b hi hj =>
      split
      · next h =>
          subst q
          rw [← prior_exec db g i, ← prior_exec db g j,
            classifyFactor_filter hi, classifyFactor_filter hj]
          change (setRows all (read (tables db g) a ++ read (tables db g) b)).filter (test p) =
            setRows all ((read (tables db g) a).filter (test p) ++ (read (tables db g) b).filter (test p))
          cases all <;> simp [setRows, FilterLaws.filter_eraseDups]
      · rfl
  · next es a fs b hi hj =>
      split
      · next h =>
          obtain ⟨rfl, rfl⟩ := h
          rw [← prior_exec db g i, ← prior_exec db g j,
            classifyFactor_project hi, classifyFactor_project hj]
          exact List.map_append
      · rfl
  · next p es a q fs b hi hj =>
      split
      · next h =>
          obtain ⟨rfl, rfl, rfl⟩ := h
          rw [← prior_exec db g i, ← prior_exec db g j,
            classifyFactor_calc hi, classifyFactor_calc hj]
          change ((read (tables db g) a ++ read (tables db g) b).filter (test p)).map (project es) =
            ((read (tables db g) a).filter (test p)).map (project es) ++
            ((read (tables db g) b).filter (test p)).map (project es)
          rw [List.filter_append, List.map_append]
      · rfl
  · rfl

def factorUnionRule : Expansion where
  apply g n := match n with
    | .union all i j => factorUnion g all i j
    | _ => .keep n
  sound db g n := by
    cases n with
    | union all i j => exact factorUnion_sound db g all i j
    | _ => rfl

def factorUnionAlternative : Rule :=
  .ofExpansion ⟨"setop.factor-union", "setop", [.explore], 36,
    fun | .union .. => true | _ => false⟩ factorUnionRule

end SummonDB.DAG
