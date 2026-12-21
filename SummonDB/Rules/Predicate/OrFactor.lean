import SummonDB.Rules.Predicate.Implication
import SummonDB.Rewrite.Expansion
import SummonDB.Semantics.Observation
import SummonDB.Metadata.Properties.MatchBounds

namespace SummonDB.DAG

/-!
# Disjunction Common-Factor Extraction (`pred.or-factor`)

Given a predicate `p` (inside `.filter p i` or `.join .inner p l r`), inspects each
top-level conjunct `d ∈ splitConjuncts p` that is a multi-branch disjunction (`ds.length ≥ 2`).
For every column `c` that appears in at least one single-column conjunct of *every* disjunct
`b ∈ ds`, forms the implied single-column disjunction `disjoinPreds (ds.map bc)` where `bc`
conjoins the single-column conjuncts on `c` in `b`.

Any newly derived predicate not already present among the top-level conjuncts of `p` is
conjoined onto `p`, preserving exact truth values on every row.
-/

private inductive ColRef where
  | none
  | single (c : Nat)
  | multi
  deriving DecidableEq

private def ColRef.merge : ColRef → ColRef → ColRef
  | .none, x => x
  | x, .none => x
  | .single c1, .single c2 => if c1 == c2 then .single c1 else .multi
  | _, _ => .multi

private def exprColRef : Expr → ColRef
  | .abs x => exprColRef x
  | .lit _ => .none
  | .col c => .single c
  | .add a b | .mul a b | .call _ a b => (exprColRef a).merge (exprColRef b)

private def predColRef : Pred → ColRef
  | .const _ | .unknown => .none
  | .isNull a => exprColRef a
  | .notDistinct a b | .gt a b | .eq a b => (exprColRef a).merge (exprColRef b)
  | .and a b | .or a b => (predColRef a).merge (predColRef b)
  | .neg p => predColRef p

/-- Return `some c` if every column referenced in `q` is `c` and at least one column is referenced. -/
def singleColOfPred (q : Pred) : Option Nat :=
  match predColRef q with
  | .single c => some c
  | _ => none

/-- Flatten top-level disjuncts of an `OR` tree. -/
def splitDisjuncts : Pred → List Pred
  | .or a b => splitDisjuncts a ++ splitDisjuncts b
  | p => [p]

/-- Conjoin a list of predicates with `.and` (empty list yields `.const true`). -/
private def conjoinPreds : List Pred → Pred
  | [] => .const true
  | [p] => p
  | p :: ps => .and p (conjoinPreds ps)

private theorem test_conjoinPreds_cons (p : Pred) (ps : List Pred) (r : Row) :
    test (conjoinPreds (p :: ps)) r = (test p r && test (conjoinPreds ps) r) := by
  cases ps with
  | nil => simp [conjoinPreds, test, Pred.eval, Truth.accept]
  | cons q qs => simp [conjoinPreds, test_and]

/-- Disjoin a list of predicates with `.or` (empty list yields `.const false`). -/
def disjoinPreds : List Pred → Pred
  | [] => .const false
  | [p] => p
  | p :: ps => .or p (disjoinPreds ps)

/-- Collect all top-level conjuncts of `b` that reference only column `c`. -/
def colConjuncts (c : Nat) (b : Pred) : List Pred :=
  (splitConjuncts b).filter fun q => singleColOfPred q == some c

/-- Collect all columns that appear in some single-column conjunct of `b`. -/
def colsInConjuncts (b : Pred) : List Nat :=
  (splitConjuncts b).filterMap singleColOfPred

/-- Collect the deduplicated list of columns appearing in a single-column conjunct of every
disjunct in `ds`. -/
def commonSingleCols : List Pred → List Nat
  | [] => []
  | b :: bs =>
    (colsInConjuncts b).eraseDups.filter fun c =>
      bs.all fun b' => (colsInConjuncts b').contains c

/-- For branches constrained solely by literal range comparisons, prefer the
    common outer bounds. These are prefilters only. The original disjunction
    still enforces gaps, endpoints, and correlations with other columns. -/
private def impliedBounds (d : Pred) (bs : List Pred) : List Pred :=
  let cs := (bs.flatMap splitConjuncts).eraseDups
  if cs.all (fun
      | .gt (.col _) (.lit _) | .gt (.lit _) (.col _)
      | .neg (.gt (.col _) (.lit _)) | .neg (.gt (.lit _) (.col _)) => true
      | _ => false) then cs.filter (d.implies ·)
  else []

private theorem impliedBounds_sound {d q : Pred} {bs : List Pred} {r : Row}
    (hd : test d r = true) (hq : q ∈ impliedBounds d bs) : test q r = true := by
  unfold impliedBounds at hq
  dsimp only at hq
  split at hq
  · exact Pred.implies_sound _ _ _ (List.mem_filter.mp hq).2 hd
  · cases hq

/-- Extract all implied single-column disjunctions from a top-level conjunct `d`. -/
def extractFromDisj (d : Pred) : List Pred :=
  if (singleColOfPred d).isSome then []
  else
    let ds := splitDisjuncts d
    if ds.length < 2 then []
    else
      (commonSingleCols ds).flatMap fun c =>
        let branches := (ds.map fun b => conjoinPreds (colConjuncts c b)).eraseDups
        let bounds := impliedBounds d branches
        if bounds.isEmpty then [disjoinPreds branches] else bounds

/-- Extract all new single-column implied disjunctions from `p` not already present in
`splitConjuncts p`. -/
def extractOrFactors (p : Pred) : List Pred :=
  let existing := splitConjuncts p
  let candidates := (existing.flatMap extractFromDisj).eraseDups
  candidates.filter fun q => !(splitConjuncts q).all (existing.contains ·)

/-- Conjoin newly derived single-column disjunctions onto `p`, if any exist. -/
def orFactorPred (p : Pred) : Option Pred :=
  let newDerived := extractOrFactors p
  if newDerived.isEmpty then none
  else some (.and p (conjoinPreds newDerived))

private theorem test_or_bool (a b : Pred) (r : Row) :
    test (.or a b) r = (test a r || test b r) := by
  simp only [test, Pred.eval]
  rcases a.eval r with _ | (_ | _) <;> rcases b.eval r with _ | (_ | _) <;> rfl

theorem exists_mem_splitDisjuncts_of_test {d : Pred} {r : Row}
    (hd : test d r = true) : ∃ b ∈ splitDisjuncts d, test b r = true := by
  induction d with
  | or a b iha ihb =>
    simp only [test_or_bool, Bool.or_eq_true] at hd
    rcases hd with ha | hb
    · rcases iha ha with ⟨x, hx, htx⟩
      exact ⟨x, List.mem_append_left _ hx, htx⟩
    · rcases ihb hb with ⟨x, hx, htx⟩
      exact ⟨x, List.mem_append_right _ hx, htx⟩
  | _ => exact ⟨_, List.mem_singleton.mpr rfl, hd⟩

theorem test_disjoinPreds_of_mem {bs : List Pred} {b : Pred} {r : Row}
    (hb : b ∈ bs) (ht : test b r = true) : test (disjoinPreds bs) r = true := by
  induction bs with
  | nil => cases hb
  | cons x xs ih =>
    cases xs with
    | nil =>
      simp only [List.mem_singleton] at hb
      subst hb
      exact ht
    | cons y ys =>
      simp only [disjoinPreds, test_or_bool, Bool.or_eq_true]
      rcases List.mem_cons.mp hb with rfl | hmem
      · exact Or.inl ht
      · exact Or.inr (ih hmem)

theorem test_conjoinPreds_of_all {qs : List Pred} {r : Row}
    (h : ∀ q ∈ qs, test q r = true) : test (conjoinPreds qs) r = true := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    rw [test_conjoinPreds_cons, Bool.and_eq_true]
    exact ⟨h q (List.mem_cons_self ..), ih fun x hx => h x (List.mem_cons_of_mem q hx)⟩

private theorem extractFromDisj_sound {d q : Pred} {r : Row}
    (hd : test d r = true) (hq : q ∈ extractFromDisj d) : test q r = true := by
  unfold extractFromDisj at hq
  split at hq
  · cases hq
  · dsimp only at hq
    split at hq
    · cases hq
    · rcases List.mem_flatMap.mp hq with ⟨c, _, hc⟩
      split at hc
      case isFalse => exact impliedBounds_sound hd hc
      obtain rfl := List.mem_singleton.mp hc
      rcases exists_mem_splitDisjuncts_of_test hd with ⟨b, hb, htb⟩
      have hbc : test (conjoinPreds (colConjuncts c b)) r = true := by
        apply test_conjoinPreds_of_all
        intro x hx
        exact test_of_mem_splitConjuncts htb (List.mem_filter.mp hx).1
      have hmem : conjoinPreds (colConjuncts c b) ∈
          ((splitDisjuncts d).map fun b' => conjoinPreds (colConjuncts c b')).eraseDups :=
        SetEq.mem_eraseDups.mpr (List.mem_map.mpr ⟨b, hb, rfl⟩)
      exact test_disjoinPreds_of_mem hmem hbc

private theorem extractOrFactors_sound {p q : Pred} {r : Row}
    (hp : test p r = true) (hq : q ∈ extractOrFactors p) : test q r = true := by
  unfold extractOrFactors at hq
  have hmem := SetEq.mem_eraseDups.mp (List.mem_filter.mp hq).1
  rcases List.mem_flatMap.mp hmem with ⟨d, hd, hqd⟩
  exact extractFromDisj_sound (test_of_mem_splitConjuncts hp hd) hqd

/-- Soundness of disjunction common-factor extraction: conjoining `extractOrFactors p` onto `p`
preserves exact row truth values. -/
theorem orFactor_sound (p : Pred) (r : Row) :
    test (.and p (conjoinPreds (extractOrFactors p))) r = test p r := by
  rw [test_and]
  cases hp : test p r
  · rfl
  · simp only [Bool.true_and]
    exact test_conjoinPreds_of_all fun q hq => extractOrFactors_sound hp hq

theorem orFactorPred_sound {p p' : Pred} (h : orFactorPred p = some p') (r : Row) :
    test p' r = test p r := by
  unfold orFactorPred at h
  dsimp only at h
  split at h
  · cases h
  · injection h with hp'
    subst hp'
    exact orFactor_sound p r

/-- Verified exact `Expansion` extracting implied single-column disjunctions from `OR` conjuncts
inside `.filter` and `.join .inner` nodes (`pred.or-factor`). -/
def orFactorExpansion : Expansion where
  apply _ n := match n with
    | .filter p i =>
      match orFactorPred p with
      | some p' => .keep (.filter p' i)
      | none => .keep (.filter p i)
    | .join .inner p l r =>
      match orFactorPred p with
      | some p' => .keep (.join .inner p' l r)
      | none => .keep (.join .inner p l r)
    | n => .keep n
  sound := by
    intro db g n
    cases n with
    | filter p i =>
      dsimp only
      cases hp : orFactorPred p with
      | none => rfl
      | some p' =>
        simp only [Replacement.result, Replacement.keep, List.cons_append, List.nil_append,
          tables_cons, read_cons, Node.exec]
        exact List.filter_congr fun row _ => orFactorPred_sound hp row
    | join k p l r =>
      cases k with
      | inner =>
        dsimp only
        cases hp : orFactorPred p with
        | none => rfl
        | some p' =>
          simp only [Replacement.result, Replacement.keep, List.cons_append, List.nil_append,
            tables_cons, read_cons, Node.exec, joinRows]
          exact List.filter_congr fun row _ => orFactorPred_sound hp row
      | _ => rfl
    | _ => rfl

end SummonDB.DAG
