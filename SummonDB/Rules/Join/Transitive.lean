import SummonDB.Metadata.Width
import SummonDB.Rules.Predicate.Remap
import SummonDB.Semantics.NullLaws
import SummonDB.Rewrite.Expansion

namespace SummonDB.DAG

/-!
# Transitive Filter Placement Across Inner Joins

Given an inner join `join .inner p i j` where:
1. `l` has certified uniform row width `wl`,
2. `p` contains a cross-side equi-join conjunct `col cL = col (wl + cR)` (or symmetric), and
3. `p` contains a single-column filter conjunct `q` on `col cL` (resp. `col (wl + cR)`),

we derive the implied filter `qR` on the right input `col cR` (resp. `qL` on `col cL`) and
place it directly below the join, preserving exact row order, multiplicities, and schema.
3-valued NULL semantics are respected because `test (.eq a b) r = true` guarantees both sides
are equal and non-NULL.
-/

/-! ## 1. Single-Column Predicate Inspection and Substitution -/

def exprOnlyCol (c : Nat) : Expr → Bool
  | .lit _ => true
  | .col k => k == c
  | .abs x => exprOnlyCol c x
  | .add a b | .mul a b | .call _ a b => exprOnlyCol c a && exprOnlyCol c b

def predOnlyCol (c : Nat) : Pred → Bool
  | .const _ | .unknown => true
  | .isNull a => exprOnlyCol c a
  | .notDistinct a b | .gt a b | .eq a b => exprOnlyCol c a && exprOnlyCol c b
  | .and a b | .or a b => predOnlyCol c a && predOnlyCol c b
  | .neg p => predOnlyCol c p

def exprReplaceCol (src dst : Nat) : Expr → Expr
  | .lit v => .lit v
  | .col k => if k == src then .col dst else .col k
  | .abs x => .abs (exprReplaceCol src dst x)
  | .add a b => .add (exprReplaceCol src dst a) (exprReplaceCol src dst b)
  | .call builtin a b => .call builtin (exprReplaceCol src dst a) (exprReplaceCol src dst b)
  | .mul a b => .mul (exprReplaceCol src dst a) (exprReplaceCol src dst b)

def predReplaceCol (src dst : Nat) (p : Pred) : Pred :=
  p.mapExpr (exprReplaceCol src dst)

theorem exprReplaceCol_eval {src dst : Nat} {r₁ r₂ : Row}
    (heq : Row.atCol r₁ src = Row.atCol r₂ dst) :
    ∀ e : Expr, exprOnlyCol src e = true →
      (exprReplaceCol src dst e).eval r₂ = e.eval r₁
  | .lit _, _ => rfl
  | .col k, h => by
    simp only [exprOnlyCol, beq_iff_eq] at h
    subst h
    simp [exprReplaceCol, Expr.eval, heq]
  | .abs x, h => by
    simp [exprReplaceCol, Expr.eval, exprReplaceCol_eval heq x h]
  | .add a b, h => by
    simp only [exprOnlyCol, Bool.and_eq_true] at h
    simp [exprReplaceCol, Expr.eval, exprReplaceCol_eval heq a h.1, exprReplaceCol_eval heq b h.2]
  | .call builtin a b, h => by
    simp only [exprOnlyCol, Bool.and_eq_true] at h
    simp [exprReplaceCol, Expr.eval, exprReplaceCol_eval heq a h.1, exprReplaceCol_eval heq b h.2]
  | .mul a b, h => by
    simp only [exprOnlyCol, Bool.and_eq_true] at h
    simp [exprReplaceCol, Expr.eval, exprReplaceCol_eval heq a h.1, exprReplaceCol_eval heq b h.2]

theorem predReplaceCol_eval {src dst : Nat} {r₁ r₂ : Row}
    (heq : Row.atCol r₁ src = Row.atCol r₂ dst) :
    ∀ p : Pred, predOnlyCol src p = true →
      (predReplaceCol src dst p).eval r₂ = p.eval r₁
  | .const _, _ => rfl
  | .unknown, _ => rfl
  | .isNull a, h => by
    simp [predReplaceCol, Pred.mapExpr, Pred.eval, exprReplaceCol_eval heq a h]
  | .notDistinct a b, h => by
    simp only [predOnlyCol, Bool.and_eq_true] at h
    simp [predReplaceCol, Pred.mapExpr, Pred.eval,
      exprReplaceCol_eval heq a h.1, exprReplaceCol_eval heq b h.2]
  | .gt a b, h => by
    simp only [predOnlyCol, Bool.and_eq_true] at h
    simp [predReplaceCol, Pred.mapExpr, Pred.eval,
      exprReplaceCol_eval heq a h.1, exprReplaceCol_eval heq b h.2]
  | .eq a b, h => by
    simp only [predOnlyCol, Bool.and_eq_true] at h
    simp [predReplaceCol, Pred.mapExpr, Pred.eval,
      exprReplaceCol_eval heq a h.1, exprReplaceCol_eval heq b h.2]
  | .and a b, h => by
    simp only [predOnlyCol, Bool.and_eq_true] at h
    unfold predReplaceCol
    simp only [Pred.mapExpr, Pred.eval]
    rw [← predReplaceCol_eval heq a h.1, ← predReplaceCol_eval heq b h.2]
    rfl
  | .or a b, h => by
    simp only [predOnlyCol, Bool.and_eq_true] at h
    unfold predReplaceCol
    simp only [Pred.mapExpr, Pred.eval]
    rw [← predReplaceCol_eval heq a h.1, ← predReplaceCol_eval heq b h.2]
    rfl
  | .neg p, h => by
    unfold predReplaceCol
    simp only [Pred.mapExpr, Pred.eval]
    rw [← predReplaceCol_eval heq p h]
    rfl

theorem predReplaceCol_test {src dst : Nat} {r₁ r₂ : Row}
    (heq : Row.atCol r₁ src = Row.atCol r₂ dst)
    (p : Pred) (h : predOnlyCol src p = true) :
    test (predReplaceCol src dst p) r₂ = test p r₁ :=
  congrArg Truth.accept (predReplaceCol_eval heq p h)

/-! ## 2. Conjunct Extraction and Exact Filter Placement Theorems -/

def joinSplitConjuncts : Pred → List Pred
  | .and a b => joinSplitConjuncts a ++ joinSplitConjuncts b
  | p => [p]

theorem test_of_mem_joinSplitConjuncts {p q : Pred} {r : Row}
    (hq : q ∈ joinSplitConjuncts p) (hp : test p r = true) : test q r = true := by
  induction p with
  | and a b iha ihb =>
    simp only [test_and, Bool.and_eq_true] at hp
    simp only [joinSplitConjuncts, List.mem_append] at hq
    rcases hq with ha | hb
    · exact iha ha hp.1
    · exact ihb hb hp.2
  | _ =>
    simp only [joinSplitConjuncts, List.mem_singleton] at hq
    subst hq; exact hp

/-- Adding an implied filter `qR` on the right input of an inner join preserves exact output. -/
theorem joinRows_inner_add_right_filter (p qR : Pred) (l r : Table)
    (himp : ∀ a ∈ l, ∀ b ∈ r, test p (a ++ b) = true → test qR b = true) :
    joinRows .inner p l (r.filter (test qR)) none = joinRows .inner p l r none := by
  have hinner : ∀ l' r', joinRows .inner p l' r' none =
      l'.flatMap fun a => (r'.filter fun b => test p (a ++ b)).map (a ++ ·) := fun _ _ => by
    simp only [joinRows, List.filter_flatMap, List.filter_map]; rfl
  rw [hinner, hinner]
  apply List.flatMap_congr
  intro a ha
  congr 1
  rw [List.filter_filter]
  apply List.filter_congr
  intro b hb
  cases hv : test p (a ++ b)
  · simp
  · simp [himp a ha b hb hv]

/-- Adding an implied filter `qL` on the left input of an inner join preserves exact output. -/
theorem joinRows_inner_add_left_filter (p qL : Pred) (l r : Table)
    (himp : ∀ a ∈ l, ∀ b ∈ r, test p (a ++ b) = true → test qL a = true) :
    joinRows .inner p (l.filter (test qL)) r none = joinRows .inner p l r none := by
  have hinner : ∀ l' r', joinRows .inner p l' r' none =
      l'.flatMap fun a => (r'.filter fun b => test p (a ++ b)).map (a ++ ·) := fun _ _ => by
    simp only [joinRows, List.filter_flatMap, List.filter_map]; rfl
  rw [hinner, hinner]
  induction l with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.filter_cons, List.flatMap_cons]
    have hih := ih (fun x hx b hb hp => himp x (List.mem_cons_of_mem a hx) b hb hp)
    cases hq : test qL a with
    | true =>
      simp only [↓reduceIte, List.flatMap_cons, hih]
    | false =>
      have hnil : r.filter (fun b => test p (a ++ b)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro b hb
        cases hv : test p (a ++ b)
        · simp
        · have := himp a (List.mem_cons_self ..) b hb hv
          rw [hq] at this; cases this
      simp [hnil, hih]

/-! ## 3. Cross-Side Equality Detection and Transitive Derivation -/

/-- Extract cross-side equality pairs `(cL, cR)` where `cL < wl` and `cR` is 0-indexed on the right. -/
def extractCrossEqs (wl : Nat) (p : Pred) : List (Nat × Nat) :=
  (joinSplitConjuncts p).filterMap fun c =>
    match c with
    | .eq (.col x) (.col y) =>
      if x < wl && wl ≤ y then some (x, y - wl)
      else if y < wl && wl ≤ x then some (y, x - wl)
      else none
    | _ => none

theorem extractCrossEqs_sound {wl cL cR : Nat} {p : Pred} {a b : Row}
    (halen : a.length = wl)
    (hmem : (cL, cR) ∈ extractCrossEqs wl p)
    (hp : test p (a ++ b) = true) :
    cL < wl ∧ Row.atCol a cL = Row.atCol b cR := by
  unfold extractCrossEqs at hmem
  rw [List.mem_filterMap] at hmem
  rcases hmem with ⟨c, hc, hsome⟩
  have htc : test c (a ++ b) = true := test_of_mem_joinSplitConjuncts hc hp
  cases c with
  | eq e1 e2 =>
    cases e1 with
    | col x =>
      cases e2 with
      | col y =>
        dsimp only at hsome
        have heval := (Pred.eq_spec (a ++ b) (.col x) (.col y)).mp ((Pred.test_eq_true_iff _ _).mp htc)
        simp only [Expr.eval, Row.atCol] at heval
        split at hsome
        · next hxy =>
          simp only [Option.some.injEq, Prod.mk.injEq] at hsome
          rcases hsome with ⟨rfl, rfl⟩
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hxy
          refine ⟨hxy.1, ?_⟩
          have h1 : (a ++ b)[x]? = a[x]? := List.getElem?_append_left (halen ▸ hxy.1)
          have h2 : (a ++ b)[y]? = b[y - wl]? := by
            rw [List.getElem?_append_right (halen ▸ hxy.2), halen]
          simpa [Row.atCol, h1, h2] using heval.2
        · split at hsome
          · next hyx =>
            simp only [Option.some.injEq, Prod.mk.injEq] at hsome
            rcases hsome with ⟨rfl, rfl⟩
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hyx
            refine ⟨hyx.1, ?_⟩
            have h1 : (a ++ b)[y]? = a[y]? := List.getElem?_append_left (halen ▸ hyx.1)
            have h2 : (a ++ b)[x]? = b[x - wl]? := by
              rw [List.getElem?_append_right (halen ▸ hyx.2), halen]
            simpa [Row.atCol, h1, h2] using heval.2.symm
          · cases hsome
      | _ => cases hsome
    | _ => cases hsome
  | _ => cases hsome

/-- Find the first non-trivial single-column conjunct on `cL` and translate it to `cR` on the right. -/
def deriveRightTransitiveFilter (wl : Nat) (p : Pred) : Option Pred :=
  let eqs := extractCrossEqs wl p
  let cs := joinSplitConjuncts p
  eqs.findSome? fun (cL, cR) =>
    cs.findSome? fun q =>
      if q != .const true && predOnlyCol cL q then
        some (predReplaceCol cL cR q)
      else none

theorem deriveRightTransitiveFilter_sound {wl : Nat} {p qR : Pred} {a b : Row}
    (halen : a.length = wl)
    (hder : deriveRightTransitiveFilter wl p = some qR)
    (hp : test p (a ++ b) = true) :
    test qR b = true := by
  unfold deriveRightTransitiveFilter at hder
  rw [List.findSome?_eq_some_iff] at hder
  rcases hder with ⟨l₁, ⟨cL, cR⟩, l₂, heqs, hinner, _⟩
  have hmem_eq : (cL, cR) ∈ extractCrossEqs wl p := by rw [heqs]; simp
  obtain ⟨hcL, heq_col⟩ := extractCrossEqs_sound halen hmem_eq hp
  rw [List.findSome?_eq_some_iff] at hinner
  rcases hinner with ⟨m₁, q, m₂, hcs, hqsome, _⟩
  have hmem_q : q ∈ joinSplitConjuncts p := by rw [hcs]; simp
  split at hqsome
  · next hcond =>
    simp only [Option.some.injEq] at hqsome
    subst hqsome
    simp only [Bool.and_eq_true] at hcond
    have hq_ab : test q (a ++ b) = true := test_of_mem_joinSplitConjuncts hmem_q hp
    have heq_a : Row.atCol (a ++ b) cL = Row.atCol b cR := by
      simp only [Row.atCol, List.getElem?_append_left (halen ▸ hcL)]
      exact heq_col
    rw [predReplaceCol_test heq_a q hcond.2, hq_ab]
  · cases hqsome

private def widthAt (g : Graph) (idx : Nat) : Option Nat :=
  read (tabulate rowWidthProperty.derive g) idx

/-- Expansion placing a transitively derived filter onto the right input of an inner join
(guarded against re-applying if the right child is already filtered by `qR`). -/
def transitiveFilterExpansion : Expansion where
  apply g n := match n with
    | .join .inner p i j =>
      match widthAt g i with
      | some wl =>
        match deriveRightTransitiveFilter wl p with
        | some qR =>
          match prior g j with
          | .filter q' _ =>
            if q' == qR then .keep n
            else ⟨[.join .inner p (i + 1) 0, .filter qR j], 0⟩
          | _ => ⟨[.join .inner p (i + 1) 0, .filter qR j], 0⟩
        | none => .keep n
      | none => .keep n
    | _ => .keep n
  sound := by
    intro db g n
    cases n with
    | join k p i j =>
      cases k with
      | inner =>
        dsimp only
        cases hw : widthAt g i with
        | none => rfl
        | some wl =>
          dsimp only
          cases hd : deriveRightTransitiveFilter wl p with
          | none => rfl
          | some qR =>
            have hok : Replacement.result ⟨[.join .inner p (i + 1) 0, .filter qR j], 0⟩ db g =
                joinRows .inner p (read (tables db g) i) (read (tables db g) j) none := by
              simp only [Replacement.result, List.cons_append, List.nil_append,
                tables_cons, read_cons, Node.exec]
              exact joinRows_inner_add_right_filter p qR _ _ fun a ha b _ hp =>
                deriveRightTransitiveFilter_sound
                  (rowWidthProperty.correct db trivial g i wl hw a ha) hd hp
            cases prior g j with
            | filter q' _ =>
              dsimp only
              split
              · rfl
              · exact hok
            | _ => exact hok
      | _ => rfl
    | _ => rfl

def transitiveFilterPass : Pass := transitiveFilterExpansion.toPass "join.transitive-filter"

end SummonDB.DAG
