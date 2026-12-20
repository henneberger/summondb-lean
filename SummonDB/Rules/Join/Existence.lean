import SummonDB.Rewrite.Pattern
import SummonDB.Semantics.Observation
import SummonDB.Rules.Predicate.Remap
import SummonDB.Metadata.Width

namespace SummonDB.DAG

private theorem commute (xs : Table) (p q : Row → Bool) :
    (xs.filter p).filter q = (xs.filter q).filter p := by
  rw [List.filter_filter, List.filter_filter]
  exact List.filter_congr (fun _ _ => Bool.and_comm ..)

/-! ## One-sided filter pushdown into join inputs

A filter above an inner join or an outer join may be evaluated on the corresponding
input when the predicate only reads columns of that input and the input has a certified
uniform row width (`rowWidthProperty`).  The preserved side of a LEFT join is the left
input and the preserved side of a RIGHT join is the right input; a FULL join has no
preserved side and is never reduced here.

`existPredColsFrom` / `existPredShiftDown` provide the right-side counterpart of
`predColsBelow` / `predShiftCols`: a predicate reading only columns `[w, ...)` of a
concatenation `a ++ b` with `|a| = w` can be shifted down to a predicate on `b`.
-/

/-- Columns of `e` all lie at or above `lo` (right-side counterpart of `exprColsBelow`). -/
def existExprColsFrom (lo : Nat) : Expr → Bool
  | .abs x => existExprColsFrom lo x
  | .lit _ => true
  | .col i => decide (lo ≤ i)
  | .add a b | .mul a b | .call _ a b => existExprColsFrom lo a && existExprColsFrom lo b

/-- Predicate columns all lie at or above `lo`. -/
def existPredColsFrom (lo : Nat) : Pred → Bool
  | .const _ | .unknown => true
  | .isNull a => existExprColsFrom lo a
  | .notDistinct a b | .gt a b | .eq a b => existExprColsFrom lo a && existExprColsFrom lo b
  | .and a b | .or a b => existPredColsFrom lo a && existPredColsFrom lo b
  | .neg p => existPredColsFrom lo p

/-- Shift every column reference down by `w`. -/
def existExprShiftDown (w : Nat) : Expr → Expr
  | .abs x => .abs (existExprShiftDown w x)
  | .lit v => .lit v
  | .col i => .col (i - w)
  | .add a b => .add (existExprShiftDown w a) (existExprShiftDown w b)
  | .call builtin a b => .call builtin (existExprShiftDown w a) (existExprShiftDown w b)
  | .mul a b => .mul (existExprShiftDown w a) (existExprShiftDown w b)

/-- Shift a predicate down by `w` columns (requires `existPredColsFrom w p`). -/
def existPredShiftDown (w : Nat) (p : Pred) : Pred :=
  p.mapExpr (existExprShiftDown w)

theorem existExpr_eval_shiftDown (a b : Row) :
    ∀ e : Expr, existExprColsFrom a.length e = true →
      (existExprShiftDown a.length e).eval b = e.eval (a ++ b)
  | .abs x, h => by
    simp [existExprShiftDown, Expr.eval, existExpr_eval_shiftDown a b x h]
  | .lit _, _ => rfl
  | .col i, h => by
    have hi : a.length ≤ i := of_decide_eq_true h
    simp only [existExprShiftDown, Expr.eval, Row.atCol]
    rw [List.getElem?_append_right hi]
  | .add x y, h => by
    simp only [existExprColsFrom, Bool.and_eq_true] at h
    simp [existExprShiftDown, Expr.eval,
      existExpr_eval_shiftDown a b x h.1, existExpr_eval_shiftDown a b y h.2]
  | .mul x y, h => by
    simp only [existExprColsFrom, Bool.and_eq_true] at h
    simp [existExprShiftDown, Expr.eval,
      existExpr_eval_shiftDown a b x h.1, existExpr_eval_shiftDown a b y h.2]
  | .call op x y, h => by
    simp only [existExprColsFrom, Bool.and_eq_true] at h
    simp [existExprShiftDown, Expr.eval,
      existExpr_eval_shiftDown a b x h.1, existExpr_eval_shiftDown a b y h.2]

theorem existPred_eval_shiftDown (a b : Row) :
    ∀ p : Pred, existPredColsFrom a.length p = true →
      (existPredShiftDown a.length p).eval b = p.eval (a ++ b)
  | .const _, _ => rfl
  | .unknown, _ => rfl
  | .isNull x, h => by
    simp [existPredShiftDown, Pred.mapExpr, Pred.eval, existExpr_eval_shiftDown a b x h]
  | .notDistinct x y, h => by
    simp only [existPredColsFrom, Bool.and_eq_true] at h
    simp [existPredShiftDown, Pred.mapExpr, Pred.eval,
      existExpr_eval_shiftDown a b x h.1, existExpr_eval_shiftDown a b y h.2]
  | .gt x y, h => by
    simp only [existPredColsFrom, Bool.and_eq_true] at h
    simp [existPredShiftDown, Pred.mapExpr, Pred.eval,
      existExpr_eval_shiftDown a b x h.1, existExpr_eval_shiftDown a b y h.2]
  | .eq x y, h => by
    simp only [existPredColsFrom, Bool.and_eq_true] at h
    simp [existPredShiftDown, Pred.mapExpr, Pred.eval,
      existExpr_eval_shiftDown a b x h.1, existExpr_eval_shiftDown a b y h.2]
  | .and p q, h => by
    simp only [existPredColsFrom, Bool.and_eq_true] at h
    unfold existPredShiftDown
    simp only [Pred.mapExpr, Pred.eval]
    rw [← existPred_eval_shiftDown a b p h.1, ← existPred_eval_shiftDown a b q h.2]
    rfl
  | .or p q, h => by
    simp only [existPredColsFrom, Bool.and_eq_true] at h
    unfold existPredShiftDown
    simp only [Pred.mapExpr, Pred.eval]
    rw [← existPred_eval_shiftDown a b p h.1, ← existPred_eval_shiftDown a b q h.2]
    rfl
  | .neg p, h => by
    unfold existPredShiftDown
    simp only [Pred.mapExpr, Pred.eval]
    rw [← existPred_eval_shiftDown a b p h]
    rfl

theorem existPred_test_shiftDown (a b : Row) (p : Pred)
    (h : existPredColsFrom a.length p = true) :
    test (existPredShiftDown a.length p) b = test p (a ++ b) :=
  congrArg Truth.accept (existPred_eval_shiftDown a b p h)

/-- Filtering a `flatMap` by a predicate that only depends on the outer row (`a`) collapses
the filter to the outer table. -/
private theorem exist_filter_flatMap_prefix (p : Pred) (l : Table) (F : Row → Table)
    (h : ∀ a ∈ l, ∀ x ∈ F a, test p x = test p a) :
    (l.flatMap F).filter (test p) = (l.filter (test p)).flatMap F := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    have hfa : (F a).filter (test p) = if test p a then F a else [] := by
      cases hp : test p a
      · rw [if_neg (by simp)]
        rw [List.filter_eq_nil_iff]
        intro x hx
        have hx' := h a (List.mem_cons_self ..) x hx
        rw [hx', hp]
        simp
      · rw [if_pos (by simp)]
        rw [List.filter_eq_self]
        intro x hx
        have hx' := h a (List.mem_cons_self ..) x hx
        rw [hx']
        exact hp
    have htl : (tl.flatMap F).filter (test p) =
        (tl.filter (test p)).flatMap F :=
      ih (fun a' ha' x hx => h a' (List.mem_cons_of_mem a ha') x hx)
    rw [List.flatMap_cons, List.filter_append, hfa, htl, List.filter_cons]
    cases hp : test p a <;> simp [hp]

private theorem extend_some_mem_prefix (a : Row) (w : Nat) (hits : Table) {x : Row}
    (hx : x ∈ extend a (some w) hits) : ∃ t, x = a ++ t := by
  cases hits with
  | nil =>
    simp only [extend, List.mem_singleton] at hx
    exact ⟨_, hx⟩
  | cons h hs =>
    simp only [extend, List.mem_map] at hx
    obtain ⟨b, _, rfl⟩ := hx
    exact ⟨b, rfl⟩

private theorem test_eq_of_prefix {p : Pred} {wl : Nat} (hp : predColsBelow wl p = true)
    {a x : Row} (halen : a.length = wl) (hpref : ∃ t, x = a ++ t) :
    test p x = test p a := by
  obtain ⟨t, rfl⟩ := hpref
  exact congrArg Truth.accept (pred_eval_append_left a t p (by rw [halen]; exact hp))

private theorem inner_flatMap_form (q : Pred) (l r : Table) :
    joinRows .inner q l r none =
      l.flatMap (fun a => (r.filter fun b => test q (a ++ b)).map (a ++ ·)) := by
  simp only [joinRows, List.filter_flatMap, List.filter_map]; rfl

/-- One-sided left filter pushed into the left input of an inner join. -/
theorem joinRows_inner_filter_left (q p : Pred) (l r : Table) (wl : Nat)
    (hl : ∀ a ∈ l, a.length = wl) (hp : predColsBelow wl p = true) :
    (joinRows .inner q l r none).filter (test p) =
      joinRows .inner q (l.filter (test p)) r none := by
  rw [inner_flatMap_form, inner_flatMap_form q (l.filter (test p)) r]
  rw [exist_filter_flatMap_prefix p l
    (fun a => (r.filter fun b => test q (a ++ b)).map (a ++ ·))
    (by
      intro a ha x hx
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hx
      exact test_eq_of_prefix hp (hl a ha) ⟨b, rfl⟩)]

/-- One-sided right filter pushed into the right input of an inner join. -/
theorem joinRows_inner_filter_right (q p : Pred) (l r : Table) (wl : Nat)
    (hl : ∀ a ∈ l, a.length = wl) (hp : existPredColsFrom wl p = true) :
    (joinRows .inner q l r none).filter (test p) =
      joinRows .inner q l (r.filter (test (existPredShiftDown wl p))) none := by
  rw [inner_flatMap_form, inner_flatMap_form q l (r.filter (test (existPredShiftDown wl p)))]
  rw [List.filter_flatMap]
  apply List.flatMap_congr
  intro a ha
  have hs : ∀ b : Row, test (existPredShiftDown wl p) b = test p (a ++ b) := by
    intro b
    have h1 := congrArg Truth.accept
      (existPred_eval_shiftDown a b p (by rw [hl a ha]; exact hp))
    rw [← hl a ha]
    exact h1
  simp only [List.filter_map]
  congr 1
  rw [List.filter_filter, List.filter_filter]
  apply List.filter_congr
  intro b _
  simp only [Function.comp_apply]
  rw [← hs b]
  exact Bool.and_comm ..

/-- Left filter pushed into the preserved left input of a LEFT join. -/
theorem joinRows_left_filter_left (w : Nat) (q p : Pred) (l r : Table) (wl : Nat)
    (hl : ∀ a ∈ l, a.length = wl) (hp : predColsBelow wl p = true) :
    (joinRows (.left w) q l r none).filter (test p) =
      joinRows (.left w) q (l.filter (test p)) r none := by
  have hleft : ∀ (l' : Table), joinRows (.left w) q l' r none =
      l'.flatMap (fun a =>
        extend a (some w) (limitRows none (r.filter fun b => test q (a ++ b)))) := by
    intro l'
    simp only [joinRows]
  rw [hleft l, hleft (l.filter (test p))]
  rw [exist_filter_flatMap_prefix p l
    (fun a => extend a (some w) (limitRows none (r.filter fun b => test q (a ++ b))))
    (by
      intro a ha x hx
      exact test_eq_of_prefix hp (hl a ha) (extend_some_mem_prefix a w _ hx))]

/-- Right filter pushed into the preserved right input of a RIGHT join. -/
theorem joinRows_right_filter_right (w : Nat) (q p : Pred) (l r : Table)
    (hl : ∀ a ∈ l, a.length = w) (hp : existPredColsFrom w p = true) :
    (joinRows (.right w) q l r none).filter (test p) =
      joinRows (.right w) q l (r.filter (test (existPredShiftDown w p))) none := by
  have hright : ∀ (r' : Table), joinRows (.right w) q l r' none =
      (l.flatMap fun a =>
          extend a none (limitRows none (r'.filter fun b => test q (a ++ b)))) ++
        (r'.filter fun b => !(l.any fun a => test q (a ++ b))).map
          (List.replicate w Cell.null ++ ·) := by
    intro r'
    simp only [joinRows]
  rw [hright r, hright (r.filter (test (existPredShiftDown w p)))]
  rw [List.filter_append]
  have hs : ∀ a, a ∈ l → ∀ b : Row,
      test (existPredShiftDown w p) b = test p (a ++ b) := by
    intro a ha b
    have h1 := congrArg Truth.accept
      (existPred_eval_shiftDown a b p (by rw [hl a ha]; exact hp))
    rw [← hl a ha]
    exact h1
  have hmatch :
      (l.flatMap fun a =>
          extend a none (limitRows none (r.filter fun b => test q (a ++ b)))).filter (test p) =
        l.flatMap fun a =>
          extend a none (limitRows none ((r.filter (test (existPredShiftDown w p))).filter
            fun b => test q (a ++ b))) := by
    rw [List.filter_flatMap]
    apply List.flatMap_congr
    intro a ha
    simp only [extend, limitRows]
    rw [List.filter_map]
    congr 1
    rw [List.filter_filter, List.filter_filter]
    apply List.filter_congr
    intro b _
    simp only [Function.comp_apply]
    rw [← hs a ha b]
    exact Bool.and_comm ..
  have hunmatch :
      ((r.filter fun b => !(l.any fun a => test q (a ++ b))).map
          (List.replicate w Cell.null ++ ·)).filter (test p) =
        ((r.filter (test (existPredShiftDown w p))).filter
          fun b => !(l.any fun a => test q (a ++ b))).map
          (List.replicate w Cell.null ++ ·) := by
    rw [List.filter_map]
    congr 1
    rw [List.filter_filter, List.filter_filter]
    apply List.filter_congr
    intro b _
    have hnull : test (existPredShiftDown w p) b =
        test p (List.replicate w Cell.null ++ b) := by
      have h := congrArg Truth.accept
        (existPred_eval_shiftDown (List.replicate w Cell.null) b p
          (by simpa using hp))
      simpa using h
    simp only [Function.comp_apply]
    rw [← hnull]
    exact Bool.and_comm ..
  rw [hmatch, hunmatch]

private theorem widthAt_of_read {g : Graph} {a w : Nat}
    (h : read (tabulate rowWidthProperty.derive g) a = some w) (db : DB) :
    ∀ r ∈ read (tables db g) a, r.length = w :=
  fun r hr => (rowWidthProperty.correct db trivial g a) w h r hr

/-- Filter pushdown into join inputs, including the certified-width preserved sides of
outer joins (`left` keeps the left input, `right` keeps the right input) and both
one-sided inputs of `inner` joins. `full` joins have no preserved side and are left
alone. Existing existence pushdown (`semi`/`anti`) is retained unchanged. -/
def filterThroughJoin : Expansion where
  apply g n := match n with
    | .filter p i =>
      match prior g i with
      | .join .semi q a b => ⟨[.join .semi q 0 (b+1), .filter p a], 0⟩
      | .join .anti q a b => ⟨[.join .anti q 0 (b+1), .filter p a], 0⟩
      | .correlate .semi q f a b => ⟨[.correlate .semi q f 0 (b+1), .filter p a], 0⟩
      | .correlate .anti q f a b => ⟨[.correlate .anti q f 0 (b+1), .filter p a], 0⟩
      | .join .inner q a b =>
        match read (tabulate rowWidthProperty.derive g) a with
        | some wl =>
          if predColsBelow wl p then
            ⟨[.join .inner q 0 (b+1), .filter p a], 0⟩
          else if existPredColsFrom wl p then
            ⟨[.join .inner q (a+1) 0, .filter (existPredShiftDown wl p) b], 0⟩
          else .keep n
        | none => .keep n
      | .join (.left w) q a b =>
        match read (tabulate rowWidthProperty.derive g) a with
        | some wl =>
          if predColsBelow wl p then
            ⟨[.join (.left w) q 0 (b+1), .filter p a], 0⟩
          else .keep n
        | none => .keep n
      | .join (.right w) q a b =>
        if read (tabulate rowWidthProperty.derive g) a = some w then
          if existPredColsFrom w p then
            ⟨[.join (.right w) q (a+1) 0, .filter (existPredShiftDown w p) b], 0⟩
          else .keep n
        else .keep n
      | _ => .keep n
    | _ => .keep n
  sound := by
    intro db g n
    cases n with
    | filter p i =>
      dsimp only
      cases hi : prior g i with
      | join kind q a b =>
        cases kind with
        | semi =>
          have hnode := (prior_exec db g i).symm
          rw [hi] at hnode
          change joinRows .semi q ((read (tables db g) a).filter (test p)) (read (tables db g) b) =
            (read (tables db g) i).filter (test p)
          rw [hnode]
          simp only [Node.exec, joinRows, limitRows]
          exact commute (read (tables db g) a) (test p) _
        | anti =>
          have hnode := (prior_exec db g i).symm
          rw [hi] at hnode
          change joinRows .anti q ((read (tables db g) a).filter (test p)) (read (tables db g) b) =
            (read (tables db g) i).filter (test p)
          rw [hnode]
          simp only [Node.exec, joinRows, limitRows]
          exact commute (read (tables db g) a) (test p) _
        | inner =>
          dsimp only
          split
          · next wl hw =>
            split
            · next hp =>
              have hnode := (prior_exec db g i).symm
              rw [hi] at hnode
              change joinRows .inner q ((read (tables db g) a).filter (test p)) (read (tables db g) b) =
                (read (tables db g) i).filter (test p)
              rw [hnode]
              exact (joinRows_inner_filter_left q p (read (tables db g) a) (read (tables db g) b)
                wl (widthAt_of_read hw db) hp).symm
            · split
              · next hp =>
                have hnode := (prior_exec db g i).symm
                rw [hi] at hnode
                change joinRows .inner q (read (tables db g) a)
                    ((read (tables db g) b).filter (test (existPredShiftDown wl p))) =
                  (read (tables db g) i).filter (test p)
                rw [hnode]
                exact (joinRows_inner_filter_right q p (read (tables db g) a) (read (tables db g) b)
                  wl (widthAt_of_read hw db) hp).symm
              · rfl
          · rfl
        | left w =>
          dsimp only
          split
          · next wl hw =>
            split
            · next hp =>
              have hnode := (prior_exec db g i).symm
              rw [hi] at hnode
              change joinRows (.left w) q ((read (tables db g) a).filter (test p))
                  (read (tables db g) b) =
                (read (tables db g) i).filter (test p)
              rw [hnode]
              exact (joinRows_left_filter_left w q p (read (tables db g) a) (read (tables db g) b)
                wl (widthAt_of_read hw db) hp).symm
            · rfl
          · rfl
        | right w =>
          dsimp only
          split
          · next hw =>
            split
            · next hp =>
              have hnode := (prior_exec db g i).symm
              rw [hi] at hnode
              change joinRows (.right w) q (read (tables db g) a)
                  ((read (tables db g) b).filter (test (existPredShiftDown w p))) =
                (read (tables db g) i).filter (test p)
              rw [hnode]
              exact (joinRows_right_filter_right w q p (read (tables db g) a) (read (tables db g) b)
                (widthAt_of_read hw db) hp).symm
            · rfl
          · rfl
        | full u v => rfl
      | correlate kind q f a b =>
        cases kind with
        | semi =>
          have hnode := (prior_exec db g i).symm
          rw [hi] at hnode
          change joinRows .semi q ((read (tables db g) a).filter (test p)) (read (tables db g) b) f =
            (read (tables db g) i).filter (test p)
          rw [hnode]
          simp only [Node.exec, joinRows, limitRows]
          exact commute (read (tables db g) a) (test p) _
        | anti =>
          have hnode := (prior_exec db g i).symm
          rw [hi] at hnode
          change joinRows .anti q ((read (tables db g) a).filter (test p)) (read (tables db g) b) f =
            (read (tables db g) i).filter (test p)
          rw [hnode]
          simp only [Node.exec, joinRows, limitRows]
          exact commute (read (tables db g) a) (test p) _
        | _ => rfl
      | _ => rfl
    | _ => rfl

def filterThroughExistence : FilterRule where
  match? p
    | .join .semi q i j => some [.join .semi q 0 (j+1), .filter p i]
    | .join .anti q i j => some [.join .anti q 0 (j+1), .filter p i]
    | .correlate .semi q f i j => some [.correlate .semi q f 0 (j+1), .filter p i]
    | .correlate .anti q f i j => some [.correlate .anti q f 0 (j+1), .filter p i]
    | _ => none
  sound := by
    intro p n out h db g
    cases n <;> try simp at h
    case join k q i j =>
      cases k <;> simp at h <;> subst out <;>
        exact commute (read (tables db g) i) (test p) _
    case correlate k q f i j =>
      cases k <;> simp at h <;> subst out <;>
        exact commute (read (tables db g) i) (test p) _

theorem existence_drop_distinct (k : JoinKind) (hk : k = .semi ∨ k = .anti)
    (p : Pred) (l r : Table) :
    joinRows k p l r = joinRows k p l r.eraseDups := by
  have h (a : Row) := (SetEq.filter (fun b => test p (a ++ b))
    (SetEq.eraseDups_self r)).isEmpty_eq
  rcases hk with rfl | rfl <;> simp only [joinRows, limitRows, h]

def dropExistenceDistinct : Expansion where
  apply g n := match n with
    | .join k p i j =>
      if k = .semi ∨ k = .anti then
        match prior g j with
        | .union false a b => ⟨[.join k p (i+1) 0, .union true a b], 0⟩
        | _ => .keep n
      else .keep n
    | _ => .keep n
  sound := by
    intro db g n
    cases n with
    | join k p i j =>
      dsimp only
      split
      · next hk =>
        have hj := (prior_exec db g j).symm
        cases h : prior g j with
        | union all a b =>
          cases all with
          | true => rfl
          | false =>
            rw [h] at hj
            change joinRows k p (read (tables db g) i)
              (read (tables db g) a ++ read (tables db g) b) =
              joinRows k p (read (tables db g) i) (read (tables db g) j)
            rw [hj]
            exact existence_drop_distinct k hk p _ _
        | _ => rfl
      · rfl
    | _ => rfl

end SummonDB.DAG
