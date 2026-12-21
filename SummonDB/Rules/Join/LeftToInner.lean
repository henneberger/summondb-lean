import SummonDB.Semantics.NullLaws
import SummonDB.Rules.Predicate.Remap
import SummonDB.Metadata.Width
import SummonDB.Metadata.Properties.MatchBounds
import SummonDB.Rewrite.Expansion

namespace SummonDB.DAG

/-!
# Left-Join to Inner-Join Reduction and Left-Join Filter Pushdown

Two exact (`=`) order-preserving rewrites over `LEFT JOIN (.left rw)` guarded by certified
left-input uniform row width (`rowWidthProperty`):

1. `join.left-to-inner` (`leftToInnerExpansion`):
   Converts `.filter p (.join (.left rw) q l r)` into `.filter p (.join .inner q l r)` whenever
   `predNullRejectsRight lw p = true`, guaranteeing that every right-NULL-padded row is rejected.
2. `pred.push-left-join` (`pushFilterLeftJoinExpansion`):
   Splits conjuncts of `p` into left-only conjuncts (`predColsBelow lw`) and residual conjuncts,
   pushing the left-only conjuncts below the preserved left input of `.join (.left rw) q l r`.
-/

/-! ## 1. Right-Side NULL-Rejection Analysis -/

/-- Checks whether an expression references any column index `i ≥ lw`. -/
def exprHasColGe (lw : Nat) : Expr → Bool
  | .col i => decide (lw ≤ i)
  | .lit _ => false
  | .abs e => exprHasColGe lw e
  | .add a b | .mul a b | .call _ a b => exprHasColGe lw a || exprHasColGe lw b

/-- Checks whether an expression is guaranteed to evaluate to `.null` whenever every column
at index `i ≥ lw` is `.null` (including out-of-bounds columns). -/
def exprStrictOnRight (lw : Nat) : Expr → Bool
  | .col i => decide (lw ≤ i)
  | .lit _ => false
  | .abs e => exprStrictOnRight lw e
  | .add a b | .mul a b => exprStrictOnRight lw a || exprStrictOnRight lw b
  | .call _ _ _ => false

/-- Alias for `exprStrictOnRight`. -/
abbrev exprNullRejectsRight (lw : Nat) : Expr → Bool :=
  exprStrictOnRight lw

/-- Checks whether a predicate is guaranteed to fail `test` (`false` or `unknown`) whenever
every column at index `i ≥ lw` is `.null`. -/
def predNullRejectsRight (lw : Nat) : Pred → Bool
  | .eq a b | .gt a b => exprStrictOnRight lw a || exprStrictOnRight lw b
  | .and p q => predNullRejectsRight lw p || predNullRejectsRight lw q
  | .or p q => predNullRejectsRight lw p && predNullRejectsRight lw q
  | .neg (.isNull e) => exprStrictOnRight lw e
  | _ => false

private theorem atCol_append_replicate_null {lw rw i : Nat} {a b : Row}
    (ha : a.length = lw) (hb : b = List.replicate rw Cell.null) (hi : lw ≤ i) :
    Row.atCol (a ++ b) i = .null := by
  subst hb
  simp only [Row.atCol]
  rw [List.getElem?_append_right (by omega)]
  by_cases hlt : i - a.length < rw
  · simp [hlt]
  · have hge : (List.replicate rw Cell.null).length ≤ i - a.length := by
      simp only [List.length_replicate]; omega
    simp [List.getElem?_eq_none hge]

theorem exprStrictOnRight_sound {lw rw : Nat} {a b : Row}
    (ha : a.length = lw) (hb : b = List.replicate rw Cell.null) :
    ∀ e : Expr, exprStrictOnRight lw e = true → e.eval (a ++ b) = .null
  | .col i, h => by
    simp only [exprStrictOnRight, decide_eq_true_eq] at h
    exact atCol_append_replicate_null ha hb h
  | .lit _, h => by cases h
  | .abs e, h => by
    simp [Expr.eval, exprStrictOnRight_sound ha hb e h]
  | .add x y, h => by
    simp only [exprStrictOnRight, Bool.or_eq_true] at h
    rcases h with hx | hy
    · simp [Expr.eval, exprStrictOnRight_sound ha hb x hx]
    · simp [Expr.eval, exprStrictOnRight_sound ha hb y hy]
  | .mul x y, h => by
    simp only [exprStrictOnRight, Bool.or_eq_true] at h
    rcases h with hx | hy
    · simp [Expr.eval, exprStrictOnRight_sound ha hb x hx]
    · simp [Expr.eval, exprStrictOnRight_sound ha hb y hy]
  | .call _ _ _, h => by cases h

theorem predNullRejectsRight_sound {lw rw : Nat} {a b : Row}
    (ha : a.length = lw) (hb : b = List.replicate rw Cell.null) :
    ∀ p : Pred, predNullRejectsRight lw p = true → test p (a ++ b) = false
  | .eq x y, h => by
    simp only [predNullRejectsRight, Bool.or_eq_true] at h
    rcases h with hx | hy
    · simp [test, Pred.eval, exprStrictOnRight_sound ha hb x hx]
    · simp [test, Pred.eval, exprStrictOnRight_sound ha hb y hy]
  | .gt x y, h => by
    simp only [predNullRejectsRight, Bool.or_eq_true] at h
    rcases h with hx | hy
    · simp [test, Pred.eval, exprStrictOnRight_sound ha hb x hx]
    · simp [test, Pred.eval, exprStrictOnRight_sound ha hb y hy]
  | .and p q, h => by
    simp only [predNullRejectsRight, Bool.or_eq_true] at h
    rcases h with hp | hq
    · simp [test_and, predNullRejectsRight_sound ha hb p hp]
    · simp [test_and, predNullRejectsRight_sound ha hb q hq]
  | .or p q, h => by
    simp only [predNullRejectsRight, Bool.and_eq_true] at h
    simp [Pred.test_or, predNullRejectsRight_sound ha hb p h.1,
      predNullRejectsRight_sound ha hb q h.2]
  | .neg (.isNull e), h => by
    simp only [predNullRejectsRight] at h
    simp [test, Pred.eval, exprStrictOnRight_sound ha hb e h, Truth.neg, Truth.accept]
  | .const _, h | .unknown, h | .isNull _, h | .notDistinct _ _, h
  | .neg (.const _), h | .neg .unknown, h | .neg (.notDistinct _ _), h
  | .neg (.gt _ _), h | .neg (.eq _ _), h | .neg (.and _ _), h
  | .neg (.or _ _), h | .neg (.neg _), h => by
    simp [predNullRejectsRight] at h

/-! ## 2. Rule 1: `join.left-to-inner` -/

private theorem joinRows_inner_flatMap (q : Pred) (l r : Table) :
    joinRows .inner q l r none =
      l.flatMap fun a => (r.filter fun b => test q (a ++ b)).map (a ++ ·) := by
  simp only [joinRows, List.filter_flatMap, List.filter_map]
  rfl

private theorem extend_some_filter_eq_map (a : Row) (rw : Nat) (hits : Table) (p : Pred)
    (hrej : test p (a ++ List.replicate rw .null) = false) :
    (extend a (some rw) hits).filter (test p) = (hits.map (a ++ ·)).filter (test p) := by
  cases hits with
  | nil => simp [extend, hrej]
  | cons _ _ => rfl

/-- Exact order-preserving `LEFT JOIN` to `INNER JOIN` under a right-NULL-rejecting filter. -/
theorem filter_leftJoin_eq_innerJoin {lw rw : Nat} (p q : Pred) (l r : Table)
    (hl : ∀ a ∈ l, a.length = lw) (hrej : predNullRejectsRight lw p = true) :
    (joinRows (.left rw) q l r none).filter (test p) =
      (joinRows .inner q l r none).filter (test p) := by
  rw [joinRows_inner_flatMap]
  simp only [joinRows, limitRows, List.filter_flatMap]
  apply List.flatMap_congr
  intro a ha
  exact extend_some_filter_eq_map a rw _ p
    (predNullRejectsRight_sound (hl a ha) rfl p hrej)

private theorem result_filter_join (db : DB) (g : Graph) (p : Pred) (k : JoinKind)
    (q : Pred) (l r : Nat) :
    Replacement.result ⟨[.filter p 0, .join k q l r], 0⟩ db g =
      (joinRows k q (read (tables db g) l) (read (tables db g) r)).filter (test p) := by
  simp [Replacement.result, List.cons_append, List.nil_append, tables_cons, read, Node.exec]

private theorem result_calc_join (db : DB) (g : Graph) (p : Pred) (es : List Expr) (k : JoinKind)
    (q : Pred) (l r : Nat) :
    Replacement.result ⟨[.calc p es 0, .join k q l r], 0⟩ db g =
      ((joinRows k q (read (tables db g) l) (read (tables db g) r)).filter (test p)).map
        (project es) := by
  simp [Replacement.result, List.cons_append, List.nil_append, tables_cons, read, Node.exec]

/-- Certified exact `Expansion` for `join.left-to-inner` (handles both `.filter` and `.calc`). -/
def leftToInnerExpansion : Expansion where
  apply g n := match n with
    | .filter p i =>
      match prior g i with
      | .join (.left rw) q l r =>
        match read (tabulate rowWidthProperty.derive g) l with
        | some lw =>
          if predNullRejectsRight lw p then
            ⟨[.filter p 0, .join .inner q l r], 0⟩
          else .keep n
        | none => .keep n
      | _ => .keep n
    | .calc p es i =>
      match prior g i with
      | .join (.left rw) q l r =>
        match read (tabulate rowWidthProperty.derive g) l with
        | some lw =>
          if predNullRejectsRight lw p then
            ⟨[.calc p es 0, .join .inner q l r], 0⟩
          else .keep n
        | none => .keep n
      | _ => .keep n
    | _ => .keep n
  sound := by
    intro db g n
    cases n with
    | filter p i =>
      dsimp only
      have hprior : read (tables db g) i =
          (prior g i).exec db (read (tables db g)) := (prior_exec db g i).symm
      cases hp : prior g i with
      | join k q l r =>
        rw [hp] at hprior
        cases k with
        | left rw =>
          dsimp only
          cases hw : read (tabulate rowWidthProperty.derive g) l with
          | none => rfl
          | some lw =>
            dsimp only
            split
            · next hrej =>
              rw [result_filter_join]
              simp only [Node.exec, hprior]
              exact (filter_leftJoin_eq_innerJoin p q _ _
                (rowWidthProperty.correct db trivial g l lw hw) hrej).symm
            · rfl
        | inner | semi | anti | right _ | full _ _ => rfl
      | _ => rfl
    | «calc» p es i =>
      dsimp only
      have hprior : read (tables db g) i =
          (prior g i).exec db (read (tables db g)) := (prior_exec db g i).symm
      cases hp : prior g i with
      | join k q l r =>
        rw [hp] at hprior
        cases k with
        | left rw =>
          dsimp only
          cases hw : read (tabulate rowWidthProperty.derive g) l with
          | none => rfl
          | some lw =>
            dsimp only
            split
            · next hrej =>
              rw [result_calc_join]
              simp only [Node.exec, hprior]
              exact congrArg (List.map (project es))
                (filter_leftJoin_eq_innerJoin p q _ _
                  (rowWidthProperty.correct db trivial g l lw hw) hrej).symm
            · rfl
        | inner | semi | anti | right _ | full _ _ => rfl
      | _ => rfl
    | _ => rfl

/-! ## 3. Rule 2: `pred.push-left-join` -/

/-- Recombine a list of conjuncts into a single predicate (`[]` becomes `.const true`). -/
def conjoinPreds : List Pred → Pred
  | [] => .const true
  | [p] => p
  | p :: ps => .and p (conjoinPreds ps)

private theorem test_conjoinPreds_cons (p : Pred) (ps : List Pred) (row : Row) :
    test (conjoinPreds (p :: ps)) row = (test p row && test (conjoinPreds ps) row) := by
  cases ps with
  | nil => simp [conjoinPreds, test, Pred.eval, Truth.accept]
  | cons q qs => simp [conjoinPreds, test_and]

private theorem test_conjoinPreds_append (ps qs : List Pred) (row : Row) :
    test (conjoinPreds (ps ++ qs)) row =
      (test (conjoinPreds ps) row && test (conjoinPreds qs) row) := by
  induction ps with
  | nil => simp [conjoinPreds, test, Pred.eval, Truth.accept]
  | cons p ps ih =>
    simp only [List.cons_append, test_conjoinPreds_cons, ih, Bool.and_assoc]

private theorem test_conjoinPreds_splitConjuncts (p : Pred) (row : Row) :
    test (conjoinPreds (splitConjuncts p)) row = test p row := by
  induction p with
  | and a b iha ihb =>
    simp only [splitConjuncts, test_conjoinPreds_append, iha, ihb, test_and]
  | _ => rfl

private theorem test_conjoinPreds_partition (f : Pred → Bool) (cs : List Pred) (row : Row) :
    (test (conjoinPreds (cs.partition f).1) row &&
      test (conjoinPreds (cs.partition f).2) row) =
      test (conjoinPreds cs) row := by
  rw [List.partition_eq_filter_filter]
  dsimp only
  induction cs with
  | nil => simp [conjoinPreds, test, Pred.eval, Truth.accept]
  | cons c cs ih =>
    cases hfc : f c with
    | true =>
      simp only [List.filter_cons, Function.comp_apply, hfc, ↓reduceIte, Bool.not_true,
        Bool.false_eq_true, test_conjoinPreds_cons, Bool.and_assoc, ih]
    | false =>
      simp only [List.filter_cons, Function.comp_apply, hfc, Bool.false_eq_true, ↓reduceIte,
        Bool.not_false, test_conjoinPreds_cons]
      rw [Bool.and_left_comm, ih]

private theorem predColsBelow_conjoinPreds (lw : Nat) :
    ∀ cs : List Pred, (∀ c ∈ cs, predColsBelow lw c = true) →
      predColsBelow lw (conjoinPreds cs) = true
  | [], _ => rfl
  | [c], h => h c (by simp)
  | c :: d :: ds, h => by
    simp only [conjoinPreds, predColsBelow, Bool.and_eq_true]
    exact ⟨h c (by simp),
      predColsBelow_conjoinPreds lw (d :: ds) (fun x hx => h x (List.mem_cons_of_mem c hx))⟩

private theorem filter_flatMap_prefix (p : Pred) (l : Table) (f : Row → Table)
    (h : ∀ a ∈ l, ∀ x ∈ f a, test p x = test p a) :
    (l.flatMap f).filter (test p) = (l.filter (test p)).flatMap f := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    have hfa : (f a).filter (test p) = if test p a then f a else [] := by
      cases hpa : test p a
      · rw [if_neg (by simp), List.filter_eq_nil_iff]
        intro x hx
        rw [h a List.mem_cons_self x hx, hpa]
        simp
      · rw [if_pos (by simp), List.filter_eq_self]
        intro x hx
        rw [h a List.mem_cons_self x hx]
        exact hpa
    have htl := ih (fun a' ha' x hx => h a' (List.mem_cons_of_mem a ha') x hx)
    rw [List.flatMap_cons, List.filter_append, hfa, htl, List.filter_cons]
    cases hpa : test p a <;> simp [hpa]

private theorem extend_some_has_prefix (a : Row) (rw : Nat) (hits : Table) {x : Row}
    (hx : x ∈ extend a (some rw) hits) : ∃ tail, x = a ++ tail := by
  cases hits with
  | nil =>
    simp only [extend, List.mem_singleton] at hx
    exact ⟨List.replicate rw .null, hx⟩
  | cons h hs =>
    rcases List.mem_map.mp hx with ⟨b, _, rfl⟩
    exact ⟨b, rfl⟩

/-- Exact order-preserving pushdown of a left-only predicate into a `LEFT JOIN`. -/
theorem filter_leftJoin_push_left {lw rw : Nat} (pL q : Pred) (l r : Table)
    (hl : ∀ a ∈ l, a.length = lw) (hpL : predColsBelow lw pL = true) :
    (joinRows (.left rw) q l r none).filter (test pL) =
      joinRows (.left rw) q (l.filter (test pL)) r none := by
  simp only [joinRows]
  apply filter_flatMap_prefix
  intro a ha x hx
  rcases extend_some_has_prefix a rw _ hx with ⟨tail, rfl⟩
  exact congrArg Truth.accept (pred_eval_append_left a tail pL (by rw [hl a ha]; exact hpL))

private theorem result_leftJoin_filter_left (db : DB) (g : Graph) (rw : Nat)
    (q pL : Pred) (l r : Nat) :
    Replacement.result ⟨[.join (.left rw) q 0 (r + 1), .filter pL l], 0⟩ db g =
      joinRows (.left rw) q ((read (tables db g) l).filter (test pL)) (read (tables db g) r) := by
  simp [Replacement.result, List.cons_append, List.nil_append, tables_cons, read, Node.exec]

private theorem result_filter_leftJoin_filter_left (db : DB) (g : Graph) (rw : Nat)
    (pR q pL : Pred) (l r : Nat) :
    Replacement.result ⟨[.filter pR 0, .join (.left rw) q 0 (r + 1), .filter pL l], 0⟩ db g =
      (joinRows (.left rw) q ((read (tables db g) l).filter (test pL))
        (read (tables db g) r)).filter (test pR) := by
  simp [Replacement.result, List.cons_append, List.nil_append, tables_cons, read, Node.exec]

/-- Certified exact `Expansion` for `pred.push-left-join`.
Splits top-level conjuncts into left-only (`predColsBelow lw`) and residual predicates, pushing
left-only conjuncts below the preserved left input of `.join (.left rw) q l r`.
When all conjuncts are left-only (`rest.isEmpty`), omits the redundant outer filter. -/
def pushFilterLeftJoinExpansion : Expansion where
  apply g n := match n with
    | .filter p i =>
      match prior g i with
      | .join (.left rw) q l r =>
        match read (tabulate rowWidthProperty.derive g) l with
        | some lw =>
          let (leftOnly, rest) := (splitConjuncts p).partition (predColsBelow lw)
          if leftOnly.isEmpty then .keep n
          else if rest.isEmpty then
            ⟨[.join (.left rw) q 0 (r + 1), .filter (conjoinPreds leftOnly) l], 0⟩
          else
            ⟨[.filter (conjoinPreds rest) 0, .join (.left rw) q 0 (r + 1),
              .filter (conjoinPreds leftOnly) l], 0⟩
        | none => .keep n
      | _ => .keep n
    | _ => .keep n
  sound := by
    intro db g n
    cases n with
    | filter p i =>
      dsimp only
      have hprior : read (tables db g) i =
          (prior g i).exec db (read (tables db g)) := (prior_exec db g i).symm
      cases hp : prior g i with
      | join k q l r =>
        rw [hp] at hprior
        cases k with
        | left rw =>
          dsimp only
          cases hw : read (tabulate rowWidthProperty.derive g) l with
          | none => rfl
          | some lw =>
            dsimp only
            have hL : ∀ a ∈ read (tables db g) l, a.length = lw :=
              rowWidthProperty.correct db trivial g l lw hw
            set parts := (splitConjuncts p).partition (predColsBelow lw) with hparts
            have hleftBelow : predColsBelow lw (conjoinPreds parts.1) = true := by
              apply predColsBelow_conjoinPreds
              intro c hc
              rw [hparts, List.partition_eq_filter_filter] at hc
              exact (List.mem_filter.mp hc).2
            have htestEq : ∀ row : Row,
                (test (conjoinPreds parts.1) row && test (conjoinPreds parts.2) row) =
                  test p row := fun row => by
              rw [hparts, test_conjoinPreds_partition, test_conjoinPreds_splitConjuncts]
            split
            · rfl
            · split
              · next hrest =>
                have hrestNil : parts.2 = [] := List.isEmpty_iff.mp hrest
                rw [result_leftJoin_filter_left]
                simp only [Node.exec, hprior]
                rw [← filter_leftJoin_push_left (conjoinPreds parts.1) q _ _ hL hleftBelow]
                apply List.filter_congr
                intro row _
                have h := htestEq row
                rw [hrestNil] at h
                simpa [conjoinPreds, test, Pred.eval, Truth.accept] using h
              · rw [result_filter_leftJoin_filter_left]
                simp only [Node.exec, hprior]
                rw [← filter_leftJoin_push_left (conjoinPreds parts.1) q _ _ hL hleftBelow,
                  List.filter_filter]
                apply List.filter_congr
                intro row _
                rw [Bool.and_comm]
                exact htestEq row
        | inner | semi | anti | right _ | full _ _ => rfl
      | _ => rfl
    | _ => rfl

end SummonDB.DAG
