import Mathlib.Algebra.Order.Ring.Rat
import SummonDB.Rewrite.Expansion
import SummonDB.Semantics.CellOrder
import SummonDB.Semantics.Ordering

namespace SummonDB

/-! ## 1. Sort key deduplication (`sort.key-reduce`) -/

private theorem uint8_cmp_swap' (a b : UInt8) : compare a b = (compare b a).swap := by
  simp only [compare, compareOfLessAndEq]
  by_cases h1 : a < b
  · have h2 : ¬ (b < a) := Nat.not_lt.mpr (Nat.le_of_lt h1)
    have h3 : b ≠ a := fun h => by subst h; exact Nat.lt_irrefl _ h1
    simp [h1, h2, h3]
  · by_cases h2 : a = b
    · subst h2; simp
    · have h3 : b < a := Nat.lt_of_le_of_ne (Nat.le_of_not_lt h1)
        (fun h => h2 (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h.symm)))
      simp [h1, h2, h3]

private theorem list_lex_swap {α : Type} (cmp : α → α → Ordering)
    (hswap : ∀ a b, cmp a b = (cmp b a).swap) (xs ys : List α) :
    List.compareLex cmp xs ys = (List.compareLex cmp ys xs).swap := by
  induction xs generalizing ys with
  | nil => cases ys <;> rfl
  | cons a xs ih =>
    cases ys with
    | nil => rfl
    | cons b ys =>
      simp only [List.compareLex]
      rw [hswap a b]
      cases h : cmp b a <;> simp [ih]

theorem Cell.compare?_swap (x y : Cell) :
    x.compare? y = (y.compare? x).map Ordering.swap := by
  cases x with
  | array _ | record _ | map _ =>
    cases y with
    | scalar b => cases b <;> rfl
    | array _ | record _ | map _ => rfl
  | scalar a =>
    cases y with
    | array _ | record _ | map _ => cases a <;> rfl
    | scalar b =>
      cases a with
      | null => cases b <;> rfl
      | num qa =>
        cases b with
        | num qb =>
          simp only [compare?, Option.map_some]
          by_cases h1 : qa < qb
          · have h2 : ¬ (qb < qa) := not_lt.mpr h1.le
            have h3 : qb ≠ qa := ne_of_gt h1
            simp [h1, h2, h3]
          · by_cases h2 : qa = qb
            · subst h2; simp
            · have h3 : qb < qa := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)
              simp [h1, h2, h3]
        | _ => rfl
      | bool ba =>
        cases b with
        | bool bb => cases ba <;> cases bb <;> decide
        | _ => rfl
      | text sa =>
        cases b with
        | text sb =>
          change some (compare sa sb) = Option.map Ordering.swap (some (compare sb sa))
          simp only [Option.map, Option.some.injEq]
          exact Std.OrientedOrd.eq_swap (α := String)
        | _ => rfl
      | binary bsa =>
        cases b with
        | binary bsb =>
          change some (List.compareLex compare bsa bsb) =
            Option.map Ordering.swap (some (List.compareLex compare bsb bsa))
          simp only [Option.map, Option.some.injEq]
          exact list_lex_swap compare uint8_cmp_swap' bsa bsb
        | _ => rfl
      | date da =>
        cases b with
        | date db =>
          change some (compare da db) = Option.map Ordering.swap (some (compare db da))
          simp only [Option.map, Option.some.injEq]
          exact Std.OrientedOrd.eq_swap (α := Int)
        | _ => rfl
      | timestamp da =>
        cases b with
        | timestamp db =>
          change some (compare da db) = Option.map Ordering.swap (some (compare db da))
          simp only [Option.map, Option.some.injEq]
          exact Std.OrientedOrd.eq_swap (α := Int)
        | _ => rfl
      | interval da =>
        cases b with
        | interval db =>
          change some (compare da db) = Option.map Ordering.swap (some (compare db da))
          simp only [Option.map, Option.some.injEq]
          exact Std.OrientedOrd.eq_swap (α := Int)
        | _ => rfl

theorem SortKey.compareRows_eq_of_same_col {k₁ k₂ : SortKey} (hcol : k₁.col = k₂.col)
    (a b : Row) (heq : k₁.compareRows a b = .eq) : k₂.compareRows a b = .eq := by
  unfold SortKey.compareRows at heq ⊢
  rw [← hcol]
  dsimp only at heq ⊢
  split at heq
  · next h => simp [h]
  · next hne =>
    simp only [hne, ↓reduceIte]
    split at heq
    · cases hk1 : k₁.nullsFirst <;> simp [hk1] at heq
    · next hxn =>
      simp only [hxn, ↓reduceIte]
      split at heq
      · cases hk1 : k₁.nullsFirst <;> simp [hk1] at heq
      · next hyn =>
        simp only [hyn, ↓reduceIte]
        have hswap := Cell.compare?_swap (Row.atCol a k₁.col) (Row.atCol b k₁.col)
        cases h1 : k₁.descending <;> cases h2 : k₂.descending <;> simp only [h1, h2, ↓reduceIte, Bool.false_eq_true] at heq ⊢
        · exact heq
        · rw [hswap] at heq
          cases hcmp : (Row.atCol b k₁.col).compare? (Row.atCol a k₁.col) with
          | none => rfl
          | some o =>
            rw [hcmp] at heq
            cases o <;> simp at heq ⊢
        · rw [hswap]
          cases hcmp : (Row.atCol b k₁.col).compare? (Row.atCol a k₁.col) with
          | none => rfl
          | some o =>
            rw [hcmp] at heq
            cases o <;> simp at heq ⊢
        · exact heq

/-- Remove later sort keys whose column already appeared earlier in the key list. -/
def dedupSortKeysAux (seen : List Nat) : List SortKey → List SortKey
  | [] => []
  | k :: ks =>
    if seen.contains k.col then dedupSortKeysAux seen ks
    else k :: dedupSortKeysAux (k.col :: seen) ks

def dedupSortKeys (ks : List SortKey) : List SortKey :=
  dedupSortKeysAux [] ks

private theorem compareRows_dedupSortKeysAux (seen : List Nat) (ks : List SortKey) (a b : Row)
    (hseen : ∀ c ∈ seen, SortKey.compareRows { col := c } a b = .eq) :
    compareRows a b (dedupSortKeysAux seen ks) = compareRows a b ks := by
  induction ks generalizing seen with
  | nil => rfl
  | cons k ks ih =>
    unfold dedupSortKeysAux
    split
    · next hcont =>
      have hc : k.col ∈ seen := List.contains_iff_mem.mp hcont
      have hkeq : k.compareRows a b = .eq :=
        SortKey.compareRows_eq_of_same_col (k₁ := { col := k.col }) (k₂ := k) rfl a b (hseen k.col hc)
      rw [compareRows, hkeq]
      exact ih seen hseen
    · rw [compareRows, compareRows]
      cases hk : k.compareRows a b with
      | lt => rfl
      | gt => rfl
      | eq =>
        apply ih (k.col :: seen)
        intro c hc
        rcases List.mem_cons.mp hc with rfl | hmem
        · exact SortKey.compareRows_eq_of_same_col (k₁ := k) (k₂ := { col := k.col }) rfl a b hk
        · exact hseen c hmem

theorem compareRows_dedupSortKeys (ks : List SortKey) (a b : Row) :
    compareRows a b (dedupSortKeys ks) = compareRows a b ks :=
  compareRows_dedupSortKeysAux [] ks a b (fun _ h => by cases h)

theorem dedupSortKeys_isEmpty_iff (ks : List SortKey) :
    (dedupSortKeys ks).isEmpty = ks.isEmpty := by
  cases ks with
  | nil => rfl
  | cons k ks => simp [dedupSortKeys, dedupSortKeysAux]

theorem orderRows_dedupSortKeys (ks : List SortKey) (t : Table) :
    orderRows (dedupSortKeys ks) t = orderRows ks t := by
  unfold orderRows
  rw [dedupSortKeys_isEmpty_iff]
  split
  · rfl
  · congr 1
    funext a b
    rw [compareRows_dedupSortKeys]

/-! ## 2. Limit / offset pushdown & empty/singleton sort elimination (`sort.limit-pushdown`, `sort.elim`) -/

theorem orderRows_nil (ks : List SortKey) : orderRows ks [] = [] := by
  unfold orderRows
  split <;> simp

theorem orderRows_singleton (ks : List SortKey) (r : Row) : orderRows ks [r] = [r] := by
  unfold orderRows
  split <;> simp

theorem limitRows_drop_map (es : List Expr) (o : Nat) (f : Option Nat) (t : Table) :
    limitRows f ((t.map (project es)).drop o) = (limitRows f (t.drop o)).map (project es) := by
  cases f with
  | none => simp [limitRows, List.map_drop]
  | some n => simp [limitRows, List.map_drop, List.map_take]

theorem take_append_take (m : Nat) (xs ys : Table) :
    (xs.take m ++ ys.take m).take m = (xs ++ ys).take m := by
  rw [List.take_append_eq_append_take, List.take_append_eq_append_take, List.take_take,
    Nat.min_self, List.length_take]
  congr 1
  by_cases h : xs.length ≤ m
  · rw [Nat.min_eq_right h, List.take_take, Nat.min_eq_left (Nat.sub_le m xs.length)]
  · have hle : m ≤ xs.length := Nat.le_of_not_le h
    rw [Nat.min_eq_left hle, Nat.sub_self, Nat.sub_eq_zero_of_le hle, List.take_zero, List.take_zero]

theorem limitRows_drop_unionAll_pushdown (o n : Nat) (xs ys : Table) :
    limitRows (some n) ((xs.take (o + n) ++ ys.take (o + n)).drop o) =
      limitRows (some n) ((xs ++ ys).drop o) := by
  simp only [limitRows]
  have hdrop_take : ∀ l : Table, (l.drop o).take n = (l.take (o + n)).drop o := fun l => by
    rw [List.drop_take, Nat.add_sub_cancel_left]
  rw [hdrop_take, hdrop_take, take_append_take]

namespace DAG

/-- Certified expansion removing duplicate sort key columns in `.sort` and `.sortExchange`
(`sort.key-reduce`). -/
def sortKeyReduceRule : Expansion where
  apply _ n := match n with
    | .sort ks o f i =>
      let ks' := dedupSortKeys ks
      if ks' == ks then .keep n else .keep (.sort ks' o f i)
    | .sortExchange d ks i =>
      let ks' := dedupSortKeys ks
      if ks' == ks then .keep n else .keep (.sortExchange d ks' i)
    | _ => .keep n
  sound := by
    intro db g n
    cases n with
    | sort ks o f i =>
      dsimp only
      split
      · rfl
      · change limitRows f ((orderRows (dedupSortKeys ks) (read (tables db g) i)).drop o) =
          limitRows f ((orderRows ks (read (tables db g) i)).drop o)
        rw [orderRows_dedupSortKeys]
    | sortExchange d ks i =>
      dsimp only
      split
      · rfl
      · change orderRows (dedupSortKeys ks) (read (tables db g) i) = orderRows ks (read (tables db g) i)
        rw [orderRows_dedupSortKeys]
    | _ => rfl

private def hasTightLimit (bound : Nat) : Node → Bool
  | .sort [] 0 (some m) _ => decide (m ≤ bound)
  | _ => false

/-- Certified expansion for safe limit/offset pushdown and trivial sort elimination:
- Eliminates `.sort` over empty `.values _ []` or single-row `.values _ [r]` (`sort.elim`).
- Pushes unordered `.sort [] o f` below `.project es` (`sort.limit-pushdown`).
- Pushes bounded `.sort [] o (some n)` as `.sort [] 0 (some (o + n))` into both branches of
  `UNION ALL`, guarded against re-firing (`sort.limit-pushdown`). -/
def sortLimitPushdownRule : Expansion where
  apply g n := match n with
    | .sort ks o f i =>
      match prior g i with
      | .values _ [] => .bypass i
      | .values _ [_] =>
        if o == 0 && f != some 0 then .bypass i
        else if ks.isEmpty && o == 0 && f == some 0 then .keep n
        else .keep (.sort [] 0 (some 0) i)
      | .project es j =>
        if ks.isEmpty then
          { nodes := [.project es 0, .sort [] o f j], output := 0 }
        else .keep n
      | .union true l r =>
        if ks.isEmpty then
          match f with
          | some n' =>
            let bound := o + n'
            if hasTightLimit bound (prior g l) && hasTightLimit bound (prior g r) then .keep n
            else
              { nodes := [ .sort [] o (some n') 0
                         , .union true 0 1
                         , .sort [] 0 (some bound) (l + 1)
                         , .sort [] 0 (some bound) r ]
                output := 0 }
          | none => .keep n
        else .keep n
      | _ => .keep n
    | _ => .keep n
  sound := by
    intro db g n
    cases n with
    | sort ks o f i =>
      dsimp only
      cases hp : prior g i with
      | values s rows =>
        cases rows with
        | nil =>
          have h0 : read (tables db g) i = [] := by
            have := prior_exec db g i; rw [hp] at this; exact this.symm
          simp only [Replacement.result, Replacement.bypass, List.nil_append, Node.exec, h0,
            orderRows_nil, List.drop_nil]
          cases f <;> simp [limitRows]
        | cons r rest =>
          cases rest with
          | nil =>
            have h0 : read (tables db g) i = [r] := by
              have := prior_exec db g i; rw [hp] at this; exact this.symm
            dsimp only
            split
            · next hcond =>
              simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hcond
              rcases hcond with ⟨rfl, hf⟩
              simp only [Replacement.result, Replacement.bypass, List.nil_append, Node.exec, h0,
                orderRows_singleton, List.drop_zero]
              cases f with
              | none => rfl
              | some m =>
                cases m with
                | zero => exact absurd rfl hf
                | succ k => simp [limitRows]
            · next hnot =>
              split
              · rfl
              · have hsort : (Replacement.keep (.sort [] 0 (some 0) i)).result db g = [] := by
                  change limitRows (some 0) ((read (tables db g) i).drop 0) = []
                  simp [limitRows]
                rw [hsort]
                simp only [Node.exec, h0, orderRows_singleton]
                cases o with
                | zero =>
                  have hf0 : f = some 0 := by
                    cases f with
                    | none => simp at hnot
                    | some m =>
                      cases m with
                      | zero => rfl
                      | succ k => simp at hnot
                  subst hf0; simp [limitRows]
                | succ o' =>
                  cases f <;> simp [limitRows]
          | cons _ _ => rfl
      | project es j =>
        cases ks with
        | nil =>
          have h0 : read (tables db g) i = (read (tables db g) j).map (project es) := by
            have := prior_exec db g i; rw [hp] at this; exact this.symm
          change (limitRows f ((read (tables db g) j).drop o)).map (project es) =
            limitRows f ((read (tables db g) i).drop o)
          rw [h0, limitRows_drop_map]
        | cons _ _ => rfl
      | union all l r =>
        cases all with
        | false => rfl
        | true =>
          cases ks with
          | cons _ _ => rfl
          | nil =>
            cases f with
            | none => rfl
            | some n' =>
              simp only [List.isEmpty_nil, ↓reduceIte]
              split
              · rfl
              · have h0 : read (tables db g) i = read (tables db g) l ++ read (tables db g) r := by
                  have := prior_exec db g i; rw [hp] at this; simpa [Node.exec, setRows] using this.symm
                change limitRows (some n')
                  (((read (tables db g) l).take (o + n') ++ (read (tables db g) r).take (o + n')).drop o) =
                  limitRows (some n') ((read (tables db g) i).drop o)
                rw [h0, limitRows_drop_unionAll_pushdown]
      | _ => rfl
    | _ => rfl

end DAG
end SummonDB
