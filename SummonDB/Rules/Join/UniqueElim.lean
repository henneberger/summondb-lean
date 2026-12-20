import SummonDB.Metadata.Cardinality.Singleton
import SummonDB.Metadata.Width
import SummonDB.Metadata.Properties.Fused
import SummonDB.Rules.Predicate.Remap
import SummonDB.Semantics.Refinement.Joins
import SummonDB.DAG.Equivalence.Consumers
import SummonDB.Rewrite.Expansion

namespace SummonDB.DAG

/-!
# Unique-Side Join Elimination, Semi-Join Reduction, and Duplicate-Insensitive Rewrites

Covers:
- `join.elim-outer-unique`: eliminate `LEFT JOIN` when inner side produces ≤ 1 match per left row
  and only left columns are projected (exact row order, multiplicities, and schema).
- `join.elim-fk`: eliminate `INNER JOIN` when inner side produces exactly 1 match per left row
  (FK + PK uniqueness, or unconditional `CardBound.exact 1` with `.const true`) and only left
  columns are projected.
- `join.elim-self`: self-join elimination on a unique key (exact order with `notDistinct`, or
  with `eq` under non-nullability).
- `join.inner-unique`: single-match inner join (`fetch = some 1` equals `fetch = none`, and
  left-only projection reduces to `semi`).
- `join.semi-reduce` / `join.duplicate-insensitive`: inner-to-semi reduction under `SetEq`
  (or exact under `UniqueKeyMatch`), plus consumer-gated `Refines` upgrades.
- `join.redundant-distinct`: `Nodup` preservation across unique-side / semi / anti joins.
- `join.skew-salt`: `BagEq` preservation for salted-left / replicated-right inner joins.
-/

/-! ## 1. Match-Count Predicates and Column-Restriction Helpers -/

/-- Every left row `a ∈ l` matches at most one right row `b ∈ r` under `p`. -/
def UniqueKeyMatch (p : Pred) (l r : Table) : Prop :=
  ∀ a ∈ l, (r.filter fun b => test p (a ++ b)).length ≤ 1

/-- Every left row `a ∈ l` matches exactly one right row `b ∈ r` under `p`
(models referential integrity FK → unique PK). -/
def ExactOneMatch (p : Pred) (l r : Table) : Prop :=
  ∀ a ∈ l, (r.filter fun b => test p (a ++ b)).length = 1

/-- Column `k` uniquely identifies rows in `t`. -/
def UniqueOnKey (k : Nat) (t : Table) : Prop :=
  ∀ a ∈ t, ∀ b ∈ t, Row.atCol a k = Row.atCol b k → a = b

theorem uniqueKeyMatch_of_length_le_one (p : Pred) (l r : Table) (hr : r.length ≤ 1) :
    UniqueKeyMatch p l r := fun _ _ =>
  Nat.le_trans (List.length_filter_le _ r) hr

theorem exactOneMatch_of_singleton_true (l : Table) (c : Row) :
    ExactOneMatch (.const true) l [c] := by
  intro a _
  simp [test, Pred.eval, Truth.accept]

theorem project_append_left (es : List Expr) (a b : Row)
    (hes : es.all (exprColsBelow a.length) = true) :
    SummonDB.project es (a ++ b) = SummonDB.project es a := by
  unfold SummonDB.project
  apply List.map_congr_left
  intro e he
  exact expr_eval_append_left a b e (List.all_eq_true.mp hes e he)

/- ## 1b. Right-Side Strict-Key Uniqueness on the Join Predicate

A right side that is unique on the join key bounds the number of matches per left row even
when the right table itself has many rows (a primary-key dimension under `c.id = o.customer_id`).
Both facts come from unconditional, architecture-existing certified metadata: row widths and the
fused candidate-key set.
-/

private def widthAt (g : Graph) (idx : Nat) : Option Nat :=
  read (tabulate rowWidthProperty.derive g) idx

private def joinFactsAt (g : Graph) (idx : Nat) : FusedFacts :=
  read (tabulate (fusedFactsProperty TableConstraints.none).derive g) idx

/-- Certified strict candidate keys derived for node `idx` of `g` (unconditional facts). -/
def joinRightKeysAt (g : Graph) (idx : Nat) : KeySet :=
  (joinFactsAt g idx).2.2.2.2.keys

theorem joinRightKeysAt_holds (db : DB) (g : Graph) (idx : Nat) :
    (joinRightKeysAt g idx).holds (read (tables db g) idx) := by
  have h := (fusedFactsProperty TableConstraints.none).correct db
    (TableConstraints.holds_none db) g idx
  have hf : (joinFactsAt g idx).2.2.2.2.holds (read (tables db g) idx) := h.2.2.2.2
  exact hf.2.1

/-- Certified right-side match bound from a strict key on the right side whose every column is
bound by the join predicate to a left column. -/
def uniqueKeyBound (g : Graph) (i j : Nat) (p : Pred) : Bool :=
  match widthAt g i with
  | some wl =>
    match joinMatchBound (some wl) p (joinRightKeysAt g j) none with
    | .atMostOne => true
    | .unbounded => false
  | none => false

theorem uniqueKeyBound_sound (db : DB) (g : Graph) (i j : Nat) (p : Pred)
    (h : uniqueKeyBound g i j p = true) :
    UniqueKeyMatch p (read (tables db g) i) (read (tables db g) j) := by
  unfold uniqueKeyBound at h
  cases hw : widthAt g i with
  | none => simp [hw] at h
  | some wl =>
    simp only [hw] at h
    cases hmb : joinMatchBound (some wl) p (joinRightKeysAt g j) none with
    | unbounded => simp [hmb] at h
    | atMostOne =>
      have hWid := rowWidthProperty.correct db trivial g i
      have hKeys := joinRightKeysAt_holds db g j
      have hW : ∀ wl', (some wl : Option Nat) = some wl' →
          ∀ x ∈ read (tables db g) i, x.length = wl' := by
        intro wl' hwl'
        simp only [Option.some.injEq] at hwl'
        subst hwl'
        exact hWid wl hw
      have hres := joinMatchBound_sound hW hKeys hmb
      intro x hx
      simpa [limitRows] using hres x hx

/-! ## 2. Unique-Side LEFT JOIN Elimination (`join.elim-outer-unique`) -/

/-- Exact order-preserving `LEFT JOIN` elimination when every left row has ≤ 1 match and
projection `es` only reads left columns. -/
theorem project_leftJoin_elim (rw : Nat) (p : Pred) (l r : Table) (es : List Expr) (wl : Nat)
    (hl : ∀ a ∈ l, a.length = wl)
    (hes : es.all (exprColsBelow wl) = true)
    (huniq : UniqueKeyMatch p l r) :
    (joinRows (.left rw) p l r none).map (SummonDB.project es) =
      l.map (SummonDB.project es) := by
  simp only [joinRows, limitRows, List.map_flatMap]
  induction l with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.flatMap_cons, List.map_cons]
    have ha_len : a.length = wl := hl a (List.mem_cons_self ..)
    have hmatch : (r.filter fun b => test p (a ++ b)).length ≤ 1 :=
      huniq a (List.mem_cons_self ..)
    have hhead : (extend a (some rw) (r.filter fun b => test p (a ++ b))).map
        (SummonDB.project es) = [SummonDB.project es a] := by
      cases hfilt : r.filter (fun b => test p (a ++ b)) with
      | nil =>
        simp only [extend, List.map_cons, List.map_nil]
        congr 1
        exact project_append_left es a (List.replicate rw .null) (ha_len ▸ hes)
      | cons b rest =>
        rw [hfilt] at hmatch
        cases rest with
        | nil =>
          simp only [extend, List.map_cons, List.map_nil]
          congr 1
          exact project_append_left es a b (ha_len ▸ hes)
        | cons _ _ =>
          simp at hmatch
    rw [hhead, List.singleton_append]
    congr 1
    exact ih (fun x hx => hl x (List.mem_cons_of_mem a hx))
      (fun x hx => huniq x (List.mem_cons_of_mem a hx))

/-! ## 3. FK / Single-Match INNER JOIN Elimination (`join.elim-fk`) -/

/-- Exact order-preserving `INNER JOIN` elimination when every left row has exactly 1 match
(e.g., FK → unique PK) and projection `es` only reads left columns. -/
theorem project_innerJoin_elim_fk (p : Pred) (l r : Table) (es : List Expr) (wl : Nat)
    (hl : ∀ a ∈ l, a.length = wl)
    (hes : es.all (exprColsBelow wl) = true)
    (hexact : ExactOneMatch p l r) :
    (joinRows .inner p l r none).map (SummonDB.project es) =
      l.map (SummonDB.project es) := by
  have hinner : joinRows .inner p l r none =
      l.flatMap fun a => (r.filter fun b => test p (a ++ b)).map (a ++ ·) := by
    simp only [joinRows, List.filter_flatMap, List.filter_map]; rfl
  rw [hinner, List.map_flatMap]
  clear hinner
  induction l with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.flatMap_cons, List.map_cons]
    have ha_len : a.length = wl := hl a (List.mem_cons_self ..)
    have hmatch : (r.filter fun b => test p (a ++ b)).length = 1 :=
      hexact a (List.mem_cons_self ..)
    have hhead : ((r.filter fun b => test p (a ++ b)).map (a ++ ·)).map
        (SummonDB.project es) = [SummonDB.project es a] := by
      cases hfilt : r.filter (fun b => test p (a ++ b)) with
      | nil => rw [hfilt] at hmatch; simp at hmatch
      | cons b rest =>
        rw [hfilt] at hmatch
        cases rest with
        | nil =>
          simp only [List.map_cons, List.map_nil]
          congr 1
          exact project_append_left es a b (ha_len ▸ hes)
        | cons _ _ => simp at hmatch
    rw [hhead, List.singleton_append]
    congr 1
    exact ih (fun x hx => hl x (List.mem_cons_of_mem a hx))
      (fun x hx => hexact x (List.mem_cons_of_mem a hx))

/-! ## 4. Unique-Inner Join Execution (`join.inner-unique`) & Semi-Join Reduction (`join.semi-reduce`) -/

/-- When every left row matches at most 1 right row, stopping after the first match
(`fetch = some 1`) produces the exact same output as an unbounded inner join. -/
theorem joinRows_inner_unique_fetch_one (p : Pred) (l r : Table)
    (huniq : UniqueKeyMatch p l r) :
    joinRows .inner p l r (some 1) = joinRows .inner p l r none := by
  have hinner : joinRows .inner p l r none =
      l.flatMap fun a => (r.filter fun b => test p (a ++ b)).map (a ++ ·) := by
    simp only [joinRows, List.filter_flatMap, List.filter_map]; rfl
  rw [hinner]
  simp only [joinRows, extend, limitRows]
  apply List.flatMap_congr
  intro a ha
  have hle := huniq a ha
  rw [List.take_of_length_le hle]

/-- Exact order-preserving `INNER JOIN` to `SEMI JOIN` reduction under `UniqueKeyMatch`
when projection `es` only reads left columns. -/
theorem project_innerJoin_eq_semi_of_unique (p : Pred) (l r : Table) (es : List Expr) (wl : Nat)
    (hl : ∀ a ∈ l, a.length = wl)
    (hes : es.all (exprColsBelow wl) = true)
    (huniq : UniqueKeyMatch p l r) :
    (joinRows .inner p l r none).map (SummonDB.project es) =
      (joinRows .semi p l r none).map (SummonDB.project es) := by
  have hinner : joinRows .inner p l r none =
      l.flatMap fun a => (r.filter fun b => test p (a ++ b)).map (a ++ ·) := by
    simp only [joinRows, List.filter_flatMap, List.filter_map]; rfl
  rw [hinner, List.map_flatMap]
  clear hinner
  simp only [joinRows, limitRows]
  induction l with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.flatMap_cons, List.filter_cons]
    have ha_len : a.length = wl := hl a (List.mem_cons_self ..)
    have hmatch := huniq a (List.mem_cons_self ..)
    have hih := ih (fun x hx => hl x (List.mem_cons_of_mem a hx))
      (fun x hx => huniq x (List.mem_cons_of_mem a hx))
    cases hfilt : r.filter (fun b => test p (a ++ b)) with
    | nil =>
      simp only [List.map_nil, List.nil_append, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte]
      exact hih
    | cons b rest =>
      rw [hfilt] at hmatch
      cases rest with
      | nil =>
        simp only [List.map_cons, List.map_nil, List.singleton_append,
          List.isEmpty_cons, Bool.not_false, ↓reduceIte]
        rw [project_append_left es a b (ha_len ▸ hes), hih]
      | cons _ _ => simp at hmatch

/-- General `SetEq` inner-to-semi reduction (`join.duplicate-insensitive`, `join.semi-reduce`):
without any uniqueness assumption, projecting only left columns from an inner join is
set-equivalent to projecting from a semijoin. -/
theorem project_innerJoin_setEq_semi (p : Pred) (l r : Table) (es : List Expr) (wl : Nat)
    (hl : ∀ a ∈ l, a.length = wl)
    (hes : es.all (exprColsBelow wl) = true) :
    SetEq ((joinRows .inner p l r none).map (SummonDB.project es))
          ((joinRows .semi p l r none).map (SummonDB.project es)) := by
  intro row
  simp only [List.mem_map, joinRows, limitRows, List.mem_filter, List.mem_flatMap]
  constructor
  · rintro ⟨ab, ⟨⟨a, ha, b, hb, rfl⟩, hp⟩, rfl⟩
    refine ⟨a, ⟨ha, ?_⟩, (project_append_left es a b (hl a ha ▸ hes)).symm⟩
    have hmem : b ∈ r.filter (fun y => test p (a ++ y)) := List.mem_filter.mpr ⟨hb, hp⟩
    cases hfilt : r.filter (fun y => test p (a ++ y)) with
    | nil => rw [hfilt] at hmem; cases hmem
    | cons _ _ => rfl
  · rintro ⟨a, ⟨ha, hne⟩, rfl⟩
    cases hfilt : r.filter (fun y => test p (a ++ y)) with
    | nil => simp [hfilt] at hne
    | cons b rest =>
      have hb : b ∈ r.filter (fun y => test p (a ++ y)) := by rw [hfilt]; exact List.mem_cons_self ..
      rcases List.mem_filter.mp hb with ⟨hbr, hp⟩
      exact ⟨a ++ b, ⟨⟨a, ha, b, hbr, rfl⟩, hp⟩, project_append_left es a b (hl a ha ▸ hes)⟩

/-! ## 5. Self-Join Elimination on Unique Key (`join.elim-self`) -/

/-- Exact order-preserving self-join elimination under `notDistinct` on a unique key column `k`
when `t` is duplicate-free (`t.Nodup`). -/
theorem selfJoin_notDistinct_elim (k wl : Nat) (t : Table)
    (hw : ∀ a ∈ t, a.length = wl)
    (hk : k < wl)
    (huniq : UniqueOnKey k t)
    (hnodup : t.Nodup) :
    joinRows .inner (.notDistinct (.col k) (.col (wl + k))) t t none =
      t.map (fun a => a ++ a) := by
  have hinner : joinRows .inner (.notDistinct (.col k) (.col (wl + k))) t t none =
      t.flatMap fun a =>
        (t.filter fun b => test (.notDistinct (.col k) (.col (wl + k))) (a ++ b)).map (a ++ ·) := by
    simp only [joinRows, List.filter_flatMap, List.filter_map]; rfl
  rw [hinner]
  have hfilter_eq : ∀ a ∈ t,
      (t.filter fun b => test (.notDistinct (.col k) (.col (wl + k))) (a ++ b)) = [a] := by
    intro a ha
    have halen : a.length = wl := hw a ha
    have hpred : ∀ b ∈ t,
        test (.notDistinct (.col k) (.col (wl + k))) (a ++ b) = true ↔ b = a := by
      intro b hb
      rw [Pred.test_notDistinct_eq_true_iff]
      simp only [Expr.eval, Row.atCol,
        List.getElem?_append_left (halen ▸ hk),
        List.getElem?_append_right (by omega : a.length ≤ wl + k),
        halen, Nat.add_sub_cancel_left]
      constructor
      · intro heq
        exact (huniq a ha b hb heq).symm
      · rintro rfl; rfl
    have hsub : ∀ xs : Table, xs.Nodup → (∀ x ∈ xs, x ∈ t) →
        (a ∈ xs → xs.filter (fun b => test (.notDistinct (.col k) (.col (wl + k))) (a ++ b)) = [a]) ∧
        (a ∉ xs → xs.filter (fun b => test (.notDistinct (.col k) (.col (wl + k))) (a ++ b)) = []) := by
      intro xs hnd hxs
      induction xs with
      | nil => simp
      | cons x rest ih =>
        rcases List.nodup_cons.mp hnd with ⟨hxnot, hnd'⟩
        have hxmem : x ∈ t := hxs x (List.mem_cons_self ..)
        have hrest : ∀ y ∈ rest, y ∈ t := fun y hy => hxs y (List.mem_cons_of_mem x hy)
        obtain ⟨ih_in, ih_out⟩ := ih hnd' hrest
        constructor
        · intro hain
          rcases List.mem_cons.mp hain with rfl | harest
          · have ht : test (.notDistinct (.col k) (.col (wl + k))) (a ++ a) = true :=
              (hpred a hxmem).mpr rfl
            simp [List.filter_cons, ht, ih_out hxnot]
          · have hne : x ≠ a := fun heq => hxnot (heq ▸ harest)
            have hf : test (.notDistinct (.col k) (.col (wl + k))) (a ++ x) = false := by
              cases hv : test (.notDistinct (.col k) (.col (wl + k))) (a ++ x)
              · rfl
              · exact absurd ((hpred x hxmem).mp hv) hne
            simp [List.filter_cons, hf, ih_in harest]
        · intro hanot
          have hne : x ≠ a := fun heq => hanot (heq ▸ List.mem_cons_self ..)
          have hanot' : a ∉ rest := fun h => hanot (List.mem_cons_of_mem x h)
          have hf : test (.notDistinct (.col k) (.col (wl + k))) (a ++ x) = false := by
            cases hv : test (.notDistinct (.col k) (.col (wl + k))) (a ++ x)
            · rfl
            · exact absurd ((hpred x hxmem).mp hv) hne
          simp [List.filter_cons, hf, ih_out hanot']
    exact (hsub t hnodup (fun _ h => h)).1 ha
  have hgo : ∀ xs : Table, (∀ a ∈ xs, a ∈ t) →
      xs.flatMap (fun a =>
        (t.filter fun b => test (.notDistinct (.col k) (.col (wl + k))) (a ++ b)).map (a ++ ·)) =
      xs.map (fun a => a ++ a) := by
    intro xs hxs
    induction xs with
    | nil => rfl
    | cons a tl ih =>
      simp only [List.flatMap_cons, List.map_cons,
        hfilter_eq a (hxs a (List.mem_cons_self ..)), List.map_cons, List.map_nil,
        List.singleton_append]
      exact congrArg ((a ++ a) :: ·) (ih fun x hx => hxs x (List.mem_cons_of_mem a hx))
  exact hgo t (fun _ h => h)

/-! ## 6. Redundant DISTINCT / `Nodup` Preservation (`join.redundant-distinct`) -/

theorem joinRows_semi_nodup (p : Pred) (l r : Table) (hl : l.Nodup) :
    (joinRows .semi p l r none).Nodup :=
  hl.filter _

theorem joinRows_anti_nodup (p : Pred) (l r : Table) (hl : l.Nodup) :
    (joinRows .anti p l r none).Nodup :=
  hl.filter _

/-- `LEFT JOIN` with a unique-key right side and uniform left row width preserves `Nodup`. -/
theorem joinRows_left_nodup (rw wl : Nat) (p : Pred) (l r : Table)
    (hl : ∀ a ∈ l, a.length = wl)
    (hnd : l.Nodup)
    (huniq : UniqueKeyMatch p l r) :
    (joinRows (.left rw) p l r none).Nodup := by
  have htake : ∀ a ∈ l, ∀ b : Row, (a ++ b).take wl = a := fun a ha b => by
    have hlen := hl a ha
    rw [List.take_append_of_le_length (by omega), ← hlen, List.take_length]
  have hmap : (joinRows (.left rw) p l r none).map (·.take wl) = l := by
    simp only [joinRows, limitRows, List.map_flatMap]
    induction l with
    | nil => rfl
    | cons a tl ih =>
      simp only [List.flatMap_cons]
      have ha_len : a.length = wl := hl a (List.mem_cons_self ..)
      have hmatch := huniq a (List.mem_cons_self ..)
      have hhead : (extend a (some rw) (r.filter fun b => test p (a ++ b))).map
          (·.take wl) = [a] := by
        cases hfilt : r.filter (fun b => test p (a ++ b)) with
        | nil =>
          simp only [extend, List.map_cons, List.map_nil]
          exact congrArg (· :: []) (htake a (List.mem_cons_self ..) _)
        | cons b rest =>
          rw [hfilt] at hmatch
          cases rest with
          | nil =>
            simp only [extend, List.map_cons, List.map_nil]
            exact congrArg (· :: []) (htake a (List.mem_cons_self ..) b)
          | cons _ _ => simp at hmatch
      rw [hhead, List.singleton_append]
      exact congrArg (a :: ·)
        (ih (fun x hx => hl x (List.mem_cons_of_mem a hx))
          (List.nodup_cons.mp hnd).2
          (fun x hx => huniq x (List.mem_cons_of_mem a hx))
          (fun x hx b => htake x (List.mem_cons_of_mem a hx) b))
  have hnd_map : ((joinRows (.left rw) p l r none).map (·.take wl)).Nodup := by
    rw [hmap]; exact hnd
  exact List.Nodup.of_map _ hnd_map

/-! ## 7. Skew-Salted Join Equivalence (`join.skew-salt`) -/

/-- Partitioning/salting the left input into buckets `bs` (whose concatenation is `BagEq` to `l`)
and replicating `r` across buckets preserves `BagEq` of `joinRows .inner`. -/
theorem joinRows_inner_skew_salt (p : Pred) (l r : Table) (bs : List Table)
    (hpart : BagEq bs.flatten l) :
    BagEq (bs.flatMap fun b => joinRows .inner p b r none)
          (joinRows .inner p l r none) := by
  have hdist : ∀ xs : List Table,
      xs.flatMap (fun b => joinRows .inner p b r none) =
        joinRows .inner p xs.flatten r none := by
    intro xs
    induction xs with
    | nil => simp [joinRows]
    | cons b rest ih =>
      simp only [List.flatMap_cons, List.flatten_cons]
      rw [ih]
      simp [joinRows, List.flatMap_append, List.filter_append]
  rw [hdist bs]
  exact joinRows_bag_congr .inner p hpart (BagEq.refl r)

/-! ## 8. Executable Unconditional Expansions Using Certified `CardBound` and `RowWidth` -/

private theorem project_semi_result (db : DB) (g : Graph) (es : List Expr) (p : Pred)
    (i j : Nat) :
    Replacement.result ⟨[.project es 0, .join .semi p i j], 0⟩ db g =
      (joinRows .semi p (read (tables db g) i) (read (tables db g) j)).map (SummonDB.project es) := by
  simp [Replacement.result, List.cons_append, List.nil_append, tables_cons, read, Node.exec]

/-- Eliminate a `LEFT JOIN` (or exact-1 `.const true` `INNER JOIN`) beneath `.project es` when
the right side matches at most one row per left row -- either because it has certified
`CardBound.upper ≤ 1`, or because it is certified *unique on the join key* (a strict candidate key
bound by the join predicate) -- or when it has certified `CardBound.exact 1` for `.const true`
`INNER JOIN`, and `es` only references left columns. Also reduces `INNER JOIN` with the same
unique-right bound under left-only projection to `SEMI JOIN`. -/
def uniqueJoinElimExpansion : Expansion where
  apply g n := match n with
    | .project es idx =>
      match prior g idx with
      | .join (.left _) p i j =>
        match widthAt g i with
        | some wl =>
          if es.all (exprColsBelow wl) && (isAtMostOneRow g j || uniqueKeyBound g i j p) then
            .keep (.project es i)
          else .keep n
        | none => .keep n
      | .join .inner (.const true) i j =>
        match widthAt g i with
        | some wl =>
          if es.all (exprColsBelow wl) && isExactOneRow g j then
            .keep (.project es i)
          else .keep n
        | none => .keep n
      | .join .inner p i j =>
        match widthAt g i with
        | some wl =>
          if es.all (exprColsBelow wl) && (isAtMostOneRow g j || uniqueKeyBound g i j p) then
            ⟨[.project es 0, .join .semi p i j], 0⟩
          else .keep n
        | none => .keep n
      | _ => .keep n
    | _ => .keep n
  sound := by
    intro db g n
    cases n with
    | project es idx =>
      dsimp only
      have hprior : read (tables db g) idx =
          (prior g idx).exec db (read (tables db g)) := (prior_exec db g idx).symm
      cases hp : prior g idx with
      | join k p i j =>
        rw [hp] at hprior
        have hwidth := rowWidthProperty.correct db trivial g i
        cases k with
        | left rw =>
          dsimp only
          cases hw : widthAt g i with
          | none => rfl
          | some wl =>
            dsimp only
            split
            · next hc =>
              simp only [Bool.and_eq_true, Bool.or_eq_true] at hc
              simp only [Replacement.result, Replacement.keep, tables_cons, read_cons, Node.exec, hprior]
              exact (project_leftJoin_elim rw p _ _ es wl (hwidth wl hw) hc.1
                (by
                  rcases hc.2 with hcard | hkey
                  · exact uniqueKeyMatch_of_length_le_one p _ _ (isAtMostOneRow_sound db g j hcard)
                  · exact uniqueKeyBound_sound db g i j p hkey)).symm
            · rfl
        | inner =>
          cases p with
          | const b =>
            cases b with
            | true =>
              dsimp only
              cases hw : widthAt g i with
              | none => rfl
              | some wl =>
                dsimp only
                split
                · next hc =>
                  simp only [Bool.and_eq_true] at hc
                  simp only [Replacement.result, Replacement.keep, tables_cons, read_cons, Node.exec, hprior]
                  have hex1 : ExactOneMatch (.const true) (read (tables db g) i) (read (tables db g) j) := by
                    have hlen := isExactOneRow_sound db g j hc.2
                    cases hr : read (tables db g) j with
                    | nil => rw [hr] at hlen; simp at hlen
                    | cons c rest =>
                      rw [hr] at hlen
                      cases rest with
                      | nil => exact exactOneMatch_of_singleton_true _ c
                      | cons _ _ => simp at hlen
                  exact (project_innerJoin_elim_fk (.const true) _ _ es wl (hwidth wl hw) hc.1 hex1).symm
                · rfl
            | false =>
              dsimp only
              cases hw : widthAt g i with
              | none => rfl
              | some wl =>
                dsimp only
                split
                · next hc =>
                  simp only [Bool.and_eq_true, Bool.or_eq_true] at hc
                  rw [project_semi_result]
                  simp only [Node.exec, hprior]
                  exact (project_innerJoin_eq_semi_of_unique (.const false) _ _ es wl (hwidth wl hw) hc.1
                    (by
                      rcases hc.2 with hcard | hkey
                      · exact uniqueKeyMatch_of_length_le_one _ _ _ (isAtMostOneRow_sound db g j hcard)
                      · exact uniqueKeyBound_sound db g i j _ hkey)).symm
                · rfl
          | _ =>
            dsimp only
            cases hw : widthAt g i with
            | none => rfl
            | some wl =>
              dsimp only
              split
              · next hc =>
                simp only [Bool.and_eq_true, Bool.or_eq_true] at hc
                rw [project_semi_result]
                simp only [Node.exec, hprior]
                exact (project_innerJoin_eq_semi_of_unique _ _ _ es wl (hwidth wl hw) hc.1
                  (by
                    rcases hc.2 with hcard | hkey
                    · exact uniqueKeyMatch_of_length_le_one _ _ _ (isAtMostOneRow_sound db g j hcard)
                    · exact uniqueKeyBound_sound db g i j _ hkey)).symm
              · rfl
        | semi | anti | right _ | full _ _ => rfl
      | _ => rfl
    | _ => rfl

def uniqueJoinElimPass : Pass := uniqueJoinElimExpansion.toPass "join.elim-outer-unique"

end SummonDB.DAG
