import SummonDB.Metadata.Cardinality.Transfer

namespace SummonDB.DAG
open CardinalityLemmas
private theorem capOpt_sound {fetch : Option Nat} {r : CardBound} {rt : Table}
    (hr : r.holds rt) :
    ∀ u, capOpt fetch r.upper = some u → capNat fetch rt.length ≤ u := by
  intro u hu
  cases fetch with
  | none =>
    simp only [capOpt, capNat, Option.elim] at hu ⊢
    exact hr.2 u hu
  | some f =>
    simp only [capOpt, capNat, Option.elim] at hu ⊢
    cases hru : r.upper with
    | none =>
      simp only [hru, Option.elim, Option.some.injEq] at hu; subst hu
      exact Nat.min_le_left _ _
    | some ru =>
      simp only [hru, Option.elim, Option.some.injEq] at hu; subst hu
      exact Nat.le_min.mpr ⟨Nat.min_le_left _ _, Nat.le_trans (Nat.min_le_right _ _) (hr.2 ru hru)⟩

private theorem capNat_mono (fetch : Option Nat) {a b : Nat} (h : a ≤ b) :
    capNat fetch a ≤ capNat fetch b := by
  cases fetch with
  | none => exact h
  | some f =>
    simp only [capNat, Option.elim]
    exact Nat.le_min.mpr ⟨Nat.min_le_left _ _, Nat.le_trans (Nat.min_le_right _ _) h⟩

private theorem hits_length_le (p : Pred) (fetch : Option Nat) (a : Row) (r : Table) :
    (limitRows fetch (r.filter fun b => test p (a ++ b))).length ≤ capNat fetch r.length := by
  rw [length_limitRows]
  cases fetch with
  | none => exact List.length_filter_le _ _
  | some f =>
    simp only [capNat, Option.elim]
    exact Nat.le_min.mpr ⟨Nat.min_le_left _ _,
      Nat.le_trans (Nat.min_le_right _ _) (List.length_filter_le _ _)⟩

private theorem hits_eq_nil_of_unsat {p : Pred} (hu : p.staticStatus.isUnsat = true)
    (fetch : Option Nat) (a : Row) (r : Table) :
    limitRows fetch (r.filter fun b => test p (a ++ b)) = [] := by
  have hf : r.filter (fun b => test p (a ++ b)) = [] :=
    List.filter_eq_nil_iff.mpr (fun b _ => by simp [Pred.test_of_alwaysUnsat hu (a ++ b)])
  rw [hf]
  cases fetch <;> simp [limitRows]

private theorem hits_length_of_true {p : Pred} (ht : p.staticStatus.isTrue = true)
    (fetch : Option Nat) (a : Row) (r : Table) :
    (limitRows fetch (r.filter fun b => test p (a ++ b))).length = capNat fetch r.length := by
  have hf : r.filter (fun b => test p (a ++ b)) = r :=
    List.filter_eq_self.mpr (fun b _ => Pred.test_of_alwaysTrue ht (a ++ b))
  rw [hf, length_limitRows]
  rfl

theorem inner_join_length_le (p : Pred) (fetch : Option Nat) (l r : Table) :
    (joinRows .inner p l r fetch).length ≤ l.length * capNat fetch r.length := by
  cases fetch with
  | none =>
    simp only [joinRows, capNat, Option.elim]
    have h1 := List.length_filter_le (test p) (l.flatMap fun a => r.map (a ++ ·))
    have h2 : (l.flatMap fun a => r.map (a ++ ·)).length = l.length * r.length :=
      length_flatMap_eq_mul _ r.length l (fun _ _ => List.length_map ..)
    omega
  | some f =>
    simp only [joinRows]
    apply length_flatMap_le_mul _ (capNat (some f) r.length) l
    intro a _
    rw [length_extend_none]
    exact hits_length_le p (some f) a r

theorem inner_join_length_of_true {p : Pred} (ht : p.staticStatus.isTrue = true)
    (fetch : Option Nat) (l r : Table) :
    (joinRows .inner p l r fetch).length = l.length * capNat fetch r.length := by
  cases fetch with
  | none =>
    simp only [joinRows, capNat, Option.elim]
    have hf : (l.flatMap fun a => r.map (a ++ ·)).filter (test p) =
        l.flatMap fun a => r.map (a ++ ·) :=
      List.filter_eq_self.mpr (fun row _ => Pred.test_of_alwaysTrue ht row)
    rw [hf]
    exact length_flatMap_eq_mul _ r.length l (fun _ _ => List.length_map ..)
  | some f =>
    simp only [joinRows]
    apply length_flatMap_eq_mul _ (capNat (some f) r.length) l
    intro a _
    rw [length_extend_none]
    exact hits_length_of_true ht (some f) a r

theorem inner_join_eq_nil_of_unsat {p : Pred} (hu : p.staticStatus.isUnsat = true)
    (fetch : Option Nat) (l r : Table) :
    joinRows .inner p l r fetch = [] := by
  cases fetch with
  | none =>
    simp only [joinRows]
    exact List.filter_eq_nil_iff.mpr (fun row _ => by simp [Pred.test_of_alwaysUnsat hu row])
  | some f =>
    simp only [joinRows]
    exact List.flatMap_eq_nil_iff.mpr (fun a _ => by simp [hits_eq_nil_of_unsat hu (some f) a r, extend])

theorem joinCardBound_sound (k : JoinKind) (p : Pred) (fetch : Option Nat)
    {bl br : CardBound} {l r : Table} (hl : bl.holds l) (hr : br.holds r) :
    (joinCardBound k p fetch bl br).holds (joinRows k p l r fetch) := by
  cases k with
  | inner =>
    unfold joinCardBound
    dsimp only
    by_cases hu : p.staticStatus.isUnsat = true
    · simp only [hu, ↓reduceIte]
      rw [inner_join_eq_nil_of_unsat hu fetch l r]
      exact CardBound.holds_exact []
    · simp only [hu, Bool.false_eq_true, ↓reduceIte]
      by_cases ht : p.staticStatus.isTrue = true
      · simp only [ht, ↓reduceIte]
        have hlen := inner_join_length_of_true ht fetch l r
        refine ⟨?_, fun u hbu => ?_⟩
        · rw [hlen]; exact Nat.mul_le_mul hl.1 (capNat_mono fetch hr.1)
        · rw [hlen]; exact optMul_sound hl.2 (capOpt_sound hr) hbu
      · simp only [ht, Bool.false_eq_true, ↓reduceIte]
        refine ⟨Nat.zero_le _, fun u hbu => ?_⟩
        exact Nat.le_trans (inner_join_length_le p fetch l r)
          (optMul_sound hl.2 (capOpt_sound hr) hbu)
  | semi =>
    unfold joinCardBound
    dsimp only
    by_cases hzero : (p.staticStatus.isUnsat || fetch == some 0 || br.upper == some 0) = true
    · simp only [hzero, ↓reduceIte]
      have hnil : joinRows .semi p l r fetch = [] := by
        simp only [joinRows]
        apply List.filter_eq_nil_iff.mpr
        intro a _
        simp only [Bool.or_eq_true] at hzero
        rcases hzero with (hu | hf0) | hr0
        · simp [hits_eq_nil_of_unsat hu fetch a r]
        · have : fetch = some 0 := by simpa using hf0
          subst this; simp [limitRows]
        · have hru : br.upper = some 0 := by simpa using hr0
          have hrnil : r = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp (hr.2 0 hru))
          subst hrnil; cases fetch <;> simp [limitRows]
      rw [hnil]; exact CardBound.holds_exact []
    · simp only [hzero, Bool.false_eq_true, ↓reduceIte]
      by_cases hall : (p.staticStatus.isTrue && decide (br.lower > 0)) = true
      · simp only [hall, ↓reduceIte]
        have ⟨ht, hpos⟩ := Bool.and_eq_true _ _ |>.mp hall
        have hrpos : 0 < r.length := Nat.lt_of_lt_of_le (of_decide_eq_true hpos) hr.1
        have hfne0 : fetch ≠ some 0 := by
          intro hf0; subst hf0; simp at hzero
        have heq : joinRows .semi p l r fetch = l := by
          simp only [joinRows]
          apply List.filter_eq_self.mpr
          intro a _
          have hlen := hits_length_of_true ht fetch a r
          have hgt : 0 < (limitRows fetch (r.filter fun b => test p (a ++ b))).length := by
            rw [hlen]
            cases fetch with
            | none => exact hrpos
            | some f =>
              cases f with
              | zero => exact absurd rfl hfne0
              | succ f' => simp [capNat, Option.elim]; omega
          cases hlist : limitRows fetch (r.filter fun b => test p (a ++ b)) with
          | nil => simp [hlist] at hgt
          | cons _ _ => rfl
        rw [heq]; exact hl
      · simp only [hall, Bool.false_eq_true, ↓reduceIte]
        exact ⟨Nat.zero_le _, fun u hu => Nat.le_trans (List.length_filter_le _ _) (hl.2 u hu)⟩
  | anti =>
    unfold joinCardBound
    dsimp only
    by_cases hzero : (p.staticStatus.isUnsat || fetch == some 0 || br.upper == some 0) = true
    · simp only [hzero, ↓reduceIte]
      have heq : joinRows .anti p l r fetch = l := by
        simp only [joinRows]
        apply List.filter_eq_self.mpr
        intro a _
        simp only [Bool.or_eq_true] at hzero
        rcases hzero with (hu | hf0) | hr0
        · simp [hits_eq_nil_of_unsat hu fetch a r]
        · have : fetch = some 0 := by simpa using hf0
          subst this; simp [limitRows]
        · have hru : br.upper = some 0 := by simpa using hr0
          have hrnil : r = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp (hr.2 0 hru))
          subst hrnil; cases fetch <;> simp [limitRows]
      rw [heq]; exact hl
    · simp only [hzero, Bool.false_eq_true, ↓reduceIte]
      by_cases hall : (p.staticStatus.isTrue && decide (br.lower > 0)) = true
      · simp only [hall, ↓reduceIte]
        have ⟨ht, hpos⟩ := Bool.and_eq_true _ _ |>.mp hall
        have hrpos : 0 < r.length := Nat.lt_of_lt_of_le (of_decide_eq_true hpos) hr.1
        have hfne0 : fetch ≠ some 0 := by
          intro hf0; subst hf0; simp at hzero
        have hnil : joinRows .anti p l r fetch = [] := by
          simp only [joinRows]
          apply List.filter_eq_nil_iff.mpr
          intro a _
          have hlen := hits_length_of_true ht fetch a r
          have hgt : 0 < (limitRows fetch (r.filter fun b => test p (a ++ b))).length := by
            rw [hlen]
            cases fetch with
            | none => exact hrpos
            | some f =>
              cases f with
              | zero => exact absurd rfl hfne0
              | succ f' => simp [capNat, Option.elim]; omega
          cases hlist : limitRows fetch (r.filter fun b => test p (a ++ b)) with
          | nil => simp [hlist] at hgt
          | cons _ _ => simp
        rw [hnil]; exact CardBound.holds_exact []
      · simp only [hall, Bool.false_eq_true, ↓reduceIte]
        exact ⟨Nat.zero_le _, fun u hu => Nat.le_trans (List.length_filter_le _ _) (hl.2 u hu)⟩
  | left w =>
    unfold joinCardBound
    dsimp only
    by_cases hzero : (p.staticStatus.isUnsat || fetch == some 0 || br.upper == some 0) = true
    · simp only [hzero, ↓reduceIte]
      have hlen : (joinRows (.left w) p l r fetch).length = l.length := by
        simp only [joinRows]
        have h := length_flatMap_eq_mul
          (fun a => extend a (some w) (limitRows fetch (r.filter fun b => test p (a ++ b)))) 1 l
          (by
            intro a _
            rw [length_extend_some]
            simp only [Bool.or_eq_true] at hzero
            rcases hzero with (hu | hf0) | hr0
            · simp [hits_eq_nil_of_unsat hu fetch a r]
            · have : fetch = some 0 := by simpa using hf0
              subst this; simp [limitRows]
            · have hru : br.upper = some 0 := by simpa using hr0
              have hrnil : r = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp (hr.2 0 hru))
              subst hrnil; cases fetch <;> simp [limitRows])
        simpa using h
      exact ⟨hlen ▸ hl.1, fun u hu => hlen ▸ hl.2 u hu⟩
    · simp only [hzero, Bool.false_eq_true, ↓reduceIte]
      have hcapMax : ∀ u, (capOpt fetch br.upper).map (max 1) = some u →
          max 1 (capNat fetch r.length) ≤ u := by
        intro u hu
        cases hc : capOpt fetch br.upper with
        | none => simp [hc] at hu
        | some v =>
          simp [hc] at hu; subst hu
          exact Nat.max_le.mpr ⟨Nat.le_max_left _ _,
            Nat.le_trans (capOpt_sound hr v hc) (Nat.le_max_right _ _)⟩
      by_cases ht : p.staticStatus.isTrue = true
      · simp only [ht, ↓reduceIte]
        have hlen : (joinRows (.left w) p l r fetch).length =
            l.length * max 1 (capNat fetch r.length) := by
          simp only [joinRows]
          apply length_flatMap_eq_mul _ (max 1 (capNat fetch r.length)) l
          intro a _
          rw [length_extend_some, hits_length_of_true ht fetch a r]
        refine ⟨?_, fun u hu => ?_⟩
        · rw [hlen]
          exact Nat.mul_le_mul hl.1 (Nat.max_le.mpr ⟨Nat.le_max_left _ _,
            Nat.le_trans (capNat_mono fetch hr.1) (Nat.le_max_right _ _)⟩)
        · rw [hlen]
          exact optMul_sound hl.2 hcapMax hu
      · simp only [ht, Bool.false_eq_true, ↓reduceIte]
        refine ⟨?_, fun u hu => ?_⟩
        · have hge : l.length ≤ (joinRows (.left w) p l r fetch).length := by
            simp only [joinRows]
            have h := mul_le_length_flatMap
              (fun a => extend a (some w) (limitRows fetch (r.filter fun b => test p (a ++ b)))) 1 l
              (fun a _ => by rw [length_extend_some]; exact Nat.le_max_left _ _)
            simpa using h
          exact Nat.le_trans hl.1 hge
        · have hle : (joinRows (.left w) p l r fetch).length ≤
              l.length * max 1 (capNat fetch r.length) := by
            simp only [joinRows]
            apply length_flatMap_le_mul _ (max 1 (capNat fetch r.length)) l
            intro a _
            rw [length_extend_some]
            exact Nat.max_le.mpr ⟨Nat.le_max_left _ _,
              Nat.le_trans (hits_length_le p fetch a r) (Nat.le_max_right _ _)⟩
          exact Nat.le_trans hle (optMul_sound hl.2 hcapMax hu)
  | right w =>
    unfold joinCardBound
    dsimp only
    by_cases hzero : (p.staticStatus.isUnsat || bl.upper == some 0) = true
    · simp only [hzero, ↓reduceIte]
      have hlen : (joinRows (.right w) p l r fetch).length = r.length := by
        simp only [Bool.or_eq_true] at hzero
        rcases hzero with hu | hl0
        · simp only [joinRows, List.length_append, List.length_map]
          have h1 : (l.flatMap fun a =>
              extend a none (limitRows fetch (r.filter fun b => test p (a ++ b)))).length = 0 := by
            have := length_flatMap_eq_mul
              (fun a => extend a none (limitRows fetch (r.filter fun b => test p (a ++ b)))) 0 l
              (fun a _ => by simp [hits_eq_nil_of_unsat hu fetch a r, extend])
            simpa using this
          have h2 : r.filter (fun b => !(l.any fun a => test p (a ++ b))) = r :=
            List.filter_eq_self.mpr (fun b _ => by
              have : l.any (fun a => test p (a ++ b)) = false := by
                cases h : l.any (fun a => test p (a ++ b))
                · rfl
                · rcases List.any_eq_true.mp h with ⟨a, _, hab⟩
                  rw [Pred.test_of_alwaysUnsat hu (a ++ b)] at hab
                  cases hab
              simp [this])
          rw [h1, h2]; simp
        · have hlu : bl.upper = some 0 := by simpa using hl0
          have hlnil : l = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp (hl.2 0 hlu))
          subst hlnil
          simp [joinRows]
      exact ⟨hlen ▸ hr.1, fun u hu => hlen ▸ hr.2 u hu⟩
    · simp only [hzero, Bool.false_eq_true, ↓reduceIte]
      by_cases hall : (p.staticStatus.isTrue && decide (bl.lower > 0)) = true
      · simp only [hall, ↓reduceIte]
        have ⟨ht, hpos⟩ := Bool.and_eq_true _ _ |>.mp hall
        have hlpos : 0 < l.length := Nat.lt_of_lt_of_le (of_decide_eq_true hpos) hl.1
        have hlen : (joinRows (.right w) p l r fetch).length = l.length * capNat fetch r.length := by
          simp only [joinRows, List.length_append, List.length_map]
          have h1 : (l.flatMap fun a =>
              extend a none (limitRows fetch (r.filter fun b => test p (a ++ b)))).length =
              l.length * capNat fetch r.length :=
            length_flatMap_eq_mul _ (capNat fetch r.length) l
              (fun a _ => by rw [length_extend_none, hits_length_of_true ht fetch a r])
          have h2 : r.filter (fun b => !(l.any fun a => test p (a ++ b))) = [] := by
            apply List.filter_eq_nil_iff.mpr
            intro b _
            cases l with
            | nil => simp at hlpos
            | cons a _ => simp [Pred.test_of_alwaysTrue ht (a ++ b)]
          rw [h1, h2]; simp
        refine ⟨?_, fun u hu => ?_⟩
        · rw [hlen]; exact Nat.mul_le_mul hl.1 (capNat_mono fetch hr.1)
        · rw [hlen]; exact optMul_sound hl.2 (capOpt_sound hr) hu
      · simp only [hall, Bool.false_eq_true, ↓reduceIte]
        cases fetch with
        | none =>
          have hlen : (joinRows (.right w) p l r none).length =
              (l.flatMap fun a => r.filter fun b => test p (a ++ b)).length +
              (r.filter fun b => !(l.any fun a => test p (a ++ b))).length := by
            simp only [joinRows, limitRows, List.length_append, List.length_map]
            congr 1
            rw [List.length_flatMap, List.length_flatMap]
            congr 1
            apply List.map_congr_left
            intro a _
            exact length_extend_none a _
          refine ⟨?_, fun u hu => ?_⟩
          · rw [hlen]; exact Nat.le_trans hr.1 (right_join_lower_bound (fun a b => test p (a ++ b)) l r)
          · rw [hlen]
            exact Nat.le_trans (right_join_upper_bound (fun a b => test p (a ++ b)) l r)
              (optMax_sound hr.2 (fun um hum => optMul_sound hl.2 hr.2 hum) hu)
        | some f =>
          refine ⟨Nat.zero_le _, fun u hu => ?_⟩
          simp only [joinRows, List.length_append, List.length_map]
          have h1 : (l.flatMap fun a =>
              extend a none (limitRows (some f) (r.filter fun b => test p (a ++ b)))).length ≤
              l.length * capNat (some f) r.length :=
            length_flatMap_le_mul _ (capNat (some f) r.length) l
              (fun a _ => by rw [length_extend_none]; exact hits_length_le p (some f) a r)
          have h2 : (r.filter fun b => !(l.any fun a => test p (a ++ b))).length ≤ r.length :=
            List.length_filter_le _ _
          exact Nat.le_trans (Nat.add_le_add h1 h2)
            (optAdd_sound (fun um hum => optMul_sound hl.2 (capOpt_sound hr) hum) hr.2 hu)
  | full u_w v_w =>
    unfold joinCardBound
    dsimp only
    by_cases hu : p.staticStatus.isUnsat = true
    · simp only [hu, ↓reduceIte]
      have hlen : (joinRows (.full u_w v_w) p l r fetch).length = l.length + r.length := by
        simp only [joinRows, List.length_append, List.length_map]
        have h1 : (l.flatMap fun a =>
            extend a (some v_w) (limitRows fetch (r.filter fun b => test p (a ++ b)))).length =
            l.length := by
          have := length_flatMap_eq_mul
            (fun a => extend a (some v_w) (limitRows fetch (r.filter fun b => test p (a ++ b)))) 1 l
            (fun a _ => by simp [hits_eq_nil_of_unsat hu fetch a r, extend])
          simpa using this
        have h2 : r.filter (fun b => !(l.any fun a => test p (a ++ b))) = r :=
          List.filter_eq_self.mpr (fun b _ => by
            have : l.any (fun a => test p (a ++ b)) = false := by
              cases h : l.any (fun a => test p (a ++ b))
              · rfl
              · rcases List.any_eq_true.mp h with ⟨a, _, hab⟩
                rw [Pred.test_of_alwaysUnsat hu (a ++ b)] at hab
                cases hab
            simp [this])
        rw [h1, h2]
      refine ⟨?_, fun u hbu => ?_⟩
      · rw [hlen]; exact Nat.add_le_add hl.1 hr.1
      · rw [hlen]; exact optAdd_sound hl.2 hr.2 hbu
    · simp only [hu, Bool.false_eq_true, ↓reduceIte]
      by_cases hl0 : (bl.upper == some 0) = true
      · simp only [hl0, ↓reduceIte]
        have hlu : bl.upper = some 0 := by simpa using hl0
        have hlnil : l = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp (hl.2 0 hlu))
        subst hlnil
        have hlen : (joinRows (.full u_w v_w) p [] r fetch).length = r.length := by simp [joinRows]
        exact ⟨hlen ▸ hr.1, fun u hbu => hlen ▸ hr.2 u hbu⟩
      · simp only [hl0, Bool.false_eq_true, ↓reduceIte]
        by_cases hr0 : (br.upper == some 0) = true
        · simp only [hr0, ↓reduceIte]
          have hru : br.upper = some 0 := by simpa using hr0
          have hrnil : r = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp (hr.2 0 hru))
          subst hrnil
          have hlen : (joinRows (.full u_w v_w) p l [] fetch).length = l.length := by
            simp only [joinRows, List.filter_nil, List.map_nil, List.append_nil]
            have := length_flatMap_eq_mul
              (fun a => extend a (some v_w) (limitRows fetch [])) 1 l
              (fun a _ => by cases fetch <;> simp [limitRows, extend])
            simpa using this
          exact ⟨hlen ▸ hl.1, fun u hbu => hlen ▸ hl.2 u hbu⟩
        · simp only [hr0, Bool.false_eq_true, ↓reduceIte]
          have hcapMax : ∀ u, (capOpt fetch br.upper).map (max 1) = some u →
              max 1 (capNat fetch r.length) ≤ u := by
            intro u hbu
            cases hc : capOpt fetch br.upper with
            | none => simp [hc] at hbu
            | some v =>
              simp [hc] at hbu; subst hbu
              exact Nat.max_le.mpr ⟨Nat.le_max_left _ _,
                Nat.le_trans (capOpt_sound hr v hc) (Nat.le_max_right _ _)⟩
          by_cases hall : (p.staticStatus.isTrue && decide (bl.lower > 0)) = true
          · simp only [hall, ↓reduceIte]
            have ⟨ht, hpos⟩ := Bool.and_eq_true _ _ |>.mp hall
            have hlpos : 0 < l.length := Nat.lt_of_lt_of_le (of_decide_eq_true hpos) hl.1
            have hlen : (joinRows (.full u_w v_w) p l r fetch).length =
                l.length * max 1 (capNat fetch r.length) := by
              simp only [joinRows, List.length_append, List.length_map]
              have h1 : (l.flatMap fun a =>
                  extend a (some v_w) (limitRows fetch (r.filter fun b => test p (a ++ b)))).length =
                  l.length * max 1 (capNat fetch r.length) :=
                length_flatMap_eq_mul _ (max 1 (capNat fetch r.length)) l
                  (fun a _ => by rw [length_extend_some, hits_length_of_true ht fetch a r])
              have h2 : r.filter (fun b => !(l.any fun a => test p (a ++ b))) = [] := by
                apply List.filter_eq_nil_iff.mpr
                intro b _
                cases l with
                | nil => simp at hlpos
                | cons a _ => simp [Pred.test_of_alwaysTrue ht (a ++ b)]
              rw [h1, h2]; simp
            refine ⟨?_, fun u hbu => ?_⟩
            · rw [hlen]
              exact Nat.mul_le_mul hl.1 (Nat.max_le.mpr ⟨Nat.le_max_left _ _,
                Nat.le_trans (capNat_mono fetch hr.1) (Nat.le_max_right _ _)⟩)
            · rw [hlen]
              exact optMul_sound hl.2 hcapMax hbu
          · simp only [hall, Bool.false_eq_true, ↓reduceIte]
            cases fetch with
            | none =>
              have hlen : (joinRows (.full u_w v_w) p l r none).length =
                  (l.flatMap fun a => extend a (some v_w) (r.filter fun b => test p (a ++ b))).length +
                  (r.filter fun b => !(l.any fun a => test p (a ++ b))).length := by
                simp [joinRows, limitRows]
              refine ⟨?_, fun u hbu => ?_⟩
              · rw [hlen]
                have hgeL : l.length ≤ (l.flatMap fun a =>
                    extend a (some v_w) (r.filter fun b => test p (a ++ b))).length := by
                  have := mul_le_length_flatMap
                    (fun a => extend a (some v_w) (r.filter fun b => test p (a ++ b))) 1 l
                    (fun a _ => by rw [length_extend_some]; exact Nat.le_max_left _ _)
                  simpa using this
                have hgeHits : (l.flatMap fun a => r.filter fun b => test p (a ++ b)).length ≤
                    (l.flatMap fun a =>
                      extend a (some v_w) (r.filter fun b => test p (a ++ b))).length :=
                  length_flatMap_le_of_le _ _ l
                    (fun a _ => by rw [length_extend_some]; exact Nat.le_max_right _ _)
                have hgeR := Nat.le_trans
                  (right_join_lower_bound (fun a b => test p (a ++ b)) l r)
                  (Nat.add_le_add_right hgeHits _)
                exact Nat.max_le.mpr ⟨Nat.le_trans hl.1 (Nat.le_trans hgeL (Nat.le_add_right _ _)),
                                      Nat.le_trans hr.1 hgeR⟩
              · rw [hlen]
                exact Nat.le_trans
                  (full_join_upper_bound (fun a b => test p (a ++ b)) v_w l r)
                  (optMax_sound (fun ua hua => optAdd_sound hl.2 hr.2 hua)
                    (fun um hum => optMul_sound hl.2 hr.2 hum) hbu)
            | some f =>
              refine ⟨?_, fun u hbu => ?_⟩
              · simp only [joinRows, List.length_append, List.length_map]
                have hgeL : l.length ≤ (l.flatMap fun a =>
                    extend a (some v_w) (limitRows (some f) (r.filter fun b => test p (a ++ b)))).length := by
                  have := mul_le_length_flatMap
                    (fun a => extend a (some v_w) (limitRows (some f) (r.filter fun b => test p (a ++ b)))) 1 l
                    (fun a _ => by rw [length_extend_some]; exact Nat.le_max_left _ _)
                  simpa using this
                exact Nat.le_trans hl.1 (Nat.le_trans hgeL (Nat.le_add_right _ _))
              · simp only [joinRows, List.length_append, List.length_map]
                have h1 : (l.flatMap fun a =>
                    extend a (some v_w) (limitRows (some f) (r.filter fun b => test p (a ++ b)))).length ≤
                    l.length * max 1 (capNat (some f) r.length) :=
                  length_flatMap_le_mul _ (max 1 (capNat (some f) r.length)) l
                    (fun a _ => by
                      rw [length_extend_some]
                      exact Nat.max_le.mpr ⟨Nat.le_max_left _ _,
                        Nat.le_trans (hits_length_le p (some f) a r) (Nat.le_max_right _ _)⟩)
                have h2 : (r.filter fun b => !(l.any fun a => test p (a ++ b))).length ≤ r.length :=
                  List.length_filter_le _ _
                exact Nat.le_trans (Nat.add_le_add h1 h2)
                  (optAdd_sound (fun um hum => optMul_sound hl.2 hcapMax hum) hr.2 hbu)

end SummonDB.DAG
