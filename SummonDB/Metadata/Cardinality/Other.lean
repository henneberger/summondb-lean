import SummonDB.Metadata.Cardinality.Basic
import SummonDB.Metadata.Cardinality.Join

namespace SummonDB.DAG
open CardinalityLemmas
theorem asofCardBound_sound (spec : AsOf) {bl br : CardBound} {l r : Table}
    (hl : bl.holds l) (hr : br.holds r) :
    (asofCardBound spec bl br).holds (spec.run l r) := by
  unfold asofCardBound AsOf.run
  cases hrw : spec.rightWidth with
  | some w =>
    simp only [Option.isSome_some, ↓reduceIte]
    have hlen : (l.flatMap fun a =>
        let hit := (orderRows [{ col := spec.rightTime, descending := true }] r).find? fun b =>
          let ord := (Row.atCol b spec.rightTime).compare? (Row.atCol a spec.leftTime)
          ord.any (· != .gt) && test spec.condition (a ++ b)
        extend a (some w) hit.toList).length = l.length := by
      have := length_flatMap_eq_mul (fun a =>
        let hit := (orderRows [{ col := spec.rightTime, descending := true }] r).find? fun b =>
          let ord := (Row.atCol b spec.rightTime).compare? (Row.atCol a spec.leftTime)
          ord.any (· != .gt) && test spec.condition (a ++ b)
        extend a (some w) hit.toList) 1 l (fun a _ => by
          rw [length_extend_some]
          cases (orderRows [{ col := spec.rightTime, descending := true }] r).find? _ <;> simp)
      simpa using this
    exact ⟨hlen ▸ hl.1, fun u hu => hlen ▸ hl.2 u hu⟩
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    by_cases hzero : (br.upper == some 0 || spec.condition.staticStatus.isUnsat) = true
    · simp only [hzero, ↓reduceIte]
      have hnil : (l.flatMap fun a =>
          let hit := (orderRows [{ col := spec.rightTime, descending := true }] r).find? fun b =>
            let ord := (Row.atCol b spec.rightTime).compare? (Row.atCol a spec.leftTime)
            ord.any (· != .gt) && test spec.condition (a ++ b)
          extend a none hit.toList) = [] := by
        apply List.flatMap_eq_nil_iff.mpr
        intro a _
        simp only [Bool.or_eq_true] at hzero
        rcases hzero with hr0 | hu
        · have hru : br.upper = some 0 := by simpa using hr0
          have hrnil : r = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp (hr.2 0 hru))
          have hord : orderRows [{ col := spec.rightTime, descending := true }] r = [] :=
            List.eq_nil_of_length_eq_zero (by rw [(orderRows_perm _ r).length_eq, hrnil]; rfl)
          simp [hord, extend]
        · have hfind : ((orderRows [{ col := spec.rightTime, descending := true }] r).find? fun b =>
              let ord := (Row.atCol b spec.rightTime).compare? (Row.atCol a spec.leftTime)
              ord.any (· != .gt) && test spec.condition (a ++ b)) = none := by
            apply List.find?_eq_none.mpr
            intro b _
            simp [Pred.test_of_alwaysUnsat hu (a ++ b)]
          simp [hfind, extend]
      rw [hnil]; exact CardBound.holds_exact []
    · simp only [hzero, Bool.false_eq_true, ↓reduceIte]
      refine ⟨Nat.zero_le _, fun u hu => ?_⟩
      have hle : (l.flatMap fun a =>
          let hit := (orderRows [{ col := spec.rightTime, descending := true }] r).find? fun b =>
            let ord := (Row.atCol b spec.rightTime).compare? (Row.atCol a spec.leftTime)
            ord.any (· != .gt) && test spec.condition (a ++ b)
          extend a none hit.toList).length ≤ l.length := by
        have := length_flatMap_le_mul (fun a =>
          let hit := (orderRows [{ col := spec.rightTime, descending := true }] r).find? fun b =>
            let ord := (Row.atCol b spec.rightTime).compare? (Row.atCol a spec.leftTime)
            ord.any (· != .gt) && test spec.condition (a ++ b)
          extend a none hit.toList) 1 l (fun a _ => by
            rw [length_extend_none]
            cases (orderRows [{ col := spec.rightTime, descending := true }] r).find? _ <;> simp)
        simpa using this
      exact Nat.le_trans hle (hl.2 u hu)

theorem repeatUnionCardBound_sound (spec : Iteration) {bl br : CardBound} {l r : Table}
    (hl : bl.holds l) (hr : br.holds r) :
    (repeatUnionCardBound spec bl br).holds (spec.run l r) := by
  unfold repeatUnionCardBound Iteration.run iterateRows
  refine ⟨?_, fun u hu => ?_⟩
  · cases hall : spec.all
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hge := le_length_iterateRows_go false
        (fun delta => (joinRows .inner spec.condition delta r).map (SummonDB.project spec.project))
        spec.limit l.eraseDups l.eraseDups
      have h1 := min_one_le_length_eraseDups l
      exact Nat.le_trans (Nat.le_min.mpr ⟨Nat.min_le_left _ _,
        Nat.le_trans (Nat.min_le_right _ _) hl.1⟩) (Nat.le_trans h1 hge)
    · simp only [↓reduceIte]
      have hge := le_length_iterateRows_go true
        (fun delta => (joinRows .inner spec.condition delta r).map (SummonDB.project spec.project))
        spec.limit l l
      exact Nat.le_trans hl.1 hge
  · let adv := fun delta =>
      (joinRows .inner spec.condition delta r).map (SummonDB.project spec.project)
    let init := if spec.all then l else l.eraseDups
    have hinit : init.length ≤ l.length := by
      dsimp only [init]
      cases spec.all
      · exact length_eraseDups_le l
      · exact Nat.le_refl _
    have hadv_r : ∀ d, (adv d).length ≤ d.length * r.length := by
      intro d
      simp only [adv, List.length_map]
      simpa [capNat, Option.elim] using inner_join_length_le spec.condition none d r
    by_cases hl0 : (bl.upper == some 0) = true
    · simp only [hl0, ↓reduceIte] at hu
      cases hu
      have hlu : bl.upper = some 0 := by simpa using hl0
      have hlnil : l = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp (hl.2 0 hlu))
      have hinit0 : init.length = 0 := Nat.le_zero.mp (by simpa [hlnil] using hinit)
      have hle := length_iterateRows_go_le spec.all adv r.length hadv_r spec.limit init init
      rw [hinit0] at hle
      have hru : repeatUpper 0 0 r.length spec.limit = 0 := by
        cases spec.limit <;> simp [repeatUpper]
      rw [hru] at hle
      exact hle
    · simp only [hl0, Bool.false_eq_true, ↓reduceIte] at hu
      by_cases hstop : (spec.limit == 0 || br.upper == some 0 || spec.condition.staticStatus.isUnsat) = true
      · simp only [hstop, ↓reduceIte] at hu
        have hlu : l.length ≤ u := hl.2 u hu
        simp only [Bool.or_eq_true] at hstop
        rcases hstop with (hlim | hr0) | hunsat
        · have hlim0 : spec.limit = 0 := by simpa using hlim
          rw [hlim0]; simp only [iterateRows.go]; exact Nat.le_trans hinit hlu
        · have hru : br.upper = some 0 := by simpa using hr0
          have hrnil : r = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp (hr.2 0 hru))
          have hadv0 : ∀ d, (adv d).length ≤ d.length * 0 := by
            intro d; simpa [hrnil] using hadv_r d
          have hle := length_iterateRows_go_le spec.all adv 0 hadv0 spec.limit init init
          rw [repeatUpper_zero_r] at hle
          exact Nat.le_trans hle (Nat.le_trans hinit hlu)
        · have hadv0 : ∀ d, (adv d).length ≤ d.length * 0 := by
            intro d; simp [adv, inner_join_eq_nil_of_unsat hunsat none d r]
          have hle := length_iterateRows_go_le spec.all adv 0 hadv0 spec.limit init init
          rw [repeatUpper_zero_r] at hle
          exact Nat.le_trans hle (Nat.le_trans hinit hlu)
      · simp only [hstop, Bool.false_eq_true, ↓reduceIte] at hu
        cases hlu : bl.upper <;> cases hru : br.upper <;> simp [hlu, hru] at hu
        rename_i s rk
        subst hu
        have hs : init.length ≤ s := Nat.le_trans hinit (hl.2 s hlu)
        have hrk : r.length ≤ rk := hr.2 rk hru
        have hadv_rk : ∀ d, (adv d).length ≤ d.length * rk :=
          fun d => Nat.le_trans (hadv_r d) (Nat.mul_le_mul_left _ hrk)
        have hle := length_iterateRows_go_le spec.all adv rk hadv_rk spec.limit init init
        exact Nat.le_trans hle (repeatUpper_mono spec.limit init.length s init.length s hs hs)

theorem tableModifyCardBound_sound (op : Modification) {bold binput : CardBound}
    {old input : Table} (hold : bold.holds old) (hin : binput.holds input) :
    (tableModifyCardBound op bold binput).holds (op.run old input) := by
  cases op with
  | insert =>
    simp only [tableModifyCardBound, Modification.run, CardBound.add, CardBound.holds, List.length_append]
    exact ⟨Nat.add_le_add hold.1 hin.1, fun u hu => optAdd_sound hold.2 hin.2 hu⟩
  | delete =>
    simpa [tableModifyCardBound, Modification.run, setRows] using
      minusCardBound_sound true hold hin
  | update p es =>
    simp only [tableModifyCardBound, Modification.run]
    have hlen := length_updateRows (test p) (project es) old input
    exact ⟨hlen ▸ hold.1, fun u hu => hlen ▸ hold.2 u hu⟩

end SummonDB.DAG
