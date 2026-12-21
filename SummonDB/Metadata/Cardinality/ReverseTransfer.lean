import SummonDB.Metadata.Cardinality.Transfer
import SummonDB.Metadata.Cardinality.Bounds
import SummonDB.Metadata.Cardinality

namespace SummonDB

/-!
# Checked Bound Meets, Clamped Cost Estimates, and Reverse Inequality Propagation

Extends forward certified cardinality transfer (`SummonDB.Metadata.Cardinality.Transfer`) with:

- `CardBound.consistent` and `CardBound.meetChecked`: contradiction-detecting meet that
  returns `none` on inconsistent intervals and never certifies emptiness from a contradiction.
- `clampEstimate`: clamps a raw cost-model estimate into a certified `CardBound` interval
  without ever promoting an estimate into certified evidence.
- Reverse inequality transfers (`reverseFilter`, `reverseSemi`, `reverseAnti`, `reverseSort`,
  `Node.reverseBounds`) and their soundness theorems.
- `propagateBoundsWorklist`: bounded forward + reverse worklist propagation over a relational DAG,
  stopping safely on budget exhaustion and returning `none` upon any contradiction.
-/

namespace CardBound

/-- A cardinality bound is consistent iff its lower bound does not exceed its optional upper bound. -/
def consistent (b : CardBound) : Bool :=
  b.upper.all (b.lower ≤ ·)

/-- Checked intersection of two bounds. Returns `none` if the combined interval is inconsistent
    (`lower > upper`), and never certifies emptiness from an inconsistent interval. -/
def meetChecked (a b : CardBound) : Option CardBound :=
  let m := CardBound.meet a b
  if m.consistent then some m else none

theorem consistent_iff (b : CardBound) :
    b.consistent = true ↔ ∀ u, b.upper = some u → b.lower ≤ u := by
  cases hu : b.upper with
  | none => simp [consistent, hu]
  | some u => simp [consistent, hu]

theorem consistent_of_holds {b : CardBound} {t : Table} (h : b.holds t) :
    b.consistent = true := by
  rw [consistent_iff]
  intro u hu
  exact Nat.le_trans h.1 (h.2 u hu)

theorem not_holds_of_inconsistent {b : CardBound} (hi : b.consistent = false) (t : Table) :
    ¬ b.holds t := by
  intro h
  have hc := consistent_of_holds h
  rw [hi] at hc
  cases hc

theorem meetChecked_consistent {a b c : CardBound} (hm : meetChecked a b = some c) :
    c.consistent = true := by
  unfold meetChecked at hm
  dsimp only at hm
  split at hm
  · rename_i hc
    cases hm
    exact hc
  · cases hm

theorem meetChecked_sound {a b c : CardBound} {t : Table}
    (hm : meetChecked a b = some c) (ha : a.holds t) (hb : b.holds t) :
    c.holds t := by
  unfold meetChecked at hm
  dsimp only at hm
  split at hm
  · cases hm
    exact holds_meet ha hb
  · cases hm

theorem meetChecked_eq_some_of_holds {a b : CardBound} {t : Table}
    (ha : a.holds t) (hb : b.holds t) :
    meetChecked a b = some (meet a b) := by
  unfold meetChecked
  have hc : (meet a b).consistent = true := consistent_of_holds (holds_meet ha hb)
  simp [hc]

theorem not_holds_of_meetChecked_none {a b : CardBound} (hm : meetChecked a b = none) (t : Table) :
    ¬ (a.holds t ∧ b.holds t) := by
  rintro ⟨ha, hb⟩
  have hsome := meetChecked_eq_some_of_holds ha hb
  rw [hm] at hsome
  cases hsome

end CardBound

/-- Alias for `CardBound.meetChecked_sound` in the `SummonDB` namespace. -/
theorem meetChecked_sound {a b c : CardBound} {t : Table}
    (hm : CardBound.meetChecked a b = some c) (ha : a.holds t) (hb : b.holds t) :
    c.holds t :=
  CardBound.meetChecked_sound hm ha hb

/-- Clamp a cost-model estimate `est` into `[b.lower, b.upper]` without turning an estimate
    into a certified `CardBound`. -/
def clampEstimate (est : Nat) (b : CardBound) : Nat :=
  let loClamped := max b.lower est
  match b.upper with
  | none => loClamped
  | some u => min loClamped u

theorem clampEstimate_ge_lower {est : Nat} {b : CardBound} (hc : b.consistent = true) :
    b.lower ≤ clampEstimate est b := by
  unfold clampEstimate
  cases hu : b.upper with
  | none => exact Nat.le_max_left _ _
  | some u =>
    have hle : b.lower ≤ u := (CardBound.consistent_iff b).mp hc u hu
    exact Nat.le_min.mpr ⟨Nat.le_max_left _ _, hle⟩

theorem clampEstimate_le_upper {est : Nat} {b : CardBound} {u : Nat} (hu : b.upper = some u) :
    clampEstimate est b ≤ u := by
  simp only [clampEstimate, hu]
  exact Nat.min_le_right _ _

theorem clampEstimate_eq_of_in_bounds {est : Nat} {b : CardBound}
    (hlo : b.lower ≤ est) (hhi : ∀ u, b.upper = some u → est ≤ u) :
    clampEstimate est b = est := by
  unfold clampEstimate
  have hmax : max b.lower est = est := Nat.max_eq_right hlo
  rw [hmax]
  cases hu : b.upper with
  | none => rfl
  | some u => exact Nat.min_eq_left (hhi u hu)

theorem clampEstimate_exact (est n : Nat) :
    clampEstimate est (CardBound.exact n) = n := by
  simp only [clampEstimate, CardBound.exact]
  omega

theorem clampEstimate_unknown (est : Nat) :
    clampEstimate est CardBound.unknown = est := by
  simp [clampEstimate, CardBound.unknown]

namespace DAG
open CardinalityLemmas

/-! ## Per-Operator Reverse Inequality Transfers -/

/-- Reverse transfer for `filter` / `calc`: output lower bound pushes onto the input lower bound. -/
def reverseFilter (bOut : CardBound) : CardBound :=
  CardBound.atLeast bOut.lower

/-- Reverse transfer for `semi` join: output lower bound pushes onto the left input lower bound. -/
def reverseSemi (bOut : CardBound) : CardBound :=
  CardBound.atLeast bOut.lower

/-- Reverse transfer for `anti` join: output lower bound pushes onto the left input lower bound. -/
def reverseAnti (bOut : CardBound) : CardBound :=
  CardBound.atLeast bOut.lower

/-- Reverse transfer for `sort` (with `OFFSET` and optional `FETCH`/`LIMIT`):
    - When `off = 0` and `fetch = none`, preserves `bOut` exactly.
    - When `bOut.lower > 0`, child has at least `bOut.lower + off` rows.
    - When `fetch = none`, an output upper bound `u` implies child has at most `u + off` rows. -/
def reverseSort (off : Nat) (fetch : Option Nat) (bOut : CardBound) : CardBound :=
  let lo := if bOut.lower > 0 then bOut.lower + off else 0
  let hi := match fetch with
    | none => bOut.upper.map (· + off)
    | some _ => none
  { lower := lo, upper := hi }

theorem reverseSort_zero_none (bOut : CardBound) :
    reverseSort 0 none bOut = bOut := by
  cases bOut with
  | mk lo hi =>
    cases lo <;> cases hi <;> simp [reverseSort]

theorem reverseFilter_sound (p : Pred) {bOut : CardBound} {t : Table}
    (h : bOut.holds (t.filter (test p))) :
    (reverseFilter bOut).holds t := by
  refine ⟨Nat.le_trans h.1 (List.length_filter_le _ _), fun _ hu => by cases hu⟩

theorem reverseCalc_sound (p : Pred) (es : List Expr) {bOut : CardBound} {t : Table}
    (h : bOut.holds ((t.filter (test p)).map (SummonDB.project es))) :
    (reverseFilter bOut).holds t := by
  have hlen : ((t.filter (test p)).map (SummonDB.project es)).length = (t.filter (test p)).length :=
    List.length_map ..
  exact reverseFilter_sound p ⟨hlen ▸ h.1, fun u hu => hlen ▸ h.2 u hu⟩

theorem reverseSemi_sound (p : Pred) (fetch : Option Nat) {bOut : CardBound} {l r : Table}
    (h : bOut.holds (joinRows .semi p l r fetch)) :
    (reverseSemi bOut).holds l := by
  refine ⟨Nat.le_trans h.1 (List.length_filter_le _ _), fun _ hu => by cases hu⟩

theorem reverseAnti_sound (p : Pred) (fetch : Option Nat) {bOut : CardBound} {l r : Table}
    (h : bOut.holds (joinRows .anti p l r fetch)) :
    (reverseAnti bOut).holds l := by
  refine ⟨Nat.le_trans h.1 (List.length_filter_le _ _), fun _ hu => by cases hu⟩

theorem reverseSort_sound (keys : List SortKey) (off : Nat) (fetch : Option Nat)
    {bOut : CardBound} {t : Table}
    (h : bOut.holds (limitRows fetch ((orderRows keys t).drop off))) :
    (reverseSort off fetch bOut).holds t := by
  have hord : (orderRows keys t).length = t.length := (orderRows_perm keys t).length_eq
  have hdrop : ((orderRows keys t).drop off).length = t.length - off := by
    rw [List.length_drop, hord]
  have hlim_le : (limitRows fetch ((orderRows keys t).drop off)).length ≤ t.length - off := by
    rw [length_limitRows, hdrop]
    cases fetch with
    | none => exact Nat.le_refl _
    | some f => exact Nat.min_le_right f _
  refine ⟨?_, fun u hu => ?_⟩
  · dsimp only [reverseSort]
    split
    · rename_i hpos
      have hlo : bOut.lower ≤ t.length - off := Nat.le_trans h.1 hlim_le
      omega
    · exact Nat.zero_le _
  · dsimp only [reverseSort] at hu
    cases fetch with
    | some _ => cases hu
    | none =>
      cases hbu : bOut.upper with
      | none => simp [hbu] at hu
      | some uOut =>
        simp only [hbu, Option.map, Option.some.injEq] at hu
        have hu' : u = uOut + off := hu.symm
        subst hu'
        have hhi : t.length - off ≤ uOut := by
          have := h.2 uOut hbu
          simpa [limitRows, hdrop] using this
        omega

/-- Reverse inequality constraints emitted by a DAG node `n` given an output bound `bOut`.
    Each pair `(r, bChild)` uses `n`'s relative child offset `r` (pointing to `p + 1 + r`). -/
def Node.reverseBounds (n : Node) (bOut : CardBound) : List (Nat × CardBound) :=
  match n with
  | .filter _ i | .calc _ _ i => [(i, reverseFilter bOut)]
  | .join .semi _ l _ | .correlate .semi _ _ l _ => [(l, reverseSemi bOut)]
  | .join .anti _ l _ | .correlate .anti _ _ l _ => [(l, reverseAnti bOut)]
  | .project _ i | .tableSpool i | .exchange _ i | .sortExchange _ _ i | .window _ i => [(i, bOut)]
  | .sort _ off fetch i => [(i, reverseSort off fetch bOut)]
  | .snapshot _ _ _ i | .matchRows _ i => [(i, CardBound.atLeast bOut.lower)]
  | .intersect _ l r => [(l, CardBound.atLeast bOut.lower), (r, CardBound.atLeast bOut.lower)]
  | .minus _ l _ => [(l, CardBound.atLeast bOut.lower)]
  | .asofJoin spec l _ =>
    if spec.rightWidth.isSome then [(l, bOut)] else [(l, CardBound.atLeast bOut.lower)]
  | _ => []

/-- Per-node soundness of `Node.reverseBounds`. -/
theorem Node.reverseBounds_sound (db : DB) (b : Nat → Table) (n : Node)
    {bOut : CardBound} (hout : bOut.holds (n.exec db b)) :
    ∀ r bChild, (r, bChild) ∈ n.reverseBounds bOut → bChild.holds (b r) := by
  intro r bChild hmem
  cases n with
  | filter p i =>
    simp only [Node.reverseBounds, List.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩
    exact reverseFilter_sound p hout
  | «calc» p es i =>
    simp only [Node.reverseBounds, List.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩
    exact reverseCalc_sound p es hout
  | project es i =>
    simp only [Node.reverseBounds, List.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩
    have hlen : ((b r).map (SummonDB.project es)).length = (b r).length := List.length_map ..
    exact ⟨hlen ▸ hout.1, fun u hu => hlen ▸ hout.2 u hu⟩
  | tableSpool i =>
    simp only [Node.reverseBounds, List.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩
    exact hout
  | exchange _ i =>
    simp only [Node.reverseBounds, List.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩
    exact hout
  | sortExchange _ keys i =>
    simp only [Node.reverseBounds, List.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩
    have hlen : (orderRows keys (b r)).length = (b r).length := (orderRows_perm keys (b r)).length_eq
    exact ⟨hlen ▸ hout.1, fun u hu => hlen ▸ hout.2 u hu⟩
  | window spec i =>
    simp only [Node.reverseBounds, List.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩
    have hlen : (spec.run (b r)).length = (b r).length := length_window_run spec (b r)
    exact ⟨hlen ▸ hout.1, fun u hu => hlen ▸ hout.2 u hu⟩
  | sort keys off fetch i =>
    simp only [Node.reverseBounds, List.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩
    exact reverseSort_sound keys off fetch hout
  | join k p i j =>
    cases k with
    | semi =>
      simp only [Node.reverseBounds, List.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩
      exact reverseSemi_sound p none hout
    | anti =>
      simp only [Node.reverseBounds, List.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩
      exact reverseAnti_sound p none hout
    | inner | left _ | right _ | full _ _ =>
      simp [Node.reverseBounds] at hmem
  | correlate k p fetch i j =>
    cases k with
    | semi =>
      simp only [Node.reverseBounds, List.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩
      exact reverseSemi_sound p fetch hout
    | anti =>
      simp only [Node.reverseBounds, List.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩
      exact reverseAnti_sound p fetch hout
    | inner | left _ | right _ | full _ _ =>
      simp [Node.reverseBounds] at hmem
  | snapshot _ _ _ i =>
    simp only [Node.reverseBounds, List.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩
    exact ⟨Nat.le_trans hout.1 (List.length_filter_le _ _), fun _ hu => by cases hu⟩
  | matchRows ps i =>
    simp only [Node.reverseBounds, List.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩
    exact ⟨Nat.le_trans hout.1 (matchSequence_length_le ps (b r)), fun _ hu => by cases hu⟩
  | intersect all i j =>
    simp only [Node.reverseBounds, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hle : (matchBag true (setRows all (b r)) (b j)).length ≤ (b r).length :=
        Nat.le_trans (length_matchBag_le_left true _ _) (length_setRows_le all (b r))
      exact ⟨Nat.le_trans hout.1 hle, fun _ hu => by cases hu⟩
    · have hle : (matchBag true (setRows all (b i)) (b r)).length ≤ (b r).length :=
        length_matchBag_true_le_right _ _
      exact ⟨Nat.le_trans hout.1 hle, fun _ hu => by cases hu⟩
  | minus all i j =>
    simp only [Node.reverseBounds, List.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩
    have hle : (matchBag false (setRows all (b r)) (b j)).length ≤ (b r).length :=
      Nat.le_trans (length_matchBag_le_left false _ _) (length_setRows_le all (b r))
    exact ⟨Nat.le_trans hout.1 hle, fun _ hu => by cases hu⟩
  | asofJoin spec i j =>
    simp only [Node.reverseBounds] at hmem
    cases hrw : spec.rightWidth with
    | some w =>
      simp only [hrw, Option.isSome_some, ↓reduceIte, List.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩
      have hlen : (spec.run (b r) (b j)).length = (b r).length := by
        unfold AsOf.run
        rw [hrw]
        have := length_flatMap_eq_mul
          (fun a => extend a (some w) ((orderRows [{ col := spec.rightTime, descending := true }] (b j)).find? fun x =>
            ((Row.atCol x spec.rightTime).compare? (Row.atCol a spec.leftTime)).any (· != .gt) &&
            test spec.condition (a ++ x)).toList) 1 (b r)
          (fun a _ => by
            rw [length_extend_some]
            cases List.find? _ _ <;> simp)
        simpa using this
      exact ⟨hlen ▸ hout.1, fun u hu => hlen ▸ hout.2 u hu⟩
    | none =>
      simp only [hrw, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, List.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩
      have hle : (spec.run (b r) (b j)).length ≤ (b r).length := by
        unfold AsOf.run
        rw [hrw]
        have := length_flatMap_le_mul
          (fun a => extend a none ((orderRows [{ col := spec.rightTime, descending := true }] (b j)).find? fun x =>
            ((Row.atCol x spec.rightTime).compare? (Row.atCol a spec.leftTime)).any (· != .gt) &&
            test spec.condition (a ++ x)).toList) 1 (b r)
          (fun a _ => by
            rw [length_extend_none]
            cases List.find? _ _ <;> simp)
        simpa using this
      exact ⟨Nat.le_trans hout.1 hle, fun _ hu => by cases hu⟩
  | scan _ | values _ _ | tableFunctionScan _ | aggregate _ _ | union _ _ _
  | uncollect _ _ _ | repeatUnion _ _ _ | tableModify _ _ _ =>
    simp [Node.reverseBounds] at hmem

/-! ## Bounded Forward + Reverse Worklist Propagation -/

/-- Update position `p` in `bs` by meeting with `b`. Returns `none` if a contradiction arises. -/
def updateBound (bs : List CardBound) (p : Nat) (b : CardBound) : Option (List CardBound) :=
  if p < bs.length then
    match CardBound.meetChecked (read bs p) b with
    | some m => some (bs.set p m)
    | none => none
  else if b.consistent then
    some bs
  else
    none

/-- Apply a list of `(nodeIndex, bound)` constraints sequentially, failing on any contradiction. -/
def applyBoundUpdates (bs : List CardBound) : List (Nat × CardBound) → Option (List CardBound)
  | [] => some bs
  | (p, b) :: rest =>
    match updateBound bs p b with
    | some bs' => applyBoundUpdates bs' rest
    | none => none

/-- Bottom-up forward sweep over indices `g.length - 1, ..., 0`. -/
def forwardPass (g : Graph) (bs : List CardBound) : Option (List CardBound) :=
  let rec go : Nat → List CardBound → Option (List CardBound)
    | 0, cur => some cur
    | k + 1, cur =>
      match g[k]? with
      | none => go k cur
      | some n =>
        let fwd := Node.cardBound TableBounds.none (fun r => read cur (k + 1 + r)) n
        match updateBound cur k fwd with
        | some cur' => go k cur'
        | none => none
  go g.length bs

/-- Top-down reverse sweep over indices `0, ..., g.length - 1`. -/
def reversePass (g : Graph) (bs : List CardBound) : Option (List CardBound) :=
  let rec go : Nat → List CardBound → Option (List CardBound)
    | 0, cur => some cur
    | rem + 1, cur =>
      let p := g.length - (rem + 1)
      match g[p]? with
      | none => go rem cur
      | some n =>
        let updates := (n.reverseBounds (read cur p)).map fun (r, bChild) => (p + 1 + r, bChild)
        match applyBoundUpdates cur updates with
        | some cur' => go rem cur'
        | none => none
  go g.length bs

/-- Bounded forward + reverse cardinality propagation worklist over DAG `g`.
    - Starts from `CardBound.unknown` at every node and applies `init`.
    - Runs up to `budget` alternating forward (bottom-up) and reverse (top-down) passes,
      stopping early on fixpoint or safely on budget exhaustion.
    - Returns `none` immediately if any contradictory bound is detected. -/
def propagateBoundsWorklist (budget : Nat) (g : Graph) (init : List (Nat × CardBound)) :
    Option (List CardBound) :=
  let rec loop : Nat → List CardBound → Option (List CardBound)
    | 0, cur => some cur
    | k + 1, cur =>
      match forwardPass g cur with
      | none => none
      | some cur1 =>
        match reversePass g cur1 with
        | none => none
        | some cur2 =>
          if cur2 == cur then some cur2 else loop k cur2
  let base := List.replicate g.length CardBound.unknown
  match applyBoundUpdates base init with
  | none => none
  | some seeded => loop budget seeded

/-! ## Soundness and Completeness of Worklist Propagation -/

private def BoundsValid (db : DB) (g : Graph) (bs : List CardBound) : Prop :=
  bs.length = g.length ∧ ∀ i, (read bs i).holds (read (tables db g) i)

private theorem read_tables_eq_exec (db : DB) (g : Graph) :
    ∀ {p : Nat} {n : Node}, g[p]? = some n →
      read (tables db g) p = n.exec db (fun r => read (tables db g) (p + 1 + r)) := by
  induction g with
  | nil =>
    intro p n h
    simp at h
  | cons m gs ih =>
    intro p n h
    cases p with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      cases h
      have harg : (fun r => read (tables db (m :: gs)) (0 + 1 + r)) = read (tables db gs) := by
        funext r
        have : 0 + 1 + r = r + 1 := by omega
        rw [this]
        rfl
      rw [harg]
      rfl
    | succ k =>
      simp only [List.getElem?_cons_succ] at h
      have harg : (fun r => read (tables db (m :: gs)) (k + 1 + 1 + r)) =
          (fun r => read (tables db gs) (k + 1 + r)) := by
        funext r
        have : k + 1 + 1 + r = (k + 1 + r) + 1 := by omega
        rw [this]
        rfl
      rw [harg]
      exact ih h

private theorem read_set_eq {α : Type} [Inhabited α] (xs : List α) {p : Nat} (hp : p < xs.length)
    (v : α) (i : Nat) :
    read (xs.set p v) i = if i = p then v else read xs i := by
  unfold read
  by_cases hi : i = p
  · subst hi
    simp [List.getElem?_set_self hp]
  · simp [hi, List.getElem?_set_ne (Ne.symm hi)]

private theorem boundsValid_replicate_unknown (db : DB) (g : Graph) :
    BoundsValid db g (List.replicate g.length CardBound.unknown) := by
  refine ⟨List.length_replicate, fun i => ?_⟩
  unfold read
  by_cases hi : i < g.length
  · simp [hi, CardBound.holds_unknown]
  · have hge : g.length ≤ i := Nat.le_of_not_lt hi
    have hnone : (List.replicate g.length CardBound.unknown)[i]? = none :=
      List.getElem?_eq_none (by simpa using hge)
    rw [hnone]
    exact CardBound.holds_default _

private theorem updateBound_preserves {db : DB} {g : Graph} {bs : List CardBound} {p : Nat}
    {b : CardBound} (hv : BoundsValid db g bs) (hb : b.holds (read (tables db g) p)) :
    ∃ bs', updateBound bs p b = some bs' ∧ BoundsValid db g bs' := by
  unfold updateBound
  by_cases hp : p < bs.length
  · simp only [hp, ↓reduceIte]
    have hsome := CardBound.meetChecked_eq_some_of_holds (hv.2 p) hb
    rw [hsome]
    refine ⟨bs.set p (CardBound.meet (read bs p) b), rfl, ?_, ?_⟩
    · simpa [List.length_set] using hv.1
    · intro i
      rw [read_set_eq bs hp]
      split
      · rename_i hi; subst hi
        exact CardBound.holds_meet (hv.2 i) hb
      · exact hv.2 i
  · simp only [hp, ↓reduceIte, CardBound.consistent_of_holds hb]
    exact ⟨bs, rfl, hv⟩

private theorem applyBoundUpdates_preserves {db : DB} {g : Graph} {bs : List CardBound}
    {updates : List (Nat × CardBound)}
    (hv : BoundsValid db g bs)
    (hu : ∀ p b, (p, b) ∈ updates → b.holds (read (tables db g) p)) :
    ∃ bs', applyBoundUpdates bs updates = some bs' ∧ BoundsValid db g bs' := by
  induction updates generalizing bs with
  | nil => exact ⟨bs, rfl, hv⟩
  | cons hd tl ih =>
    rcases hd with ⟨p, b⟩
    have hb : b.holds (read (tables db g) p) := hu p b (List.mem_cons_self)
    rcases updateBound_preserves hv hb with ⟨bs1, hupd, hv1⟩
    simp only [applyBoundUpdates, hupd]
    exact ih hv1 (fun p' b' hmem => hu p' b' (List.mem_cons_of_mem _ hmem))

private theorem forwardPass_go_preserves {db : DB} {g : Graph} :
    ∀ (k : Nat) (bs : List CardBound), BoundsValid db g bs →
      ∃ bs', forwardPass.go g k bs = some bs' ∧ BoundsValid db g bs'
  | 0, bs, hv => ⟨bs, rfl, hv⟩
  | k + 1, bs, hv => by
    unfold forwardPass.go
    cases hget : g[k]? with
    | none => exact forwardPass_go_preserves k bs hv
    | some n =>
      have hfwd : (Node.cardBound TableBounds.none (fun r => read bs (k + 1 + r)) n).holds
          (read (tables db g) k) := by
        rw [read_tables_eq_exec db g hget]
        exact Node.cardBound_sound TableBounds.none db (TableBounds.holds_none db)
          (fun r => read bs (k + 1 + r)) (fun r => read (tables db g) (k + 1 + r))
          (fun r => hv.2 (k + 1 + r)) n
      rcases updateBound_preserves hv hfwd with ⟨bs1, hupd, hv1⟩
      simp only [hupd]
      exact forwardPass_go_preserves k bs1 hv1

private theorem forwardPass_preserves {db : DB} {g : Graph} {bs : List CardBound}
    (hv : BoundsValid db g bs) :
    ∃ bs', forwardPass g bs = some bs' ∧ BoundsValid db g bs' :=
  forwardPass_go_preserves g.length bs hv

private theorem reversePass_go_preserves {db : DB} {g : Graph} :
    ∀ (rem : Nat) (bs : List CardBound), BoundsValid db g bs →
      ∃ bs', reversePass.go g rem bs = some bs' ∧ BoundsValid db g bs'
  | 0, bs, hv => ⟨bs, rfl, hv⟩
  | rem + 1, bs, hv => by
    unfold reversePass.go
    dsimp only
    cases hget : g[g.length - (rem + 1)]? with
    | none => exact reversePass_go_preserves rem bs hv
    | some n =>
      have hout : (read bs (g.length - (rem + 1))).holds
          (n.exec db (fun r => read (tables db g) (g.length - (rem + 1) + 1 + r))) := by
        rw [← read_tables_eq_exec db g hget]
        exact hv.2 (g.length - (rem + 1))
      have hupd_ok : ∀ q bChild,
          (q, bChild) ∈ (n.reverseBounds (read bs (g.length - (rem + 1)))).map
            (fun x => (g.length - (rem + 1) + 1 + x.fst, x.snd)) →
          bChild.holds (read (tables db g) q) := by
        intro q bChild hmem
        simp only [List.mem_map, Prod.exists] at hmem
        rcases hmem with ⟨r, bc, hrb, heq⟩
        cases heq
        exact Node.reverseBounds_sound db
          (fun r => read (tables db g) (g.length - (rem + 1) + 1 + r)) n hout r bChild hrb
      rcases applyBoundUpdates_preserves hv hupd_ok with ⟨bs1, happ, hv1⟩
      dsimp only
      rw [happ]
      exact reversePass_go_preserves rem bs1 hv1

private theorem reversePass_preserves {db : DB} {g : Graph} {bs : List CardBound}
    (hv : BoundsValid db g bs) :
    ∃ bs', reversePass g bs = some bs' ∧ BoundsValid db g bs' :=
  reversePass_go_preserves g.length bs hv

private theorem propagateBoundsWorklist_loop_preserves {db : DB} {g : Graph} :
    ∀ (k : Nat) (bs : List CardBound), BoundsValid db g bs →
      ∃ bs', propagateBoundsWorklist.loop g k bs = some bs' ∧ BoundsValid db g bs'
  | 0, bs, hv => ⟨bs, rfl, hv⟩
  | k + 1, bs, hv => by
    unfold propagateBoundsWorklist.loop
    rcases forwardPass_preserves hv with ⟨bs1, hfwd, hv1⟩
    rw [hfwd]
    dsimp only
    rcases reversePass_preserves hv1 with ⟨bs2, hrev, hv2⟩
    rw [hrev]
    dsimp only
    by_cases heq : (bs2 == bs) = true
    · simp only [heq, ↓reduceIte]
      exact ⟨bs2, rfl, hv2⟩
    · simp only [heq, Bool.false_eq_true, ↓reduceIte]
      exact propagateBoundsWorklist_loop_preserves k bs2 hv2

/-- When all initial bounds hold on `db`, `propagateBoundsWorklist` never reports a contradiction
    and every returned node bound holds on `tables db g`. -/
theorem propagateBoundsWorklist_isSome_of_holds (budget : Nat) (g : Graph)
    (init : List (Nat × CardBound)) (db : DB)
    (hinit : ∀ p b, (p, b) ∈ init → b.holds (read (tables db g) p)) :
    ∃ bs, propagateBoundsWorklist budget g init = some bs ∧
      bs.length = g.length ∧ ∀ i, (read bs i).holds (read (tables db g) i) := by
  unfold propagateBoundsWorklist
  dsimp only
  rcases applyBoundUpdates_preserves (boundsValid_replicate_unknown db g) hinit with
    ⟨seeded, hseed, hvseed⟩
  rw [hseed]
  dsimp only
  rcases propagateBoundsWorklist_loop_preserves budget seeded hvseed with ⟨bs, hloop, hvbs⟩
  exact ⟨bs, hloop, hvbs.1, hvbs.2⟩

/-- Soundness of `propagateBoundsWorklist`: if all initial bounds hold on `db` and propagation
    succeeds with `some bs`, then `bs` has length `g.length` and every node bound holds on `db`. -/
theorem propagateBoundsWorklist_sound (budget : Nat) (g : Graph)
    (init : List (Nat × CardBound)) (db : DB)
    (hinit : ∀ p b, (p, b) ∈ init → b.holds (read (tables db g) p))
    {bs : List CardBound}
    (hres : propagateBoundsWorklist budget g init = some bs) :
    bs.length = g.length ∧ ∀ i, (read bs i).holds (read (tables db g) i) := by
  rcases propagateBoundsWorklist_isSome_of_holds budget g init db hinit with ⟨bs', hres', hlen, hholds⟩
  rw [hres] at hres'
  cases hres'
  exact ⟨hlen, hholds⟩

/-- Contradiction soundness: if `propagateBoundsWorklist` returns `none`, then no database `db`
    can simultaneously satisfy all bounds in `init`. -/
theorem not_init_holds_of_propagateBoundsWorklist_none (budget : Nat) (g : Graph)
    (init : List (Nat × CardBound))
    (hnone : propagateBoundsWorklist budget g init = none) (db : DB) :
    ¬ (∀ p b, (p, b) ∈ init → b.holds (read (tables db g) p)) := by
  intro hinit
  rcases propagateBoundsWorklist_isSome_of_holds budget g init db hinit with ⟨_, hsome, _, _⟩
  rw [hnone] at hsome
  cases hsome

end DAG
end SummonDB
