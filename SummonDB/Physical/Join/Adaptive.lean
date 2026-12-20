import SummonDB.Physical.Join.Kinds
import SummonDB.Semantics.Observation

namespace SummonDB.Physical
open DAG

structure Adaptive where
  buffer : Nat := 256
  parallelThreshold : Nat := 1024
  denseSlots : Nat := 256
  broadcastLimit : Nat := 64

namespace Adaptive

private theorem matchingKeys (w : Nat) (p : Pred) (a b : Row)
    (ha : a.length = w) (hit : test p (a ++ b)) :
    let s := extractEquiSpec w p
    ∃ k, extractKey? s.leftCols a = some k ∧ extractKey? s.rightCols b = some k := by
  rw [← extractEquiSpec_test w p, EquiJoinSpec.test_toPred] at hit
  have key := (Bool.and_eq_true_iff.mp hit).1
  unfold EquiJoinSpec.keysPred at key
  have hlw : (extractEquiSpec w p).leftWidth = w := by
    unfold extractEquiSpec; split; rfl
  rw [hlw] at key
  rw [test_keysPred_eq _ _ _ _ ha (extractEquiSpec_bounds w p)] at key
  split at key
  · contradiction
  · next k hk => exact ⟨k, hk, eq_of_beq key⟩

def marks (w : Nat) (p : Pred) (l r : Table) : Table :=
  let s := extractEquiSpec w p
  let outer := EquiIndex.build s.leftCols l.eraseDups
  (r.flatMap fun b =>
    match extractKey? s.rightCols b with
    | none => []
    | some k => (outer.lookup k).filter fun a => test p (a ++ b)).eraseDups

theorem marks_mem (w : Nat) (p : Pred) (l r : Table) (a : Row) (ha : a ∈ l)
    (hw : a.length = w) :
    a ∈ marks w p l r ↔ ∃ b ∈ r, test p (a ++ b) := by
  unfold marks
  rw [SetEq.mem_eraseDups, List.mem_flatMap]
  constructor
  · rintro ⟨b,hb,h⟩
    refine ⟨b,hb,?_⟩
    split at h
    · simp at h
    · exact (List.mem_filter.mp h).2
  · rintro ⟨b,hb,h⟩
    obtain ⟨k,hk,hb'⟩ := matchingKeys w p a b hw h
    refine ⟨b,hb,?_⟩
    rw [hb']
    apply List.mem_filter.mpr
    refine ⟨?_, h⟩
    change a ∈ (HashIndex.build (extractKey? (extractEquiSpec w p).leftCols) l.eraseDups).lookup k
    rw [HashIndex.build_matches _ _ k]
    exact List.mem_filter.mpr ⟨SetEq.mem_eraseDups.mpr ha, by simp [hk]⟩

def rightSemi (w : Nat) (p : Pred) (l r : Table) :=
  let hits := marks w p l r
  l.filter hits.contains

theorem rightSemi_eq (w : Nat) (p : Pred) (l r : Table) (hw : ∀ a ∈ l, a.length = w) :
    rightSemi w p l r = joinRows .semi p l r := by
  apply List.filter_congr
  intro a ha
  apply Bool.eq_iff_iff.mpr
  rw [List.contains_iff_mem, marks_mem w p l r a ha (hw a ha)]
  change _ ↔ (!(r.filter (fun b => test p (a ++ b))).isEmpty) = true
  induction r with
  | nil => simp
  | cons x xs ih =>
    cases hx : test p (a ++ x) <;> simp [List.filter_cons, hx, ← ih]

def splitProbe (cfg : Adaptive) (f : Row → Table) (left : Table) :=
  if left.length < cfg.parallelThreshold then left.flatMap f else
    let cut := max 1 (min cfg.buffer (left.length / 2))
    let job := Task.spawn fun _ => (left.take cut).flatMap f
    let tail := (left.drop cut).flatMap f
    job.get ++ tail

theorem splitProbe_eq (cfg : Adaptive) (f : Row → Table) (left : Table) :
    cfg.splitProbe f left = left.flatMap f := by
  unfold splitProbe
  split
  · rfl
  · simp [Task.spawn, ← List.flatMap_append]

def slot (n : Nat) (k : List Cell) := (hash k).toNat % (n+1)

structure Dense where
  entries : Array (Option (List Cell × Table))

def Dense.make (n : Nat) (idx : EquiIndex) (ks : List (List Cell)) : Dense :=
  ⟨ks.foldl (fun acc k => acc.setIfInBounds (slot n k) (some (k,idx.lookup k)))
    (Array.replicate (n+1) none)⟩

def Dense.valid (d : Dense) (n : Nat) (idx : EquiIndex) (keys : List (List Cell)) :=
  keys.all fun k => d.entries[slot n k]? == some (some (k,idx.lookup k))

def Dense.probe (d : Dense) (n : Nat) (k : List Cell) : Table :=
  match d.entries[slot n k]? with
  | some (some (key, rows)) => if key == k then rows else []
  | _ => []

theorem Dense.lookup (d : Dense) (n : Nat) (idx : EquiIndex) (keys : List (List Cell))
    (h : d.valid n idx keys) (k : List Cell) (hk : k ∈ keys) :
    d.probe n k = idx.lookup k := by
  have he := eq_of_beq (List.all_eq_true.mp h k hk)
  simp [probe, he]

def bufferJoin (cfg : Adaptive) (w : Nat) (p : Pred) (left right : Table)
    (hw : ∀ a ∈ left, a.length = w) : {out : Table // out = joinRows .inner p left right} :=
  let s := extractEquiSpec w p
  let idx := EquiIndex.build s.rightCols right
  let probe := idx.index.probeRow (extractKey? s.leftCols) s.residual
  let exactProbe := idx.probeInner_extract_eq_joinRows w p left right rfl
    (EquiIndex.build_matches _ _) hw
  if 0 < cfg.denseSlots ∧ idx.bucketCount ≤ cfg.denseSlots ∧ idx.bucketCount * 2 ≥ cfg.denseSlots then
    let ks := (left.filterMap (extractKey? s.leftCols)).eraseDups
    let d := Dense.make cfg.denseSlots idx ks
    if h : d.valid cfg.denseSlots idx ks then
      let f := fun a => match extractKey? s.leftCols a with
        | none => []
        | some k => HashIndex.probeBucket s.residual a (d.probe cfg.denseSlots k)
      ⟨cfg.splitProbe f left, by
        rw [splitProbe_eq, ← exactProbe]
        apply List.flatMap_congr
        intro a ha
        dsimp only [f, EquiIndex.probeInner, HashIndex.probeInner, HashIndex.probeRow]
        cases hk : extractKey? s.leftCols a with
        | none => rfl
        | some k =>
          exact congrArg (HashIndex.probeBucket s.residual a)
            (d.lookup _ _ _ h k (SetEq.mem_eraseDups.mpr (List.mem_filterMap.mpr ⟨a,ha,hk⟩)))⟩
    else ⟨cfg.splitProbe probe left, (splitProbe_eq ..).trans exactProbe⟩
  else ⟨cfg.splitProbe probe left, (splitProbe_eq ..).trans exactProbe⟩

def broadcast (cfg : Adaptive) (w : Nat) (p : Pred) (l r : Table)
    (hw : ∀ a ∈ l, a.length = w) : {out : Table // out = joinRows .inner p l r} :=
  let spec := extractEquiSpec w p
  let idx := EquiIndex.build spec.rightCols r
  let selected := idx.domainFilter spec.leftCols l
  let probe := idx.index.probeRow (extractKey? spec.leftCols) spec.residual
  ⟨cfg.splitProbe probe selected, by
    rw [splitProbe_eq]
    exact (idx.probeInner_extract_eq_joinRows w p selected r rfl (EquiIndex.build_matches _ _)
      (fun a ha => hw a (List.mem_filter.mp ha).1)).trans
      (idx.domainFilter_inner_eq w p l r rfl (EquiIndex.build_matches _ _) hw)⟩

def factor (p : Pred) (a : Row) (r : Table) : Row × Table :=
  (a, r.filter fun b => test p (a ++ b))

def expand (x : Row × Table) := x.2.map (x.1 ++ ·)

def applyRows (cfg : Adaptive) (p : Pred) (fetch : Nat) (l r : Table) :=
  cfg.splitProbe (fun a => expand (a, (factor p a r).2.take fetch)) l

theorem applyRows_eq (cfg : Adaptive) (p : Pred) (fetch : Nat) (l r : Table) :
    cfg.applyRows p fetch l r = joinRows .inner p l r (some fetch) := by
  rw [applyRows, splitProbe_eq]
  rfl

def offer (cfg : Adaptive) (db : DB) (get : Nat → Table) (n : Node) :
    Option {out : Table // out = n.exec db get} :=
  match n with
  | .join .inner p i j => do
    let l := get i
    let r := get j
    let a ← l.head?
    if hw : ∀ x ∈ l, x.length = a.length then
      if (extractEquiSpec a.length p).eligible && r.length > 1 then
        if r.length ≤ cfg.broadcastLimit && l.length > cfg.buffer then
          return cfg.broadcast a.length p l r hw
        return cfg.bufferJoin a.length p l r hw
      else
        return ⟨cfg.splitProbe (fun x => expand (factor p x r)) l,
          (splitProbe_eq ..).trans (nestedLoopInnerJoin_eq_joinRows ..)⟩
    else none
  | .join .semi p i j => do
    let l := get i
    let r := get j
    let a ← l.head?
    guard (extractEquiSpec a.length p).eligible
    if hw : ∀ x ∈ l, x.length = a.length then
      if l.length < r.length && l.length ≤ cfg.broadcastLimit then
        return ⟨rightSemi a.length p l r, rightSemi_eq _ _ _ _ hw⟩
      else
        return ⟨indexedEquiSemiJoin (extractEquiSpec a.length p) l r.eraseDups, by
          rw [indexedEquiSemiJoin_extract_eq_joinRows _ _ _ _ hw]
          apply List.filter_congr
          intro x _
          exact congrArg Bool.not ((SetEq.filter (fun b => test p (x ++ b))
            (SetEq.eraseDups_self r)).isEmpty_eq)⟩
    else none
  | .correlate .inner p (some k) i j =>
    some ⟨cfg.applyRows p k (get i) (get j), applyRows_eq ..⟩
  | _ => none

end Adaptive
end SummonDB.Physical
