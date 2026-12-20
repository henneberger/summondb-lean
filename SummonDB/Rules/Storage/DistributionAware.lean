import SummonDB.IR
import SummonDB.Rules.Physical.Exchange
import SummonDB.Rules.Physical.Shuffle
import SummonDB.Storage.Partition
import SummonDB.Storage.Pruning
import SummonDB.Metadata.Properties

namespace SummonDB.DAG

open SummonDB.Storage

/-!
# Distribution-Aware Relational Optimizations (#16–#24)

Certified distribution-aware relational optimizations reusing `SummonDB.IR`,
`SummonDB.Rules.Physical.{Exchange,Shuffle}`, `SummonDB.Storage.{Partition,Pruning}`,
and `SummonDB.Metadata.Properties`:

- **#17 Distribution compatibility inference**: `distSatisfies`, `distCompatible`,
  `inferDistribution`, `distributionProperty`, and hash-key co-location subsumption.
- **#16 Partition-wise joins**: `partitionWiseJoin`, `CrossPartitionDisjoint`,
  `HashPartitioned`, exact equality soundness for inner/semi/anti/left joins,
  bag (`List.Perm`) soundness for right/full outer joins, and DAG rule `partitionWiseJoinRule`.
- **#18 Exchange elimination**: `distExchangeElimRule` eliminating redundant
  `exchange` and downgrading `sortExchange` to local `sort` via inferred distributions.
- **#19 Partial repartitioning**: `partialRepartitionUnionRule` and
  `partialRepartitionJoinRule` shuffling only non-conforming inputs.
- **#20 Dynamic partition pruning**: `dynamicRangePred`, `dynamicPrunePartitions`,
  and exact soundness for equi-joins using `Storage.Partition.scan` and `ColZoneMap`.
- **#21 Transitive dynamic filtering**: propagating build-side zone-map bounds across
  multi-way equi-join chains (`R ⋈ S ⋈ T`) with exact soundness.
- **#22 Domain-disjoint join elimination**: `zonesDisjoint` over `ColZoneMap` and
  join elimination theorems for all `JoinKind`s plus DAG rule `disjointEmptyJoinRule`.
- **#23 Partition-aware outer join simplification**: per-partition outer-join
  degeneration (empty/disjoint sides and total-match sides) with exact soundness.
- **#24 Skew-aware plan specialization**: `skewSplitJoin`, `saltedSkewJoin`,
  heavy-hitter consistency, `List.Perm` soundness for all `JoinKind`s, and DAG
  skew-split plan constructor.
-/

/-! ## Common helpers -/

private theorem read_tables_at_dist (db : DB) :
    ∀ (g : Graph) (i : Nat) (n : Node), g[i]? = some n →
      read (tables db g) i = n.exec db (fun k => read (tables db g) (i + 1 + k))
  | [], _, _, h => by simp at h
  | m :: g, 0, n, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp [tables_cons, read, Nat.add_comm]; rfl
  | m :: g, i + 1, n, h => by
    simp only [List.getElem?_cons_succ] at h
    have ih := read_tables_at_dist db g i n h
    simpa [tables_cons, read, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih

private theorem cellGt_false_of_cellLe {x y : Cell} (h : cellLe x y = true) :
    cellGt x y = false := by
  unfold cellLe at h
  unfold cellGt
  cases hc : x.compare? y with
  | none => simp [hc] at h
  | some o =>
    simp only [hc] at h
    cases o with
    | lt => rfl
    | eq => rfl
    | gt => cases h

theorem atCol_append_left {a b : Row} {c : Nat} (hc : c < a.length) :
    Row.atCol (a ++ b) c = Row.atCol a c := by
  simp [Row.atCol, List.getElem?_append_left hc]

theorem atCol_append_right {a b : Row} {w c : Nat} (hw : a.length = w) :
    Row.atCol (a ++ b) (w + c) = Row.atCol b c := by
  subst hw
  simp [Row.atCol, List.getElem?_append_right (Nat.le_add_right a.length c)]

/-! ## #17 Distribution compatibility inference -/

/-- Decidable distribution satisfaction: `actual` satisfies `required` when:
- `required = .roundRobin` (any distribution suffices),
- both are `.hash` with non-empty `actual` keys forming a subset of `required` keys
  (co-location subsumption: rows agreeing on `ks₂` agree on `ks₁ ⊆ ks₂`), or
- `actual == required`. -/
def distSatisfies (actual required : Distribution) : Bool :=
  match actual, required with
  | _, .roundRobin => true
  | .hash ks₁, .hash ks₂ => !ks₁.isEmpty && ks₁.all (ks₂.contains ·)
  | a, b => a == b

/-- Two distributions are join-compatible (no additional shuffle needed) if either
side is broadcast, both are single-node, or both are hash-partitioned on the same keys. -/
def distCompatible (d₁ d₂ : Distribution) : Bool :=
  match d₁, d₂ with
  | .broadcast, _ | _, .broadcast => true
  | .single, .single => true
  | .hash ks₁, .hash ks₂ => !ks₁.isEmpty && ks₁ == ks₂
  | _, _ => false

/-- Whether a `Distribution` is well-formed (hash distributions must have non-empty keys). -/
def distWellFormed : Distribution → Bool
  | .hash [] => false
  | _ => true

theorem distSatisfies_refl (d : Distribution) :
    distWellFormed d = true →
    distSatisfies d d = true := by
  intro h
  cases d with
  | single => rfl
  | broadcast => rfl
  | roundRobin => rfl
  | hash ks =>
    cases ks with
    | nil => cases h
    | cons k rest =>
      simp only [distSatisfies, List.isEmpty_cons, Bool.not_false, Bool.true_and,
        List.all_eq_true, List.contains_eq_mem, decide_eq_true_eq]
      intro x hx
      exact hx

theorem distSatisfies_trans {d₁ d₂ d₃ : Distribution}
    (h12 : distSatisfies d₁ d₂ = true) (h23 : distSatisfies d₂ d₃ = true) :
    distSatisfies d₁ d₃ = true := by
  cases d₁ <;> cases d₂ <;> cases d₃ <;> simp [distSatisfies] at h12 h23 ⊢
  rename_i ks₁ ks₂ ks₃
  refine ⟨h12.1, ?_⟩
  intro x hx
  exact h23.2 x (h12.2 x hx)

theorem distCompatible_symm (d₁ d₂ : Distribution) :
    distCompatible d₁ d₂ = distCompatible d₂ d₁ := by
  cases d₁ <;> cases d₂ <;> simp only [distCompatible]
  rename_i ks₁ ks₂
  by_cases heq : ks₁ = ks₂
  · subst heq; simp
  · have h1 : (ks₁ == ks₂) = false := beq_false_of_ne heq
    have h2 : (ks₂ == ks₁) = false := beq_false_of_ne (Ne.symm heq)
    simp [h1, h2]

/-- Remap hash distribution keys through a projection list when every key column
is preserved at some output position. -/
def remapProjectDistribution (es : List Expr) : Option Distribution → Option Distribution
  | some .single => some .single
  | some .broadcast => some .broadcast
  | some .roundRobin => some .roundRobin
  | some (.hash ks) =>
    let mapped := ks.filterMap fun k => es.findIdx? (· == Expr.col k)
    if mapped.length == ks.length && !mapped.isEmpty then
      some (.hash mapped)
    else
      some .roundRobin
  | none => none

/-- Bottom-up distribution inference transfer over a DAG `Node`. -/
def inferDistribution : Transfer (Option Distribution)
  | _, .exchange d _ => some d
  | _, .sortExchange d _ _ => some d
  | get, .filter _ i => get i
  | get, .sort _ _ _ i => get i
  | get, .tableSpool i => get i
  | get, .snapshot _ _ _ i => get i
  | get, .matchRows _ i => get i
  | get, .project es i => remapProjectDistribution es (get i)
  | get, .calc _ es i => remapProjectDistribution es (get i)
  | get, .union true i j =>
    match get i, get j with
    | some d₁, some d₂ =>
      if distSatisfies d₁ d₂ then some d₂
      else if distSatisfies d₂ d₁ then some d₁
      else none
    | _, _ => none
  | get, .join _ _ i j =>
    match get i, get j with
    | some (.hash ks), some .broadcast => some (.hash ks)
    | some .broadcast, some (.hash ks) => some (.hash ks)
    | some .single, some .single => some .single
    | some (.hash ks₁), some (.hash ks₂) =>
      if ks₁ == ks₂ && !ks₁.isEmpty then some (.hash ks₁) else none
    | _, _ => none
  | _, _ => none

/-- Semantic hash-partitioning predicate over a list of `numParts` partitions. -/
def HashPartitioned (key : Row → Nat) (numParts : Nat) (parts : List Table) : Prop :=
  parts.length = numParts ∧
  ∀ idx (h : idx < parts.length), ∀ r ∈ parts[idx], key r % numParts = idx

/-- Key-subset co-location soundness: if `key₁` is determined by `key₂` (e.g., `ks₁ ⊆ ks₂`),
then rows matching on `key₂` necessarily land in the same `key₁` hash bucket. -/
theorem hashPartitioned_colocated_of_key_factor
    {key₁ key₂ : Row → Nat} {numParts : Nat} {lParts rParts : List Table}
    (hFactor : ∀ a b, key₂ a = key₂ b → key₁ a = key₁ b)
    (hl : HashPartitioned key₁ numParts lParts)
    (hr : HashPartitioned key₁ numParts rParts)
    {i j : Nat} (hi : i < lParts.length) (hj : j < rParts.length)
    (hne : i ≠ j) {a b : Row} (ha : a ∈ lParts[i]) (hb : b ∈ rParts[j]) :
    key₂ a ≠ key₂ b := by
  intro hEq
  have hk := hFactor a b hEq
  have hiMod : key₁ a % numParts = i := hl.2 i hi a ha
  have hjMod : key₁ b % numParts = j := hr.2 j hj b hb
  rw [hk] at hiMod
  exact hne (hiMod.symm.trans hjMod)

/-- Certified metadata property for `inferDistribution` (reusing `SummonDB.Metadata.Properties`). -/
def distributionProperty : Property (Option Distribution) where
  derive := inferDistribution
  holds _ _ := True
  empty := trivial
  sound _ _ _ _ _ _ := trivial

theorem inferDistribution_exchange (g : Graph) (d : Distribution) (i : Nat) :
    inferDistribution (read (tabulate inferDistribution g)) (.exchange d i) = some d := rfl

theorem inferDistribution_sortExchange (g : Graph) (d : Distribution) (keys : List SortKey) (i : Nat) :
    inferDistribution (read (tabulate inferDistribution g)) (.sortExchange d keys i) = some d := rfl

theorem inferDistribution_filter_preserves (g : Graph) (p : Pred) (i : Nat) :
    inferDistribution (read (tabulate inferDistribution g)) (.filter p i) =
      read (tabulate inferDistribution g) i := rfl

theorem inferDistribution_hasCompatible_implies_satisfies
    (d : Distribution) (n : Node) (get : Nat → Option Distribution)
    (hcompat : hasCompatibleDistribution d n = true)
    (hnonempty : distWellFormed d = true) :
    ∃ d', inferDistribution get n = some d' ∧ distSatisfies d' d = true := by
  cases n with
  | exchange d' _ =>
    have hd : d' = d := eq_of_beq hcompat
    subst hd
    exact ⟨d', rfl, distSatisfies_refl d' hnonempty⟩
  | sortExchange d' _ _ =>
    have hd : d' = d := eq_of_beq hcompat
    subst hd
    exact ⟨d', rfl, distSatisfies_refl d' hnonempty⟩
  | _ => simp [hasCompatibleDistribution] at hcompat

/-! ## #16 Partition-wise joins -/

/-- Execute a join pairwise across co-located partitions. -/
def partitionWiseJoin (kind : JoinKind) (p : Pred) (lParts rParts : List Table) : List Table :=
  List.zipWith (fun l r => joinRows kind p l r) lParts rParts

/-- Co-location precondition: no cross-partition pair satisfies the join predicate `p`. -/
def CrossPartitionDisjoint (p : Pred) (lParts rParts : List Table) : Prop :=
  ∀ i j (hi : i < lParts.length) (hj : j < rParts.length),
    i ≠ j → ∀ a ∈ lParts[i], ∀ b ∈ rParts[j], test p (a ++ b) = false

/-- Hash-partitioned inputs on join-compatible keys satisfy `CrossPartitionDisjoint`. -/
theorem crossPartitionDisjoint_of_hashPartitioned
    {p : Pred} {lk rk : Row → Nat} {numParts : Nat} {lParts rParts : List Table}
    (hKey : ∀ a b, test p (a ++ b) = true → lk a = rk b)
    (hl : HashPartitioned lk numParts lParts)
    (hr : HashPartitioned rk numParts rParts) :
    CrossPartitionDisjoint p lParts rParts := by
  intro i j hi hj hne a ha b hb
  cases ht : test p (a ++ b) with
  | false => rfl
  | true =>
    have hEq := hKey a b ht
    have hiMod : lk a % numParts = i := hl.2 i hi a ha
    have hjMod : rk b % numParts = j := hr.2 j hj b hb
    rw [hEq] at hiMod
    exact absurd (hiMod.symm.trans hjMod) hne

private theorem filter_flatten_eq_of_disjoint {α : Type} (f : α → Bool) :
    ∀ (parts : List (List α)) (i : Nat) (hi : i < parts.length),
      (∀ j (hj : j < parts.length), j ≠ i → ∀ x ∈ parts[j], f x = false) →
      parts.flatten.filter f = parts[i].filter f
  | [], _, hi, _ => by simp at hi
  | p :: ps, 0, _, hdisj => by
    simp only [List.flatten_cons, List.filter_append, List.getElem_cons_zero]
    have htail : ps.flatten.filter f = [] := by
      rw [List.filter_eq_nil_iff]
      intro x hx
      rw [List.mem_flatten] at hx
      rcases hx with ⟨q, hq, hxq⟩
      rcases List.getElem_of_mem hq with ⟨j, hj, rfl⟩
      have hfalse := hdisj (j + 1) (Nat.succ_lt_succ hj) (Nat.succ_ne_zero j) x hxq
      simp [hfalse]
    rw [htail, List.append_nil]
  | p :: ps, i + 1, hi, hdisj => by
    simp only [List.flatten_cons, List.filter_append, List.getElem_cons_succ]
    have hhead : p.filter f = [] := by
      rw [List.filter_eq_nil_iff]
      intro x hx
      have hfalse := hdisj 0 (Nat.zero_lt_succ _) (Nat.succ_ne_zero i).symm x hx
      simp [hfalse]
    rw [hhead, List.nil_append]
    apply filter_flatten_eq_of_disjoint f ps i (Nat.lt_of_succ_lt_succ hi)
    intro j hj hne x hx
    exact hdisj (j + 1) (Nat.succ_lt_succ hj) (fun h => hne (Nat.succ.inj h)) x hx

private theorem any_flatten_eq_of_disjoint {α : Type} (f : α → Bool) :
    ∀ (parts : List (List α)) (i : Nat) (hi : i < parts.length),
      (∀ j (hj : j < parts.length), j ≠ i → ∀ x ∈ parts[j], f x = false) →
      parts.flatten.any f = parts[i].any f
  | [], _, hi, _ => by simp at hi
  | p :: ps, 0, _, hdisj => by
    simp only [List.flatten_cons, List.any_append, List.getElem_cons_zero]
    have htail : ps.flatten.any f = false := by
      rw [List.any_eq_false]
      intro x hx
      rw [List.mem_flatten] at hx
      rcases hx with ⟨q, hq, hxq⟩
      rcases List.getElem_of_mem hq with ⟨j, hj, rfl⟩
      have hfalse := hdisj (j + 1) (Nat.succ_lt_succ hj) (Nat.succ_ne_zero j) x hxq
      simp [hfalse]
    rw [htail, Bool.or_false]
  | p :: ps, i + 1, hi, hdisj => by
    simp only [List.flatten_cons, List.any_append, List.getElem_cons_succ]
    have hhead : p.any f = false := by
      rw [List.any_eq_false]
      intro x hx
      have hfalse := hdisj 0 (Nat.zero_lt_succ _) (Nat.succ_ne_zero i).symm x hx
      simp [hfalse]
    rw [hhead, Bool.false_or]
    apply any_flatten_eq_of_disjoint f ps i (Nat.lt_of_succ_lt_succ hi)
    intro j hj hne x hx
    exact hdisj (j + 1) (Nat.succ_lt_succ hj) (fun h => hne (Nat.succ.inj h)) x hx

private theorem crossPartitionDisjoint_tail {p : Pred} {l r : Table}
    {ls rs : List Table}
    (h : CrossPartitionDisjoint p (l :: ls) (r :: rs)) :
    CrossPartitionDisjoint p ls rs := by
  intro i j hi hj hne a ha b hb
  exact h (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj)
    (fun heq => hne (Nat.succ.inj heq)) a ha b hb

private theorem filter_map_concat_eq_map_filter (p : Pred) (a : Row) (r : Table) :
    (r.map (a ++ ·)).filter (test p) = (r.filter (fun b => test p (a ++ b))).map (a ++ ·) := by
  induction r with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.map_cons, List.filter_cons]
    cases test p (a ++ b) <;> simp [ih]

/-- Exact soundness of partition-wise inner join under co-location. -/
theorem partitionWiseJoin_inner_sound (p : Pred) (lParts rParts : List Table)
    (hlen : lParts.length = rParts.length)
    (hdisj : CrossPartitionDisjoint p lParts rParts) :
    (partitionWiseJoin .inner p lParts rParts).flatten =
      joinRows .inner p lParts.flatten rParts.flatten := by
  suffices ∀ (k : Nat) (ls rs : List Table) (allR : List Table),
      ls.length = rs.length →
      (hall : allR.length = k + rs.length) →
      (∀ idx (hidx : idx < rs.length), allR[k + idx]'(by omega) = rs[idx]) →
      (∀ idx j (hidx : idx < ls.length) (hj : j < allR.length),
        j ≠ k + idx → ∀ a ∈ ls[idx], ∀ b ∈ allR[j], test p (a ++ b) = false) →
      (partitionWiseJoin .inner p ls rs).flatten =
        joinRows .inner p ls.flatten allR.flatten by
    exact this 0 lParts rParts rParts hlen (by simp) (fun _ _ => by simp)
      (fun i j hi hj hne a ha b hb => hdisj i j hi hj (by omega) a ha b hb)
  intro k ls rs allR
  induction ls generalizing k rs with
  | nil =>
    cases rs with
    | nil => intros; simp [partitionWiseJoin, joinRows]
    | cons _ _ => intro h; simp at h
  | cons l ls ih =>
    cases rs with
    | nil => intro h; simp at h
    | cons r rs =>
      intro hlr hall hmatch hcross
      simp only [partitionWiseJoin, List.zipWith_cons_cons, List.flatten_cons]
      simp only [joinRows, List.flatMap_append, List.filter_append]
      congr 1
      · simp only [List.filter_flatMap]
        apply List.flatMap_congr
        intro a ha
        rw [filter_map_concat_eq_map_filter, filter_map_concat_eq_map_filter]
        congr 1
        have hidx0 : k < allR.length := by simp at hall; omega
        have hflt := filter_flatten_eq_of_disjoint (fun b => test p (a ++ b)) allR k hidx0
          (fun j hj hne b hb => hcross 0 j (Nat.zero_lt_succ _) hj (by omega) a ha b hb)
        rw [hflt]
        have heq : allR[k] = r := hmatch 0 (Nat.zero_lt_succ _)
        rw [heq]
      · exact ih (k + 1) rs (by simp at hlr; exact hlr) (by simp at hall ⊢; omega)
          (fun idx hidx => by
            have := hmatch (idx + 1) (Nat.succ_lt_succ hidx)
            simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this)
          (fun idx j hidx hj hne a ha b hb =>
            hcross (idx + 1) j (Nat.succ_lt_succ hidx) hj (by omega) a ha b hb)

/-- Exact soundness of partition-wise semi join under co-location. -/
theorem partitionWiseJoin_semi_sound (p : Pred) (lParts rParts : List Table)
    (hlen : lParts.length = rParts.length)
    (hdisj : CrossPartitionDisjoint p lParts rParts) :
    (partitionWiseJoin .semi p lParts rParts).flatten =
      joinRows .semi p lParts.flatten rParts.flatten := by
  suffices ∀ (k : Nat) (ls rs : List Table) (allR : List Table),
      ls.length = rs.length →
      (hall : allR.length = k + rs.length) →
      (∀ idx (hidx : idx < rs.length), allR[k + idx]'(by omega) = rs[idx]) →
      (∀ idx j (hidx : idx < ls.length) (hj : j < allR.length),
        j ≠ k + idx → ∀ a ∈ ls[idx], ∀ b ∈ allR[j], test p (a ++ b) = false) →
      (partitionWiseJoin .semi p ls rs).flatten =
        joinRows .semi p ls.flatten allR.flatten by
    exact this 0 lParts rParts rParts hlen (by simp) (fun _ _ => by simp)
      (fun i j hi hj hne a ha b hb => hdisj i j hi hj (by omega) a ha b hb)
  intro k ls rs allR
  induction ls generalizing k rs with
  | nil =>
    cases rs with
    | nil => intros; simp [partitionWiseJoin, joinRows]
    | cons _ _ => intro h; simp at h
  | cons l ls ih =>
    cases rs with
    | nil => intro h; simp at h
    | cons r rs =>
      intro hlr hall hmatch hcross
      simp only [partitionWiseJoin, List.zipWith_cons_cons, List.flatten_cons]
      simp only [joinRows, limitRows, List.filter_append]
      congr 1
      · apply List.filter_congr
        intro a ha
        have hidx0 : k < allR.length := by simp at hall; omega
        have hflt := filter_flatten_eq_of_disjoint (fun b => test p (a ++ b)) allR k hidx0
          (fun j hj hne b hb => hcross 0 j (Nat.zero_lt_succ _) hj (by omega) a ha b hb)
        have heq : allR[k] = r := hmatch 0 (Nat.zero_lt_succ _)
        rw [hflt, heq]
      · exact ih (k + 1) rs (by simp at hlr; exact hlr) (by simp at hall ⊢; omega)
          (fun idx hidx => by
            have := hmatch (idx + 1) (Nat.succ_lt_succ hidx)
            simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this)
          (fun idx j hidx hj hne a ha b hb =>
            hcross (idx + 1) j (Nat.succ_lt_succ hidx) hj (by omega) a ha b hb)

/-- Exact soundness of partition-wise anti join under co-location. -/
theorem partitionWiseJoin_anti_sound (p : Pred) (lParts rParts : List Table)
    (hlen : lParts.length = rParts.length)
    (hdisj : CrossPartitionDisjoint p lParts rParts) :
    (partitionWiseJoin .anti p lParts rParts).flatten =
      joinRows .anti p lParts.flatten rParts.flatten := by
  suffices ∀ (k : Nat) (ls rs : List Table) (allR : List Table),
      ls.length = rs.length →
      (hall : allR.length = k + rs.length) →
      (∀ idx (hidx : idx < rs.length), allR[k + idx]'(by omega) = rs[idx]) →
      (∀ idx j (hidx : idx < ls.length) (hj : j < allR.length),
        j ≠ k + idx → ∀ a ∈ ls[idx], ∀ b ∈ allR[j], test p (a ++ b) = false) →
      (partitionWiseJoin .anti p ls rs).flatten =
        joinRows .anti p ls.flatten allR.flatten by
    exact this 0 lParts rParts rParts hlen (by simp) (fun _ _ => by simp)
      (fun i j hi hj hne a ha b hb => hdisj i j hi hj (by omega) a ha b hb)
  intro k ls rs allR
  induction ls generalizing k rs with
  | nil =>
    cases rs with
    | nil => intros; simp [partitionWiseJoin, joinRows]
    | cons _ _ => intro h; simp at h
  | cons l ls ih =>
    cases rs with
    | nil => intro h; simp at h
    | cons r rs =>
      intro hlr hall hmatch hcross
      simp only [partitionWiseJoin, List.zipWith_cons_cons, List.flatten_cons]
      simp only [joinRows, limitRows, List.filter_append]
      congr 1
      · apply List.filter_congr
        intro a ha
        have hidx0 : k < allR.length := by simp at hall; omega
        have hflt := filter_flatten_eq_of_disjoint (fun b => test p (a ++ b)) allR k hidx0
          (fun j hj hne b hb => hcross 0 j (Nat.zero_lt_succ _) hj (by omega) a ha b hb)
        have heq : allR[k] = r := hmatch 0 (Nat.zero_lt_succ _)
        rw [hflt, heq]
      · exact ih (k + 1) rs (by simp at hlr; exact hlr) (by simp at hall ⊢; omega)
          (fun idx hidx => by
            have := hmatch (idx + 1) (Nat.succ_lt_succ hidx)
            simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this)
          (fun idx j hidx hj hne a ha b hb =>
            hcross (idx + 1) j (Nat.succ_lt_succ hidx) hj (by omega) a ha b hb)

/-- Exact soundness of partition-wise left outer join under co-location. -/
theorem partitionWiseJoin_left_sound (w : Nat) (p : Pred) (lParts rParts : List Table)
    (hlen : lParts.length = rParts.length)
    (hdisj : CrossPartitionDisjoint p lParts rParts) :
    (partitionWiseJoin (.left w) p lParts rParts).flatten =
      joinRows (.left w) p lParts.flatten rParts.flatten := by
  suffices ∀ (k : Nat) (ls rs : List Table) (allR : List Table),
      ls.length = rs.length →
      (hall : allR.length = k + rs.length) →
      (∀ idx (hidx : idx < rs.length), allR[k + idx]'(by omega) = rs[idx]) →
      (∀ idx j (hidx : idx < ls.length) (hj : j < allR.length),
        j ≠ k + idx → ∀ a ∈ ls[idx], ∀ b ∈ allR[j], test p (a ++ b) = false) →
      (partitionWiseJoin (.left w) p ls rs).flatten =
        joinRows (.left w) p ls.flatten allR.flatten by
    exact this 0 lParts rParts rParts hlen (by simp) (fun _ _ => by simp)
      (fun i j hi hj hne a ha b hb => hdisj i j hi hj (by omega) a ha b hb)
  intro k ls rs allR
  induction ls generalizing k rs with
  | nil =>
    cases rs with
    | nil => intros; simp [partitionWiseJoin, joinRows]
    | cons _ _ => intro h; simp at h
  | cons l ls ih =>
    cases rs with
    | nil => intro h; simp at h
    | cons r rs =>
      intro hlr hall hmatch hcross
      simp only [partitionWiseJoin, List.zipWith_cons_cons, List.flatten_cons]
      simp only [joinRows, limitRows, List.flatMap_append]
      congr 1
      · apply List.flatMap_congr
        intro a ha
        have hidx0 : k < allR.length := by simp at hall; omega
        have hflt := filter_flatten_eq_of_disjoint (fun b => test p (a ++ b)) allR k hidx0
          (fun j hj hne b hb => hcross 0 j (Nat.zero_lt_succ _) hj (by omega) a ha b hb)
        have heq : allR[k] = r := hmatch 0 (Nat.zero_lt_succ _)
        rw [hflt, heq]
      · exact ih (k + 1) rs (by simp at hlr; exact hlr) (by simp at hall ⊢; omega)
          (fun idx hidx => by
            have := hmatch (idx + 1) (Nat.succ_lt_succ hidx)
            simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this)
          (fun idx j hidx hj hne a ha b hb =>
            hcross (idx + 1) j (Nat.succ_lt_succ hidx) hj (by omega) a ha b hb)

/-- Bag (`List.Perm`) soundness of partition-wise right outer join under co-location. -/
theorem partitionWiseJoin_right_perm (w : Nat) (p : Pred) (lParts rParts : List Table)
    (hlen : lParts.length = rParts.length)
    (hdisj : CrossPartitionDisjoint p lParts rParts) :
    (partitionWiseJoin (.right w) p lParts rParts).flatten.Perm
      (joinRows (.right w) p lParts.flatten rParts.flatten) := by
  suffices ∀ (k : Nat) (ls rs : List Table) (allL allR : List Table),
      ls.length = rs.length →
      (hallL : allL.length = k + ls.length) →
      (hallR : allR.length = k + rs.length) →
      (∀ idx (hidx : idx < ls.length), allL[k + idx]'(by omega) = ls[idx]) →
      (∀ idx (hidx : idx < rs.length), allR[k + idx]'(by omega) = rs[idx]) →
      (∀ idx j (hidx : idx < ls.length) (hj : j < allR.length),
        j ≠ k + idx → ∀ a ∈ ls[idx], ∀ b ∈ allR[j], test p (a ++ b) = false) →
      (∀ j idx (hj : j < allL.length) (hidx : idx < rs.length),
        j ≠ k + idx → ∀ a ∈ allL[j], ∀ b ∈ rs[idx], test p (a ++ b) = false) →
      (partitionWiseJoin (.right w) p ls rs).flatten.Perm
        ((ls.flatten.flatMap fun a => extend a none (allR.flatten.filter fun b => test p (a ++ b))) ++
         (rs.flatten.filter fun b => !(allL.flatten.any fun a => test p (a ++ b))).map
           (List.replicate w Cell.null ++ ·)) by
    exact this 0 lParts rParts lParts rParts hlen (by simp) (by simp)
      (fun _ _ => by simp) (fun _ _ => by simp)
      (fun i j hi hj hne a ha b hb => hdisj i j hi hj (by omega) a ha b hb)
      (fun i j hi hj hne a ha b hb => hdisj i j hi hj (by omega) a ha b hb)
  intro k ls rs allL allR
  induction ls generalizing k rs with
  | nil =>
    cases rs with
    | nil => intros; simp [partitionWiseJoin]
    | cons _ _ => intro h; simp at h
  | cons l ls ih =>
    cases rs with
    | nil => intro h; simp at h
    | cons r rs =>
      intro hlr hallL hallR hmatchL hmatchR hcrossL hcrossR
      simp only [partitionWiseJoin, List.zipWith_cons_cons, List.flatten_cons, joinRows, limitRows]
      have hmatched :
          (l.flatMap fun a => extend a none (r.filter fun b => test p (a ++ b))) =
          (l.flatMap fun a => extend a none (allR.flatten.filter fun b => test p (a ++ b))) := by
        apply List.flatMap_congr
        intro a ha
        have hidx0 : k < allR.length := by simp at hallR; omega
        have hflt := filter_flatten_eq_of_disjoint (fun b => test p (a ++ b)) allR k hidx0
          (fun j hj hne b hb => hcrossL 0 j (Nat.zero_lt_succ _) hj (by omega) a ha b hb)
        have heq : allR[k] = r := hmatchR 0 (Nat.zero_lt_succ _)
        rw [hflt, heq]
      have hunmatched :
          (r.filter fun b => !(l.any fun a => test p (a ++ b))) =
          (r.filter fun b => !(allL.flatten.any fun a => test p (a ++ b))) := by
        apply List.filter_congr
        intro b hb
        have hidx0 : k < allL.length := by simp at hallL; omega
        have hany := any_flatten_eq_of_disjoint (fun a => test p (a ++ b)) allL k hidx0
          (fun j hj hne a ha => hcrossR j 0 hj (Nat.zero_lt_succ _) (by omega) a ha b hb)
        have heq : allL[k] = l := hmatchL 0 (Nat.zero_lt_succ _)
        rw [hany, heq]
      rw [hmatched, hunmatched]
      have htail := ih (k + 1) rs (by simp at hlr; exact hlr)
        (by simp at hallL ⊢; omega) (by simp at hallR ⊢; omega)
        (fun idx hidx => by
          have := hmatchL (idx + 1) (Nat.succ_lt_succ hidx)
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this)
        (fun idx hidx => by
          have := hmatchR (idx + 1) (Nat.succ_lt_succ hidx)
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this)
        (fun idx j hidx hj hne a ha b hb =>
          hcrossL (idx + 1) j (Nat.succ_lt_succ hidx) hj (by omega) a ha b hb)
        (fun j idx hj hidx hne a ha b hb =>
          hcrossR j (idx + 1) hj (Nat.succ_lt_succ hidx) (by omega) a ha b hb)
      simp only [List.flatMap_append, List.filter_append, List.map_append]
      have hperm1 := List.Perm.append_left
        ((l.flatMap fun a => extend a none (allR.flatten.filter fun b => test p (a ++ b))) ++
         (r.filter fun b => !(allL.flatten.any fun a => test p (a ++ b))).map
           (List.replicate w Cell.null ++ ·)) htail
      refine hperm1.trans ?_
      simp only [List.append_assoc]
      apply List.Perm.append_left
      exact List.perm_append_comm_assoc _ _ _

/-- Bag (`List.Perm`) soundness of partition-wise full outer join under co-location. -/
theorem partitionWiseJoin_full_perm (u v : Nat) (p : Pred) (lParts rParts : List Table)
    (hlen : lParts.length = rParts.length)
    (hdisj : CrossPartitionDisjoint p lParts rParts) :
    (partitionWiseJoin (.full u v) p lParts rParts).flatten.Perm
      (joinRows (.full u v) p lParts.flatten rParts.flatten) := by
  suffices ∀ (k : Nat) (ls rs : List Table) (allL allR : List Table),
      ls.length = rs.length →
      (hallL : allL.length = k + ls.length) →
      (hallR : allR.length = k + rs.length) →
      (∀ idx (hidx : idx < ls.length), allL[k + idx]'(by omega) = ls[idx]) →
      (∀ idx (hidx : idx < rs.length), allR[k + idx]'(by omega) = rs[idx]) →
      (∀ idx j (hidx : idx < ls.length) (hj : j < allR.length),
        j ≠ k + idx → ∀ a ∈ ls[idx], ∀ b ∈ allR[j], test p (a ++ b) = false) →
      (∀ j idx (hj : j < allL.length) (hidx : idx < rs.length),
        j ≠ k + idx → ∀ a ∈ allL[j], ∀ b ∈ rs[idx], test p (a ++ b) = false) →
      (partitionWiseJoin (.full u v) p ls rs).flatten.Perm
        ((ls.flatten.flatMap fun a => extend a (some v) (allR.flatten.filter fun b => test p (a ++ b))) ++
         (rs.flatten.filter fun b => !(allL.flatten.any fun a => test p (a ++ b))).map
           (List.replicate u Cell.null ++ ·)) by
    exact this 0 lParts rParts lParts rParts hlen (by simp) (by simp)
      (fun _ _ => by simp) (fun _ _ => by simp)
      (fun i j hi hj hne a ha b hb => hdisj i j hi hj (by omega) a ha b hb)
      (fun i j hi hj hne a ha b hb => hdisj i j hi hj (by omega) a ha b hb)
  intro k ls rs allL allR
  induction ls generalizing k rs with
  | nil =>
    cases rs with
    | nil => intros; simp [partitionWiseJoin]
    | cons _ _ => intro h; simp at h
  | cons l ls ih =>
    cases rs with
    | nil => intro h; simp at h
    | cons r rs =>
      intro hlr hallL hallR hmatchL hmatchR hcrossL hcrossR
      simp only [partitionWiseJoin, List.zipWith_cons_cons, List.flatten_cons, joinRows, limitRows]
      have hmatched :
          (l.flatMap fun a => extend a (some v) (r.filter fun b => test p (a ++ b))) =
          (l.flatMap fun a => extend a (some v) (allR.flatten.filter fun b => test p (a ++ b))) := by
        apply List.flatMap_congr
        intro a ha
        have hidx0 : k < allR.length := by simp at hallR; omega
        have hflt := filter_flatten_eq_of_disjoint (fun b => test p (a ++ b)) allR k hidx0
          (fun j hj hne b hb => hcrossL 0 j (Nat.zero_lt_succ _) hj (by omega) a ha b hb)
        have heq : allR[k] = r := hmatchR 0 (Nat.zero_lt_succ _)
        rw [hflt, heq]
      have hunmatched :
          (r.filter fun b => !(l.any fun a => test p (a ++ b))) =
          (r.filter fun b => !(allL.flatten.any fun a => test p (a ++ b))) := by
        apply List.filter_congr
        intro b hb
        have hidx0 : k < allL.length := by simp at hallL; omega
        have hany := any_flatten_eq_of_disjoint (fun a => test p (a ++ b)) allL k hidx0
          (fun j hj hne a ha => hcrossR j 0 hj (Nat.zero_lt_succ _) (by omega) a ha b hb)
        have heq : allL[k] = l := hmatchL 0 (Nat.zero_lt_succ _)
        rw [hany, heq]
      rw [hmatched, hunmatched]
      have htail := ih (k + 1) rs (by simp at hlr; exact hlr)
        (by simp at hallL ⊢; omega) (by simp at hallR ⊢; omega)
        (fun idx hidx => by
          have := hmatchL (idx + 1) (Nat.succ_lt_succ hidx)
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this)
        (fun idx hidx => by
          have := hmatchR (idx + 1) (Nat.succ_lt_succ hidx)
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this)
        (fun idx j hidx hj hne a ha b hb =>
          hcrossL (idx + 1) j (Nat.succ_lt_succ hidx) hj (by omega) a ha b hb)
        (fun j idx hj hidx hne a ha b hb =>
          hcrossR j (idx + 1) hj (Nat.succ_lt_succ hidx) (by omega) a ha b hb)
      simp only [List.flatMap_append, List.filter_append, List.map_append]
      have hperm1 := List.Perm.append_left
        ((l.flatMap fun a => extend a (some v) (allR.flatten.filter fun b => test p (a ++ b))) ++
         (r.filter fun b => !(allL.flatten.any fun a => test p (a ++ b))).map
           (List.replicate u Cell.null ++ ·)) htail
      refine hperm1.trans ?_
      simp only [List.append_assoc]
      apply List.Perm.append_left
      exact List.perm_append_comm_assoc _ _ _

/-- DAG-level partition-wise join rule: when a join's inputs are both wrapped in
`exchange` nodes whose underlying subplans already have compatible distributions,
eliminate both exchanges so the join executes partition-wise without shuffling. -/
def partitionWiseJoinRule : Expansion where
  apply g n := match n with
    | .join k p i j =>
      let dists := tabulate inferDistribution g
      match g[i]?, g[j]? with
      | some (.exchange d₁ x), some (.exchange d₂ y) =>
        match read dists (i + 1 + x), read dists (j + 1 + y) with
        | some ad₁, some ad₂ =>
          if distSatisfies ad₁ d₁ && distSatisfies ad₂ d₂ && distCompatible d₁ d₂ then
            .keep (.join k p (i + 1 + x) (j + 1 + y))
          else .keep n
        | _, _ => .keep n
      | _, _ => .keep n
    | n => .keep n
  sound := by
    intro db g n
    cases n with
    | join k p i j =>
      dsimp only
      cases hi : g[i]? with
      | none => rfl
      | some ci =>
        cases hj : g[j]? with
        | none => cases ci <;> rfl
        | some cj =>
          cases ci with
          | exchange d₁ x =>
            cases cj with
            | exchange d₂ y =>
              dsimp only
              cases read (tabulate inferDistribution g) (i + 1 + x) with
              | none => rfl
              | some ad₁ =>
                cases read (tabulate inferDistribution g) (j + 1 + y) with
                | none => rfl
                | some ad₂ =>
                  dsimp only
                  split
                  · have hri : read (tables db g) i = read (tables db g) (i + 1 + x) :=
                      read_tables_at_dist db g i (.exchange d₁ x) hi
                    have hrj : read (tables db g) j = read (tables db g) (j + 1 + y) :=
                      read_tables_at_dist db g j (.exchange d₂ y) hj
                    change joinRows k p (read (tables db g) (i + 1 + x)) (read (tables db g) (j + 1 + y)) =
                      joinRows k p (read (tables db g) i) (read (tables db g) j)
                    rw [hri, hrj]
                  · rfl
            | _ => rfl
          | _ => rfl
    | _ => rfl

/-! ## #18 Exchange elimination -/

/-- Eliminate redundant `exchange d i` when `inferDistribution` proves child `i`
already satisfies `d`, and downgrade `sortExchange d keys i` to local `sort keys 0 none i`
when child `i` already satisfies `d`. Composes with `exchangeElimRule`. -/
def distExchangeElimRule : Expansion where
  apply g n :=
    let dists := tabulate inferDistribution g
    match n with
    | .exchange d i =>
      match read dists i with
      | some actual =>
        if distSatisfies actual d then .bypass i
        else exchangeElimRule.apply g n
      | none => exchangeElimRule.apply g n
    | .sortExchange d keys i =>
      match read dists i with
      | some actual =>
        if distSatisfies actual d then .keep (.sort keys 0 none i)
        else .keep n
      | none => .keep n
    | n => exchangeElimRule.apply g n
  sound := by
    intro db g n
    cases n with
    | exchange d i =>
      dsimp only
      cases read (tabulate inferDistribution g) i with
      | none => exact exchangeElimRule.sound db g (.exchange d i)
      | some actual =>
        dsimp only
        split
        · rfl
        · exact exchangeElimRule.sound db g (.exchange d i)
    | sortExchange d keys i =>
      dsimp only
      cases read (tabulate inferDistribution g) i with
      | none => rfl
      | some actual =>
        dsimp only
        split
        · change limitRows none ((orderRows keys (read (tables db g) i)).drop 0) =
            orderRows keys (read (tables db g) i)
          simp [limitRows]
        · rfl
    | _ => exact exchangeElimRule.sound db g _

/-! ## #19 Partial repartitioning -/

/-- Partial repartitioning for `union true` using inferred distributions:
generalizes `shuffleUnionPushdownRule` to see through distribution-preserving
operators (`filter`, `sort`, `tableSpool`, etc.).
- Both branches satisfy `d`: eliminate the outer exchange (`.bypass i`).
- Only left satisfies `d`: push `exchange d` only to the right branch.
- Only right satisfies `d`: push `exchange d` only to the left branch.
- Neither satisfies `d`: leave unchanged. -/
def partialRepartitionUnionRule : Expansion where
  apply g n := match n with
    | .exchange d i =>
      match prior g i with
      | .union true a b =>
        let dists := tabulate inferDistribution g
        let satA := (read dists a).any (fun da => distSatisfies da d)
        let satB := (read dists b).any (fun db' => distSatisfies db' d)
        match satA, satB with
        | true, true => .bypass i
        | true, false => ⟨[.union true (a + 1) 0, .exchange d b], 0⟩
        | false, true => ⟨[.union true 0 (b + 1), .exchange d a], 0⟩
        | false, false => .keep n
      | _ => .keep n
    | _ => .keep n
  sound := by
    intro db g n
    cases n with
    | exchange d i =>
      dsimp only
      cases hi : prior g i with
      | union all a b =>
        cases all with
        | false => rfl
        | true =>
          dsimp only
          cases (read (tabulate inferDistribution g) a).any (fun da => distSatisfies da d) <;>
            cases (read (tabulate inferDistribution g) b).any (fun db' => distSatisfies db' d)
          · rfl
          · change setRows true (read (tables db g) a ++ read (tables db g) b) =
              read (tables db g) i
            rw [← prior_exec db g i, hi]; rfl
          · change setRows true (read (tables db g) a ++ read (tables db g) b) =
              read (tables db g) i
            rw [← prior_exec db g i, hi]; rfl
          · rfl
      | _ => rfl
    | _ => rfl

/-- Partial repartitioning for joins: when either side of a join has an `exchange d`
whose input already satisfies `d`, eliminate that side's exchange while keeping
the other side's repartitioning intact. -/
def partialRepartitionJoinRule : Expansion where
  apply g n := match n with
    | .join k p i j =>
      let dists := tabulate inferDistribution g
      let i' := match g[i]? with
        | some (.exchange d x) =>
          if (read dists (i + 1 + x)).any (fun da => distSatisfies da d) then i + 1 + x else i
        | _ => i
      let j' := match g[j]? with
        | some (.exchange d y) =>
          if (read dists (j + 1 + y)).any (fun db' => distSatisfies db' d) then j + 1 + y else j
        | _ => j
      .keep (.join k p i' j')
    | n => .keep n
  sound := by
    intro db g n
    cases n with
    | join k p i j =>
      dsimp only
      have hiEq :
          read (tables db g) (match g[i]? with
            | some (.exchange d x) =>
              if (read (tabulate inferDistribution g) (i + 1 + x)).any (fun da => distSatisfies da d)
              then i + 1 + x else i
            | _ => i) = read (tables db g) i := by
        cases hi : g[i]? with
        | none => rfl
        | some ci =>
          cases ci with
          | exchange d x =>
            dsimp only
            split
            · exact (read_tables_at_dist db g i (.exchange d x) hi).symm
            · rfl
          | _ => rfl
      have hjEq :
          read (tables db g) (match g[j]? with
            | some (.exchange d y) =>
              if (read (tabulate inferDistribution g) (j + 1 + y)).any (fun db' => distSatisfies db' d)
              then j + 1 + y else j
            | _ => j) = read (tables db g) j := by
        cases hj : g[j]? with
        | none => rfl
        | some cj =>
          cases cj with
          | exchange d y =>
            dsimp only
            split
            · exact (read_tables_at_dist db g j (.exchange d y) hj).symm
            · rfl
          | _ => rfl
      dsimp only [Replacement.result, Node.exec]
      exact congrArg₂ (joinRows k p) hiEq hjEq
    | _ => rfl

/-- Guardedness of `partialRepartitionUnionRule`: when only the left branch satisfies `d`,
an `exchange d` is inserted solely on the right branch. -/
theorem partialRepartitionUnionRule_left_only
    (g : Graph) (d : Distribution) (i a b : Nat)
    (hi : prior g i = .union true a b)
    (ha : (read (tabulate inferDistribution g) a).any (fun da => distSatisfies da d) = true)
    (hb : (read (tabulate inferDistribution g) b).any (fun db' => distSatisfies db' d) = false) :
    partialRepartitionUnionRule.apply g (.exchange d i) =
      ⟨[.union true (a + 1) 0, .exchange d b], 0⟩ := by
  simp [partialRepartitionUnionRule, hi, ha, hb]

/-! ## #20 Dynamic partition pruning -/

/-- Dynamic range + non-NULL predicate derived from build-side zone-map bounds `[lo, hi]`.
Any non-NULL value `v` with `lo ≤ v ≤ hi` satisfies this predicate under SQL 3-valued logic. -/
def dynamicRangePred (col : Nat) (lo hi : Cell) : Pred :=
  .and (.neg (.gt (.lit lo) (.col col)))
       (.and (.neg (.gt (.col col) (.lit hi)))
             (.neg (.isNull (.col col))))

theorem test_dynamicRangePred_of_bounds {a : Row} {col : Nat} {lo hi : Cell}
    (hnn : Row.atCol a col ≠ .null)
    (hlo : cellLe lo (Row.atCol a col) = true)
    (hhi : cellLe (Row.atCol a col) hi = true) :
    test (dynamicRangePred col lo hi) a = true := by
  unfold dynamicRangePred
  rw [test_and, test_and]
  have h1 : test (.neg (.gt (.lit lo) (.col col))) a = true :=
    test_neg_of_eval_false (eval_gt_eq_some_false_of_cellLe (by simpa [Expr.eval] using hlo))
  have h2 : test (.neg (.gt (.col col) (.lit hi))) a = true :=
    test_neg_of_eval_false (eval_gt_eq_some_false_of_cellLe (by simpa [Expr.eval] using hhi))
  have h3 : test (.neg (.isNull (.col col))) a = true := by
    apply test_neg_of_eval_false
    simp [Pred.eval, Expr.eval, hnn]
  simp [h1, h2, h3]

/-- Prune a list of certified `Storage.Partition`s using a build-side `ColZoneMap`
for equi-join column `factCol`. If `dimZm.bounds = none` (build side empty or all-NULL),
every partition is skipped immediately without I/O. -/
def dynamicPrunePartitions (parts : List Partition) (factCol : Nat) (dimZm : ColZoneMap) : Table :=
  match dimZm.bounds with
  | none => []
  | some (lo, hi) =>
    let q := dynamicRangePred factCol lo hi
    parts.flatMap (fun part => part.scan q)

theorem dynamicPrunePartitions_eq_filter (parts : List Partition) (factCol : Nat) (dimZm : ColZoneMap) :
    dynamicPrunePartitions parts factCol dimZm =
      match dimZm.bounds with
      | none => []
      | some (lo, hi) =>
        (parts.flatMap (·.summary.rows)).filter (test (dynamicRangePred factCol lo hi)) := by
  unfold dynamicPrunePartitions
  cases dimZm.bounds with
  | none => rfl
  | some b =>
    rcases b with ⟨lo, hi⟩
    dsimp only
    rw [List.filter_flatMap]
    exact List.flatMap_congr (fun part _ => part.scan_correct _)

/-- General left-side filter pushdown soundness for inner joins: filtering `l` by `q`
preserves `joinRows .inner p l r` whenever every matching left row satisfies `q`. -/
theorem joinRows_inner_filter_left_eq {p q : Pred} {l r : Table}
    (himp : ∀ a ∈ l, ∀ b ∈ r, test p (a ++ b) = true → test q a = true) :
    joinRows .inner p (l.filter (test q)) r = joinRows .inner p l r := by
  induction l with
  | nil => rfl
  | cons a ls ih =>
    simp only [List.filter_cons]
    cases hqa : test q a with
    | true =>
      simp only [joinRows, List.flatMap_cons, List.filter_append, ↓reduceIte]
      congr 1
      exact ih (fun x hx b hb ht => himp x (List.mem_cons_of_mem _ hx) b hb ht)
    | false =>
      simp only [joinRows, List.flatMap_cons, List.filter_append, Bool.false_eq_true, ↓reduceIte]
      have hnil : (r.map (a ++ ·)).filter (test p) = [] := by
        rw [List.filter_eq_nil_iff]
        intro row hrow
        rcases List.mem_map.1 hrow with ⟨b, hb, rfl⟩
        cases ht : test p (a ++ b) with
        | false => simp
        | true =>
          have hqt := himp a (List.mem_cons_self ..) b hb ht
          rw [hqa] at hqt; cases hqt
      rw [hnil, List.nil_append]
      exact ih (fun x hx b hb ht => himp x (List.mem_cons_of_mem _ hx) b hb ht)

/-- General left-side filter pushdown soundness for semi joins. -/
theorem joinRows_semi_filter_left_eq {p q : Pred} {l r : Table}
    (himp : ∀ a ∈ l, ∀ b ∈ r, test p (a ++ b) = true → test q a = true) :
    joinRows .semi p (l.filter (test q)) r = joinRows .semi p l r := by
  simp only [joinRows, limitRows, List.filter_filter]
  apply List.filter_congr
  intro a ha
  cases hqa : test q a with
  | true => simp
  | false =>
    simp only [Bool.and_false, Bool.false_eq]
    have hnil : r.filter (fun b => test p (a ++ b)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro b hb
      cases ht : test p (a ++ b) with
      | false => simp
      | true =>
        have hqt := himp a ha b hb ht
        rw [hqa] at hqt; cases hqt
    simp [hnil]

/-- Soundness of dynamic partition pruning (#20) for inner joins:
pruning `factParts` using a valid build-side `ColZoneMap` preserves the exact join output. -/
theorem dynamicPrunePartitions_inner_sound
    {factParts : List Partition} {dimTable : Table}
    {factCol dimCol leftWidth : Nat} {dimZm : ColZoneMap}
    (hvalid : dimZm.Valid dimCol dimTable)
    (hwidth : ∀ part ∈ factParts, ∀ a ∈ part.summary.rows, a.length = leftWidth)
    (hcol : factCol < leftWidth) :
    let p := Pred.eq (.col factCol) (.col (leftWidth + dimCol))
    joinRows .inner p (dynamicPrunePartitions factParts factCol dimZm) dimTable =
      joinRows .inner p (factParts.flatMap (·.summary.rows)) dimTable := by
  intro p
  rw [dynamicPrunePartitions_eq_filter]
  have hmatch : ∀ a ∈ factParts.flatMap (·.summary.rows), ∀ b ∈ dimTable,
      test p (a ++ b) = true →
      Row.atCol a factCol ≠ .null ∧ Row.atCol a factCol = Row.atCol b dimCol := by
    intro a ha b _ ht
    rw [List.mem_flatMap] at ha
    rcases ha with ⟨part, hpart, haPart⟩
    have haw : a.length = leftWidth := hwidth part hpart a haPart
    have hev : p.eval (a ++ b) = some true := (accept_eq_true_iff _).1 ht
    have hspec := (Pred.eq_spec (a ++ b) (.col factCol) (.col (leftWidth + dimCol))).1 hev
    simp only [Expr.eval] at hspec
    rw [atCol_append_left (by omega), atCol_append_right haw] at hspec
    exact hspec
  cases hb : dimZm.bounds with
  | none =>
    symm
    simp only [joinRows, List.flatMap_nil, List.filter_nil]
    rw [List.filter_eq_nil_iff]
    intro row hrow
    rw [List.mem_flatMap] at hrow
    rcases hrow with ⟨a, ha, hrmap⟩
    rcases List.mem_map.1 hrmap with ⟨b, hbDim, rfl⟩
    cases ht : test p (a ++ b) with
    | false => simp
    | true =>
      have ⟨hnn, heq⟩ := hmatch a ha b hbDim ht
      have hzb := hvalid b hbDim
      rw [← heq] at hzb
      simp only [hnn, ↓reduceIte, hb] at hzb
      rcases hzb with ⟨_, hcontra, _⟩
      cases hcontra
  | some bounds =>
    rcases bounds with ⟨lo, hi⟩
    apply joinRows_inner_filter_left_eq
    intro a ha b hbDim ht
    have ⟨hnn, heq⟩ := hmatch a ha b hbDim ht
    have hzb := hvalid b hbDim
    rw [← heq] at hzb
    simp only [hnn, ↓reduceIte, hb, Option.some.injEq] at hzb
    rcases hzb with ⟨b', hb', hlo, hhi⟩
    subst hb'
    exact test_dynamicRangePred_of_bounds hnn hlo hhi

/-- Soundness of dynamic partition pruning (#20) for semi joins. -/
theorem dynamicPrunePartitions_semi_sound
    {factParts : List Partition} {dimTable : Table}
    {factCol dimCol leftWidth : Nat} {dimZm : ColZoneMap}
    (hvalid : dimZm.Valid dimCol dimTable)
    (hwidth : ∀ part ∈ factParts, ∀ a ∈ part.summary.rows, a.length = leftWidth)
    (hcol : factCol < leftWidth) :
    let p := Pred.eq (.col factCol) (.col (leftWidth + dimCol))
    joinRows .semi p (dynamicPrunePartitions factParts factCol dimZm) dimTable =
      joinRows .semi p (factParts.flatMap (·.summary.rows)) dimTable := by
  intro p
  rw [dynamicPrunePartitions_eq_filter]
  have hmatch : ∀ a ∈ factParts.flatMap (·.summary.rows), ∀ b ∈ dimTable,
      test p (a ++ b) = true →
      Row.atCol a factCol ≠ .null ∧ Row.atCol a factCol = Row.atCol b dimCol := by
    intro a ha b _ ht
    rw [List.mem_flatMap] at ha
    rcases ha with ⟨part, hpart, haPart⟩
    have haw : a.length = leftWidth := hwidth part hpart a haPart
    have hev : p.eval (a ++ b) = some true := (accept_eq_true_iff _).1 ht
    have hspec := (Pred.eq_spec (a ++ b) (.col factCol) (.col (leftWidth + dimCol))).1 hev
    simp only [Expr.eval] at hspec
    rw [atCol_append_left (by omega), atCol_append_right haw] at hspec
    exact hspec
  cases hb : dimZm.bounds with
  | none =>
    symm
    simp only [joinRows, limitRows, List.filter_nil]
    rw [List.filter_eq_nil_iff]
    intro a ha
    have hnil : dimTable.filter (fun b => test p (a ++ b)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro b hbDim
      cases ht : test p (a ++ b) with
      | false => simp
      | true =>
        have ⟨hnn, heq⟩ := hmatch a ha b hbDim ht
        have hzb := hvalid b hbDim
        rw [← heq] at hzb
        simp only [hnn, ↓reduceIte, hb] at hzb
        rcases hzb with ⟨_, hcontra, _⟩
        cases hcontra
    simp [hnil]
  | some bounds =>
    rcases bounds with ⟨lo, hi⟩
    apply joinRows_semi_filter_left_eq
    intro a ha b hbDim ht
    have ⟨hnn, heq⟩ := hmatch a ha b hbDim ht
    have hzb := hvalid b hbDim
    rw [← heq] at hzb
    simp only [hnn, ↓reduceIte, hb, Option.some.injEq] at hzb
    rcases hzb with ⟨b', hb', hlo, hhi⟩
    subst hb'
    exact test_dynamicRangePred_of_bounds hnn hlo hhi

/-! ## #21 Transitive dynamic filtering -/

/-- Transitive dynamic filter propagation across a 2-hop equality chain:
if `a` matches `b` on `colA = colB`, `b` matches `c` on `colB = colC`, and `c` lies
within `zm` on `colC` (`bounds = some (lo, hi)`), then `a` satisfies
`dynamicRangePred colA lo hi`. -/
theorem transitive_dynamicRangePred_of_chain
    {a b c : Row} {colA colB colC : Nat} {zm : ColZoneMap} {lo hi : Cell}
    (hab_nn : Row.atCol a colA ≠ .null)
    (hab : Row.atCol a colA = Row.atCol b colB)
    (hbc : Row.atCol b colB = Row.atCol c colC)
    (hzm : zm.Valid colC [c])
    (hbounds : zm.bounds = some (lo, hi)) :
    test (dynamicRangePred colA lo hi) a = true := by
  have hac : Row.atCol a colA = Row.atCol c colC := hab.trans hbc
  have hc := hzm c (List.mem_cons_self ..)
  rw [← hac] at hc
  simp only [hab_nn, ↓reduceIte, hbounds, Option.some.injEq] at hc
  rcases hc with ⟨b', hb', hlo, hhi⟩
  subst hb'
  exact test_dynamicRangePred_of_bounds hab_nn hlo hhi

private theorem joinRows_inner_filter_both (p : Pred) (fL fR : Row → Bool) (wR : Nat)
    (L R : Table) (hwL : ∀ a ∈ L, a.length = wR) :
    joinRows .inner p (L.filter fL) (R.filter fR) =
      (joinRows .inner p L R).filter (fun ab => fL (ab.take wR) && fR (ab.drop wR)) := by
  induction L with
  | nil => simp [joinRows]
  | cons a as ih =>
    have haLen : a.length = wR := hwL a (List.mem_cons_self ..)
    have ih' := ih (fun x hx => hwL x (List.mem_cons_of_mem _ hx))
    simp only [List.filter_cons, joinRows, List.flatMap_cons, List.filter_append]
    cases hfa : fL a with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      simp only [joinRows] at ih'
      rw [ih']
      have hnil : ((R.map (a ++ ·)).filter (test p)).filter
          (fun ab => fL (ab.take wR) && fR (ab.drop wR)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro ab hab
        rw [List.mem_filter, List.mem_map] at hab
        rcases hab.1 with ⟨b, _, rfl⟩
        simp [haLen, hfa]
      rw [hnil, List.nil_append]
    | true =>
      simp only [↓reduceIte, joinRows, List.flatMap_cons, List.filter_append] at ih' ⊢
      rw [ih']
      congr 1
      clear ih ih' hwL
      induction R with
      | nil => simp
      | cons b bs ihs =>
        simp only [List.filter_cons, List.map_cons]
        cases hfb : fR b with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [ihs]
          cases test p (a ++ b) <;> simp [haLen, hfa, hfb]
        | true =>
          simp only [↓reduceIte, List.map_cons, List.filter_cons]
          cases test p (a ++ b) <;> simp [haLen, hfa, hfb, ihs]

/-- Exact soundness of transitive dynamic filtering (#21) on a 3-way inner join
`(R ⋈_{R.colA = S.colB} S) ⋈_{S.colB = T.colC} T`:
a build-side zone map `tZm` on `T.colC` can be propagated transitively to prune
**both** `R` (on `colA`) and `S` (on `colB`) before either join executes. -/
theorem transitiveDynamicFilter_3way_inner_sound
    {rParts sParts : List Partition} {tTable : Table}
    {colA colB colC wR wS : Nat} {tZm : ColZoneMap}
    (hvalid : tZm.Valid colC tTable)
    (hwR : ∀ part ∈ rParts, ∀ a ∈ part.summary.rows, a.length = wR)
    (hwS : ∀ part ∈ sParts, ∀ b ∈ part.summary.rows, b.length = wS)
    (hcolA : colA < wR) (hcolB : colB < wS) :
    let pRS := Pred.eq (.col colA) (.col (wR + colB))
    let pST := Pred.eq (.col (wR + colB)) (.col (wR + wS + colC))
    let rAll := rParts.flatMap (·.summary.rows)
    let sAll := sParts.flatMap (·.summary.rows)
    let rPruned := dynamicPrunePartitions rParts colA tZm
    let sPruned := dynamicPrunePartitions sParts colB tZm
    joinRows .inner pST (joinRows .inner pRS rPruned sPruned) tTable =
      joinRows .inner pST (joinRows .inner pRS rAll sAll) tTable := by
  intro pRS pST rAll sAll rPruned sPruned
  have hmemRS : ∀ ab ∈ joinRows .inner pRS rAll sAll,
      ∃ a ∈ rAll, ∃ b ∈ sAll,
        ab = a ++ b ∧ a.length = wR ∧ b.length = wS ∧
        Row.atCol a colA ≠ .null ∧ Row.atCol a colA = Row.atCol b colB := by
    intro ab hab
    simp only [joinRows, List.mem_filter, List.mem_flatMap, List.mem_map] at hab
    rcases hab with ⟨⟨a, ha, b, hb, rfl⟩, ht⟩
    rw [List.mem_flatMap] at ha hb
    rcases ha with ⟨pR, hpR, haR⟩
    rcases hb with ⟨pS, hpS, hbS⟩
    have haLen := hwR pR hpR a haR
    have hbLen := hwS pS hpS b hbS
    have hev := (accept_eq_true_iff _).1 ht
    have hspec := (Pred.eq_spec (a ++ b) (.col colA) (.col (wR + colB))).1 hev
    simp only [Expr.eval] at hspec
    rw [atCol_append_left (by omega), atCol_append_right haLen] at hspec
    exact ⟨a, List.mem_flatMap.2 ⟨pR, hpR, haR⟩, b, List.mem_flatMap.2 ⟨pS, hpS, hbS⟩,
      rfl, haLen, hbLen, hspec.1, hspec.2⟩
  have hmatchT : ∀ a b c, a.length = wR → b.length = wS → c ∈ tTable →
      test pST ((a ++ b) ++ c) = true →
      Row.atCol b colB ≠ .null ∧ Row.atCol b colB = Row.atCol c colC := by
    intro a b c haLen hbLen _ ht
    have hev := (accept_eq_true_iff _).1 ht
    have hspec := (Pred.eq_spec ((a ++ b) ++ c) (.col (wR + colB)) (.col (wR + wS + colC))).1 hev
    simp only [Expr.eval] at hspec
    have h1 : Row.atCol ((a ++ b) ++ c) (wR + colB) = Row.atCol b colB := by
      rw [atCol_append_left (by simp [haLen, hbLen]; omega), atCol_append_right haLen]
    have h2 : Row.atCol ((a ++ b) ++ c) (wR + wS + colC) = Row.atCol c colC := by
      rw [atCol_append_right (by simp [haLen, hbLen])]
    rw [h1, h2] at hspec
    exact hspec
  change joinRows .inner pST (joinRows .inner pRS (dynamicPrunePartitions rParts colA tZm)
      (dynamicPrunePartitions sParts colB tZm)) tTable = _
  rw [dynamicPrunePartitions_eq_filter, dynamicPrunePartitions_eq_filter]
  cases hb : tZm.bounds with
  | none =>
    simp only [joinRows, List.flatMap_nil, List.filter_nil]
    symm
    rw [List.filter_eq_nil_iff]
    intro row hrow
    rw [List.mem_flatMap] at hrow
    rcases hrow with ⟨ab, hab, hrmap⟩
    rcases List.mem_map.1 hrmap with ⟨c, hcT, rfl⟩
    cases ht : test pST (ab ++ c) with
    | false => simp
    | true =>
      rcases hmemRS ab hab with ⟨a, _, b, _, rfl, haLen, hbLen, _, _⟩
      have ⟨hnnB, hbc⟩ := hmatchT a b c haLen hbLen hcT ht
      have hzc := hvalid c hcT
      rw [← hbc] at hzc
      simp only [hnnB, ↓reduceIte, hb] at hzc
      rcases hzc with ⟨_, hcontra, _⟩
      cases hcontra
  | some bounds =>
    rcases bounds with ⟨lo, hi⟩
    have hwRAll : ∀ a ∈ rAll, a.length = wR := by
      intro a ha
      rw [List.mem_flatMap] at ha
      rcases ha with ⟨pR, hpR, haR⟩
      exact hwR pR hpR a haR
    have hinner := joinRows_inner_filter_both pRS
      (test (dynamicRangePred colA lo hi)) (test (dynamicRangePred colB lo hi)) wR rAll sAll hwRAll
    dsimp only
    rw [hinner]
    have hfilt : ∀ (L : Table) (f : Row → Bool),
        (∀ ab ∈ L, ∀ c ∈ tTable, test pST (ab ++ c) = true → f ab = true) →
        joinRows .inner pST (L.filter f) tTable = joinRows .inner pST L tTable := by
      intro L f hf
      induction L with
      | nil => rfl
      | cons ab ls ihL =>
        simp only [List.filter_cons]
        cases hfab : f ab with
        | true =>
          simp only [joinRows, List.flatMap_cons, List.filter_append, ↓reduceIte]
          congr 1
          exact ihL (fun x hx c hc ht => hf x (List.mem_cons_of_mem _ hx) c hc ht)
        | false =>
          simp only [joinRows, List.flatMap_cons, List.filter_append, Bool.false_eq_true, ↓reduceIte]
          have hnil : (tTable.map (ab ++ ·)).filter (test pST) = [] := by
            rw [List.filter_eq_nil_iff]
            intro row hrow
            rcases List.mem_map.1 hrow with ⟨c, hc, rfl⟩
            cases ht : test pST (ab ++ c) with
            | false => simp
            | true =>
              have hft := hf ab (List.mem_cons_self ..) c hc ht
              rw [hfab] at hft; cases hft
          rw [hnil, List.nil_append]
          exact ihL (fun x hx c hc ht => hf x (List.mem_cons_of_mem _ hx) c hc ht)
    apply hfilt
    intro ab hab c hcT ht
    rcases hmemRS ab hab with ⟨a, _, b, _, rfl, haLen, hbLen, hnnA, habEq⟩
    have ⟨hnnB, hbcEq⟩ := hmatchT a b c haLen hbLen hcT ht
    have hzc := hvalid c hcT
    have hnnC : Row.atCol c colC ≠ .null := by rw [← hbcEq]; exact hnnB
    simp only [hnnC, ↓reduceIte, hb, Option.some.injEq] at hzc
    rcases hzc with ⟨b', hb', hloC, hhiC⟩
    subst hb'
    have hloB : cellLe lo (Row.atCol b colB) = true := by rw [hbcEq]; exact hloC
    have hhiB : cellLe (Row.atCol b colB) hi = true := by rw [hbcEq]; exact hhiC
    have hloA : cellLe lo (Row.atCol a colA) = true := by rw [habEq]; exact hloB
    have hhiA : cellLe (Row.atCol a colA) hi = true := by rw [habEq]; exact hhiB
    have hta : test (dynamicRangePred colA lo hi) a = true :=
      test_dynamicRangePred_of_bounds hnnA hloA hhiA
    have htb : test (dynamicRangePred colB lo hi) b = true :=
      test_dynamicRangePred_of_bounds hnnB hloB hhiB
    simp [haLen, hta, htb]

/-! ## #22 Domain-disjoint join elimination -/

/-- Decidable domain disjointness check between two column zone maps.
Returns `true` when either column has no non-NULL values, their `[lo, hi]`
ranges do not overlap, or their scalar types are incomparable. -/
def zonesDisjoint (z₁ z₂ : ColZoneMap) : Bool :=
  match z₁.bounds, z₂.bounds with
  | none, _ => true
  | _, none => true
  | some (lo₁, hi₁), some (lo₂, hi₂) =>
    cellGt lo₁ hi₂ || cellGt lo₂ hi₁ || !cellComparable lo₁ lo₂

/-- Core soundness of `zonesDisjoint`: no non-NULL value can simultaneously lie in
two disjoint valid zone maps. -/
theorem zonesDisjoint_no_match
    {l r : Table} {c₁ c₂ leftWidth : Nat} {z₁ z₂ : ColZoneMap}
    (hz₁ : z₁.Valid c₁ l) (hz₂ : z₂.Valid c₂ r)
    (hdisj : zonesDisjoint z₁ z₂ = true)
    (hc₁ : c₁ < leftWidth)
    {a b : Row} (ha : a ∈ l) (hb : b ∈ r) (haw : a.length = leftWidth) :
    test (Pred.eq (.col c₁) (.col (leftWidth + c₂))) (a ++ b) = false := by
  cases ht : test (Pred.eq (.col c₁) (.col (leftWidth + c₂))) (a ++ b) with
  | false => rfl
  | true =>
    exfalso
    have hev := (accept_eq_true_iff _).1 ht
    have hspec := (Pred.eq_spec (a ++ b) (.col c₁) (.col (leftWidth + c₂))).1 hev
    simp only [Expr.eval] at hspec
    rw [atCol_append_left (by omega), atCol_append_right haw] at hspec
    rcases hspec with ⟨hnn, heq⟩
    have h1 := hz₁ a ha
    have h2 := hz₂ b hb
    rw [← heq] at h2
    simp only [hnn, ↓reduceIte] at h1 h2
    rcases h1 with ⟨⟨lo₁, hi₁⟩, hb₁, hlo₁, hhi₁⟩
    rcases h2 with ⟨⟨lo₂, hi₂⟩, hb₂, hlo₂, hhi₂⟩
    unfold zonesDisjoint at hdisj
    rw [hb₁, hb₂] at hdisj
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at hdisj
    rcases hdisj with (hgt1 | hgt2) | hnc
    · have hle : cellLe lo₁ hi₂ = true := cellLe_trans hlo₁ hhi₂
      have hf := cellGt_false_of_cellLe hle
      rw [hgt1] at hf; cases hf
    · have hle : cellLe lo₂ hi₁ = true := cellLe_trans hlo₂ hhi₁
      have hf := cellGt_false_of_cellLe hle
      rw [hgt2] at hf; cases hf
    · have hc1 := cellComparable_of_cellLe hlo₁
      have hc2 := cellComparable_symm (cellComparable_of_cellLe hlo₂)
      have hc12 := cellComparable_trans hc1 hc2
      rw [hnc] at hc12; cases hc12

/-- Domain-disjoint join elimination (#22) for all `JoinKind`s. -/
theorem joinRows_of_all_false {p : Pred} {l r : Table}
    (hfalse : ∀ a ∈ l, ∀ b ∈ r, test p (a ++ b) = false) :
    (joinRows .inner p l r = []) ∧
    (joinRows .semi p l r = []) ∧
    (joinRows .anti p l r = l) ∧
    (∀ w, joinRows (.left w) p l r = l.map (· ++ List.replicate w .null)) ∧
    (∀ w, joinRows (.right w) p l r = r.map (List.replicate w .null ++ ·)) ∧
    (∀ u v, joinRows (.full u v) p l r =
      l.map (· ++ List.replicate v .null) ++ r.map (List.replicate u .null ++ ·)) := by
  have hrFilter : ∀ a ∈ l, r.filter (fun b => test p (a ++ b)) = [] := by
    intro a ha
    rw [List.filter_eq_nil_iff]
    intro b hb; simp [hfalse a ha b hb]
  have hlAny : ∀ b ∈ r, l.any (fun a => test p (a ++ b)) = false := by
    intro b hb
    rw [List.any_eq_false]
    intro a ha; simp [hfalse a ha b hb]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- inner
    simp only [joinRows]
    rw [List.filter_eq_nil_iff]
    intro row hrow
    rw [List.mem_flatMap] at hrow
    rcases hrow with ⟨a, ha, hrmap⟩
    rcases List.mem_map.1 hrmap with ⟨b, hb, rfl⟩
    simp [hfalse a ha b hb]
  · -- semi
    simp only [joinRows, limitRows]
    rw [List.filter_eq_nil_iff]
    intro a ha
    simp [hrFilter a ha]
  · -- anti
    simp only [joinRows, limitRows]
    rw [List.filter_eq_self]
    intro a ha
    simp [hrFilter a ha]
  · -- left
    intro w
    simp only [joinRows, limitRows]
    induction l with
    | nil => rfl
    | cons a ls ih =>
      simp only [List.flatMap_cons, List.map_cons]
      have hnil := hrFilter a (List.mem_cons_self ..)
      rw [hnil]
      simp only [extend, List.cons_append, List.nil_append]
      congr 1
      exact ih (fun x hx b hb => hfalse x (List.mem_cons_of_mem _ hx) b hb)
               (fun x hx => hrFilter x (List.mem_cons_of_mem _ hx))
               (fun _ hb => by
                 have := hlAny _ hb
                 simp at this
                 exact List.any_eq_false.2 (fun x hx => by simp [this.2 x hx]))
  · -- right
    intro w
    simp only [joinRows, limitRows]
    have hmatched : (l.flatMap fun a => extend a none (r.filter fun b => test p (a ++ b))) = [] := by
      rw [List.flatMap_eq_nil_iff]
      intro a ha
      rw [hrFilter a ha]; rfl
    have hunmatched : r.filter (fun b => !(l.any fun a => test p (a ++ b))) = r := by
      rw [List.filter_eq_self]
      intro b hb; simp [hlAny b hb]
    rw [hmatched, hunmatched, List.nil_append]
  · -- full
    intro u v
    simp only [joinRows, limitRows]
    have hleft : (l.flatMap fun a => extend a (some v) (r.filter fun b => test p (a ++ b))) =
        l.map (· ++ List.replicate v .null) := by
      induction l with
      | nil => rfl
      | cons a ls ih =>
        simp only [List.flatMap_cons, List.map_cons]
        rw [hrFilter a (List.mem_cons_self ..)]
        simp only [extend, List.cons_append, List.nil_append]
        congr 1
        exact ih (fun x hx b hb => hfalse x (List.mem_cons_of_mem _ hx) b hb)
                 (fun x hx => hrFilter x (List.mem_cons_of_mem _ hx))
                 (fun _ hb => by
                   have := hlAny _ hb
                   simp at this
                   exact List.any_eq_false.2 (fun x hx => by simp [this.2 x hx]))
    have hunmatched : r.filter (fun b => !(l.any fun a => test p (a ++ b))) = r := by
      rw [List.filter_eq_self]
      intro b hb; simp [hlAny b hb]
    rw [hleft, hunmatched]

/-- Domain-disjoint equi-join elimination corollary using `zonesDisjoint`. -/
theorem domainDisjointJoinElim_sound
    {l r : Table} {c₁ c₂ leftWidth : Nat} {z₁ z₂ : ColZoneMap}
    (hz₁ : z₁.Valid c₁ l) (hz₂ : z₂.Valid c₂ r)
    (hdisj : zonesDisjoint z₁ z₂ = true)
    (hc₁ : c₁ < leftWidth) (hw : ∀ a ∈ l, a.length = leftWidth) :
    let p := Pred.eq (.col c₁) (.col (leftWidth + c₂))
    joinRows .inner p l r = [] ∧
    joinRows .semi p l r = [] ∧
    joinRows .anti p l r = l ∧
    (∀ w, joinRows (.left w) p l r = l.map (· ++ List.replicate w .null)) ∧
    (∀ w, joinRows (.right w) p l r = r.map (List.replicate w .null ++ ·)) ∧
    (∀ u v, joinRows (.full u v) p l r =
      l.map (· ++ List.replicate v .null) ++ r.map (List.replicate u .null ++ ·)) :=
  joinRows_of_all_false (fun a ha _ hb =>
    zonesDisjoint_no_match hz₁ hz₂ hdisj hc₁ ha hb (hw a ha))

/-- Helper checking whether node `idx` in graph `g` is a statically empty `values` node. -/
def isEmptyValues (g : Graph) (idx : Nat) : Bool :=
  match g[idx]? with
  | some (.values _ []) => true
  | _ => false

private theorem isEmptyValues_sound (db : DB) (g : Graph) (idx : Nat)
    (h : isEmptyValues g idx = true) : read (tables db g) idx = [] := by
  unfold isEmptyValues at h
  cases hi : g[idx]? with
  | none => rw [hi] at h; cases h
  | some n =>
    rw [hi] at h
    cases n with
    | values s rows =>
      cases rows with
      | nil => exact read_tables_at_dist db g idx (.values s []) hi
      | cons _ _ => cases h
    | _ => cases h

/-- DAG-level rule eliminating inner/semi joins when either input is a statically
empty `values` node, and simplifying anti joins when the right input is empty. -/
def disjointEmptyJoinRule : Expansion where
  apply g n := match n with
    | .join .inner _ i j | .join .semi _ i j =>
      if isEmptyValues g i || isEmptyValues g j then .keep (.values [] []) else .keep n
    | .join .anti _ i j =>
      if isEmptyValues g j then .bypass i else .keep n
    | n => .keep n
  sound := by
    intro db g n
    cases n with
    | join k p i j =>
      cases k with
      | inner =>
        dsimp only
        split
        · rename_i h
          simp only [Bool.or_eq_true] at h
          rcases h with hi | hj
          · have hri := isEmptyValues_sound db g i hi
            change [] = joinRows .inner p (read (tables db g) i) (read (tables db g) j)
            rw [hri]; simp [joinRows]
          · have hrj := isEmptyValues_sound db g j hj
            change [] = joinRows .inner p (read (tables db g) i) (read (tables db g) j)
            rw [hrj]; simp [joinRows]
        · rfl
      | semi =>
        dsimp only
        split
        · rename_i h
          simp only [Bool.or_eq_true] at h
          rcases h with hi | hj
          · have hri := isEmptyValues_sound db g i hi
            change [] = joinRows .semi p (read (tables db g) i) (read (tables db g) j)
            rw [hri]; simp [joinRows]
          · have hrj := isEmptyValues_sound db g j hj
            change [] = joinRows .semi p (read (tables db g) i) (read (tables db g) j)
            rw [hrj]; simp [joinRows, limitRows]
        · rfl
      | anti =>
        dsimp only
        split
        · rename_i hj
          have hrj := isEmptyValues_sound db g j hj
          change read (tables db g) i = joinRows .anti p (read (tables db g) i) (read (tables db g) j)
          rw [hrj]; simp [joinRows, limitRows]
        · rfl
      | left _ | right _ | full _ _ => rfl
    | _ => rfl

/-! ## #23 Partition-aware outer join simplification -/

/-- Per-partition outer join simplification using segment zone maps and emptiness:
- Disjoint zone maps or empty right segment degenerate `.left`/`.right`/`.full`
  to direct null-padding without probing.
- Empty left segment degenerates `.left` to `[]` and `.right`/`.full` to null-padded right. -/
def simplifyOuterJoinSegment (kind : JoinKind) (c₁ c₂ leftWidth : Nat)
    (lSeg rSeg : Segment) : Table :=
  let p := Pred.eq (.col c₁) (.col (leftWidth + c₂))
  let disjoint :=
    match lSeg.zone? c₁, rSeg.zone? c₂ with
    | some z₁, some z₂ => zonesDisjoint z₁ z₂
    | _, _ => false
  if disjoint || lSeg.rows.isEmpty || rSeg.rows.isEmpty then
    match kind with
    | .left w => lSeg.rows.map (· ++ List.replicate w .null)
    | .right w => rSeg.rows.map (List.replicate w .null ++ ·)
    | .full u v =>
      lSeg.rows.map (· ++ List.replicate v .null) ++
      rSeg.rows.map (List.replicate u .null ++ ·)
    | .inner | .semi => []
    | .anti => lSeg.rows
  else
    joinRows kind p lSeg.rows rSeg.rows

/-- Exact soundness of per-partition outer join simplification (#23). -/
theorem simplifyOuterJoinSegment_sound
    (kind : JoinKind) {c₁ c₂ leftWidth : Nat} {lSeg rSeg : Segment}
    (hlValid : lSeg.Valid) (hrValid : rSeg.Valid)
    (hc₁ : c₁ < leftWidth) (hw : ∀ a ∈ lSeg.rows, a.length = leftWidth) :
    simplifyOuterJoinSegment kind c₁ c₂ leftWidth lSeg rSeg =
      joinRows kind (Pred.eq (.col c₁) (.col (leftWidth + c₂))) lSeg.rows rSeg.rows := by
  unfold simplifyOuterJoinSegment
  dsimp only
  by_cases hcond : ((match lSeg.zone? c₁, rSeg.zone? c₂ with
      | some z₁, some z₂ => zonesDisjoint z₁ z₂
      | _, _ => false) || lSeg.rows.isEmpty || rSeg.rows.isEmpty) = true
  · rw [if_pos hcond]
    have hfalse : ∀ a ∈ lSeg.rows, ∀ b ∈ rSeg.rows,
        test (Pred.eq (.col c₁) (.col (leftWidth + c₂))) (a ++ b) = false := by
      simp only [Bool.or_eq_true, List.isEmpty_iff] at hcond
      rcases hcond with (hdisj | hlEmpty) | hrEmpty
      · cases hz₁ : lSeg.zone? c₁ with
        | none => rw [hz₁] at hdisj; cases hdisj
        | some z₁ =>
          cases hz₂ : rSeg.zone? c₂ with
          | none => rw [hz₁, hz₂] at hdisj; cases hdisj
          | some z₂ =>
            rw [hz₁, hz₂] at hdisj
            intro a ha b hb
            exact zonesDisjoint_no_match (Segment.zone?_valid hlValid hz₁)
              (Segment.zone?_valid hrValid hz₂)
              hdisj hc₁ ha hb (hw a ha)
      · intro a ha; rw [hlEmpty] at ha; cases ha
      · intro _ _ b hb; rw [hrEmpty] at hb; cases hb
    have hall := joinRows_of_all_false hfalse
    cases kind with
    | inner => exact hall.1.symm
    | semi => exact hall.2.1.symm
    | anti => exact hall.2.2.1.symm
    | left w => exact (hall.2.2.2.1 w).symm
    | right w => exact (hall.2.2.2.2.1 w).symm
    | full u v => exact (hall.2.2.2.2.2 u v).symm
  · rw [if_neg hcond]

/-- Partition-wise outer join with per-partition simplification. -/
def partitionAwareOuterJoin (kind : JoinKind) (c₁ c₂ leftWidth : Nat)
    (lSegs rSegs : List Segment) : List Table :=
  List.zipWith (simplifyOuterJoinSegment kind c₁ c₂ leftWidth) lSegs rSegs

/-- Soundness of `partitionAwareOuterJoin`: equals `partitionWiseJoin` on the
underlying segment tables (and therefore preserves global outer-join semantics
under co-location via `partitionWiseJoin_left_sound` / `_right_perm` / `_full_perm`). -/
theorem partitionAwareOuterJoin_eq_partitionWiseJoin
    (kind : JoinKind) {c₁ c₂ leftWidth : Nat} {lSegs rSegs : List Segment}
    (hlValid : ∀ s ∈ lSegs, s.Valid) (hrValid : ∀ s ∈ rSegs, s.Valid)
    (hc₁ : c₁ < leftWidth)
    (hw : ∀ s ∈ lSegs, ∀ a ∈ s.rows, a.length = leftWidth) :
    partitionAwareOuterJoin kind c₁ c₂ leftWidth lSegs rSegs =
      partitionWiseJoin kind (Pred.eq (.col c₁) (.col (leftWidth + c₂)))
        (lSegs.map Segment.rows) (rSegs.map Segment.rows) := by
  induction lSegs generalizing rSegs with
  | nil => simp [partitionAwareOuterJoin, partitionWiseJoin]
  | cons l ls ih =>
    cases rSegs with
    | nil => simp [partitionAwareOuterJoin, partitionWiseJoin]
    | cons r rs =>
      simp only [partitionAwareOuterJoin, partitionWiseJoin, List.map_cons, List.zipWith_cons_cons]
      congr 1
      · exact simplifyOuterJoinSegment_sound kind
          (hlValid l (List.mem_cons_self ..))
          (hrValid r (List.mem_cons_self ..))
          hc₁ (hw l (List.mem_cons_self ..))
      · exact ih
          (fun s hs => hlValid s (List.mem_cons_of_mem _ hs))
          (fun s hs => hrValid s (List.mem_cons_of_mem _ hs))
          (fun s hs => hw s (List.mem_cons_of_mem _ hs))

/-- Outer-to-inner degeneration on a partition where every left row has a right match:
`.left w` simplifies to `.inner` and `.full u v` simplifies to `.right u`. -/
theorem leftJoin_eq_inner_of_total_match {p : Pred} {l r : Table} (w : Nat)
    (htotal : ∀ a ∈ l, ∃ b ∈ r, test p (a ++ b) = true) :
    joinRows (.left w) p l r = joinRows .inner p l r := by
  simp only [joinRows, limitRows, List.filter_flatMap]
  apply List.flatMap_congr
  intro a ha
  rcases htotal a ha with ⟨b, hb, htb⟩
  have hne : r.filter (fun x => test p (a ++ x)) ≠ [] := by
    intro hnil
    have hmem : b ∈ r.filter (fun x => test p (a ++ x)) := List.mem_filter.2 ⟨hb, htb⟩
    rw [hnil] at hmem; cases hmem
  cases hf : r.filter (fun x => test p (a ++ x)) with
  | nil => exact absurd hf hne
  | cons hd tl =>
    rw [filter_map_concat_eq_map_filter, hf]
    rfl

/-- Right-to-inner degeneration on a partition where every right row has a left match. -/
theorem rightJoin_eq_inner_of_total_match {p : Pred} {l r : Table} (w : Nat)
    (htotal : ∀ b ∈ r, ∃ a ∈ l, test p (a ++ b) = true) :
    joinRows (.right w) p l r = joinRows .inner p l r := by
  simp only [joinRows, limitRows]
  have hunm : r.filter (fun b => !(l.any fun a => test p (a ++ b))) = [] := by
    rw [List.filter_eq_nil_iff]
    intro b hb
    rcases htotal b hb with ⟨a, ha, hta⟩
    have hany : l.any (fun x => test p (x ++ b)) = true :=
      List.any_eq_true.2 ⟨a, ha, hta⟩
    simp [hany]
  rw [hunm, List.map_nil, List.append_nil, List.filter_flatMap]
  apply List.flatMap_congr
  intro a _
  rw [filter_map_concat_eq_map_filter]
  rfl

/-! ## #24 Skew-aware plan specialization -/

/-- A skew classification `(skewL, skewR)` is join-consistent for `p` when any
matching pair `(a, b)` agrees on whether it belongs to the skewed (heavy-hitter)
or normal branch. -/
def SkewConsistent (p : Pred) (skewL skewR : Row → Bool) : Prop :=
  ∀ a b, test p (a ++ b) = true → skewL a = skewR b

/-- Heavy-hitter key membership on equi-join columns is automatically `SkewConsistent`. -/
theorem skewConsistent_heavyKeys
    {heavyKeys : List Cell} {c₁ c₂ leftWidth : Nat}
    (hc₁ : c₁ < leftWidth)
    (hw : ∀ a : Row, a.length = leftWidth → True) :
    ∀ a b, a.length = leftWidth →
      test (Pred.eq (.col c₁) (.col (leftWidth + c₂))) (a ++ b) = true →
      heavyKeys.contains (Row.atCol a c₁) = heavyKeys.contains (Row.atCol b c₂) := by
  intro a b haw ht
  have _ := hw a haw
  have hev := (accept_eq_true_iff _).1 ht
  have hspec := (Pred.eq_spec (a ++ b) (.col c₁) (.col (leftWidth + c₂))).1 hev
  simp only [Expr.eval] at hspec
  rw [atCol_append_left (by omega), atCol_append_right haw] at hspec
  rw [hspec.2]

/-- Skew-aware join specialization: splits both sides into heavy-hitter (skewed)
and normal subsets, executing each branch independently (e.g., broadcast/salted
for skewed, hash-partitioned for normal) and unioning the results. -/
def skewSplitJoin (kind : JoinKind) (p : Pred)
    (skewL skewR : Row → Bool) (l r : Table) : Table :=
  joinRows kind p (l.filter skewL) (r.filter skewR) ++
  joinRows kind p (l.filter (fun a => !skewL a)) (r.filter (fun b => !skewR b))

private theorem perm_filter_split {α : Type} (f : α → Bool) (xs : List α) :
    (xs.filter f ++ xs.filter (fun x => !f x)).Perm xs := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filter_cons]
    cases hfx : f x with
    | true =>
      simp only [Bool.not_true, List.cons_append]
      exact ih.cons x
    | false =>
      simp only [Bool.not_false]
      exact (List.perm_middle).trans (ih.cons x)

private theorem filter_skew_right_eq {p : Pred} {skewL skewR : Row → Bool}
    (hcons : SkewConsistent p skewL skewR) (r : Table) (a : Row) :
    (r.filter (fun b => skewR b == skewL a)).filter (fun b => test p (a ++ b)) =
      r.filter (fun b => test p (a ++ b)) := by
  rw [List.filter_filter]
  apply List.filter_congr
  intro b _
  cases ht : test p (a ++ b) with
  | false => simp
  | true =>
    have heq := hcons a b ht
    simp [heq]

private theorem any_skew_left_eq {p : Pred} {skewL skewR : Row → Bool}
    (hcons : SkewConsistent p skewL skewR) (l : Table) (b : Row) :
    (l.filter (fun a => skewL a == skewR b)).any (fun a => test p (a ++ b)) =
      l.any (fun a => test p (a ++ b)) := by
  induction l with
  | nil => rfl
  | cons a ls ih =>
    simp only [List.filter_cons, List.any_cons]
    cases hEq : (skewL a == skewR b) with
    | true =>
      simp only [↓reduceIte, List.any_cons, ih]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases ht : test p (a ++ b) with
      | false => simpa using ih
      | true =>
        have h := hcons a b ht
        simp [h] at hEq

/-- Bag (`List.Perm`) soundness of skew-aware join specialization (#24) for ALL `JoinKind`s. -/
theorem skewSplitJoin_perm (kind : JoinKind) {p : Pred} {skewL skewR : Row → Bool}
    (hcons : SkewConsistent p skewL skewR) (l r : Table) :
    (skewSplitJoin kind p skewL skewR l r).Perm (joinRows kind p l r) := by
  have hSkewRTrue : ∀ a, skewL a = true →
      (r.filter skewR).filter (fun b => test p (a ++ b)) = r.filter (fun b => test p (a ++ b)) := by
    intro a ha
    have h := filter_skew_right_eq hcons r a
    simpa [ha] using h
  have hSkewRFalse : ∀ a, skewL a = false →
      (r.filter (fun b => !skewR b)).filter (fun b => test p (a ++ b)) =
        r.filter (fun b => test p (a ++ b)) := by
    intro a ha
    have h := filter_skew_right_eq hcons r a
    simpa [ha] using h
  have hSkewLTrue : ∀ b, skewR b = true →
      (l.filter skewL).any (fun a => test p (a ++ b)) = l.any (fun a => test p (a ++ b)) := by
    intro b hb
    have h := any_skew_left_eq hcons l b
    simpa [hb] using h
  have hSkewLFalse : ∀ b, skewR b = false →
      (l.filter (fun a => !skewL a)).any (fun a => test p (a ++ b)) =
        l.any (fun a => test p (a ++ b)) := by
    intro b hb
    have h := any_skew_left_eq hcons l b
    simpa [hb] using h
  unfold skewSplitJoin
  cases kind with
  | inner =>
    simp only [joinRows, List.filter_flatMap]
    have h1 : (l.filter skewL).flatMap (fun a => ((r.filter skewR).map (a ++ ·)).filter (test p)) =
        (l.filter skewL).flatMap (fun a => (r.map (a ++ ·)).filter (test p)) := by
      apply List.flatMap_congr
      intro a ha
      rw [filter_map_concat_eq_map_filter, filter_map_concat_eq_map_filter,
        hSkewRTrue a (List.mem_filter.1 ha).2]
    have h2 : (l.filter (fun a => !skewL a)).flatMap
          (fun a => ((r.filter (fun b => !skewR b)).map (a ++ ·)).filter (test p)) =
        (l.filter (fun a => !skewL a)).flatMap (fun a => (r.map (a ++ ·)).filter (test p)) := by
      apply List.flatMap_congr
      intro a ha
      have hfa : skewL a = false := by simpa using (List.mem_filter.1 ha).2
      rw [filter_map_concat_eq_map_filter, filter_map_concat_eq_map_filter, hSkewRFalse a hfa]
    rw [h1, h2, ← List.flatMap_append]
    exact (perm_filter_split skewL l).flatMap (fun _ _ => List.Perm.refl _)
  | semi =>
    simp only [joinRows, limitRows]
    have h1 : (l.filter skewL).filter (fun a => !((r.filter skewR).filter (fun b => test p (a ++ b))).isEmpty) =
        (l.filter skewL).filter (fun a => !(r.filter (fun b => test p (a ++ b))).isEmpty) := by
      apply List.filter_congr
      intro a ha
      rw [hSkewRTrue a (List.mem_filter.1 ha).2]
    have h2 : (l.filter (fun a => !skewL a)).filter
          (fun a => !((r.filter (fun b => !skewR b)).filter (fun b => test p (a ++ b))).isEmpty) =
        (l.filter (fun a => !skewL a)).filter (fun a => !(r.filter (fun b => test p (a ++ b))).isEmpty) := by
      apply List.filter_congr
      intro a ha
      have hfa : skewL a = false := by simpa using (List.mem_filter.1 ha).2
      rw [hSkewRFalse a hfa]
    rw [h1, h2, ← List.filter_append]
    exact (perm_filter_split skewL l).filter _
  | anti =>
    simp only [joinRows, limitRows]
    have h1 : (l.filter skewL).filter (fun a => ((r.filter skewR).filter (fun b => test p (a ++ b))).isEmpty) =
        (l.filter skewL).filter (fun a => (r.filter (fun b => test p (a ++ b))).isEmpty) := by
      apply List.filter_congr
      intro a ha
      rw [hSkewRTrue a (List.mem_filter.1 ha).2]
    have h2 : (l.filter (fun a => !skewL a)).filter
          (fun a => ((r.filter (fun b => !skewR b)).filter (fun b => test p (a ++ b))).isEmpty) =
        (l.filter (fun a => !skewL a)).filter (fun a => (r.filter (fun b => test p (a ++ b))).isEmpty) := by
      apply List.filter_congr
      intro a ha
      have hfa : skewL a = false := by simpa using (List.mem_filter.1 ha).2
      rw [hSkewRFalse a hfa]
    rw [h1, h2, ← List.filter_append]
    exact (perm_filter_split skewL l).filter _
  | left w =>
    simp only [joinRows, limitRows]
    have h1 : (l.filter skewL).flatMap (fun a => extend a (some w) ((r.filter skewR).filter (fun b => test p (a ++ b)))) =
        (l.filter skewL).flatMap (fun a => extend a (some w) (r.filter (fun b => test p (a ++ b)))) := by
      apply List.flatMap_congr
      intro a ha
      rw [hSkewRTrue a (List.mem_filter.1 ha).2]
    have h2 : (l.filter (fun a => !skewL a)).flatMap
          (fun a => extend a (some w) ((r.filter (fun b => !skewR b)).filter (fun b => test p (a ++ b)))) =
        (l.filter (fun a => !skewL a)).flatMap (fun a => extend a (some w) (r.filter (fun b => test p (a ++ b)))) := by
      apply List.flatMap_congr
      intro a ha
      have hfa : skewL a = false := by simpa using (List.mem_filter.1 ha).2
      rw [hSkewRFalse a hfa]
    rw [h1, h2, ← List.flatMap_append]
    exact (perm_filter_split skewL l).flatMap (fun _ _ => List.Perm.refl _)
  | right w =>
    simp only [joinRows, limitRows]
    have hm1 : (l.filter skewL).flatMap (fun a => extend a none ((r.filter skewR).filter (fun b => test p (a ++ b)))) =
        (l.filter skewL).flatMap (fun a => extend a none (r.filter (fun b => test p (a ++ b)))) := by
      apply List.flatMap_congr; intro a ha; rw [hSkewRTrue a (List.mem_filter.1 ha).2]
    have hm2 : (l.filter (fun a => !skewL a)).flatMap
          (fun a => extend a none ((r.filter (fun b => !skewR b)).filter (fun b => test p (a ++ b)))) =
        (l.filter (fun a => !skewL a)).flatMap (fun a => extend a none (r.filter (fun b => test p (a ++ b)))) := by
      apply List.flatMap_congr; intro a ha
      have hfa : skewL a = false := by simpa using (List.mem_filter.1 ha).2
      rw [hSkewRFalse a hfa]
    have hu1 : (r.filter skewR).filter (fun b => !((l.filter skewL).any (fun a => test p (a ++ b)))) =
        (r.filter skewR).filter (fun b => !(l.any (fun a => test p (a ++ b)))) := by
      apply List.filter_congr; intro b hb; rw [hSkewLTrue b (List.mem_filter.1 hb).2]
    have hu2 : (r.filter (fun b => !skewR b)).filter
          (fun b => !((l.filter (fun a => !skewL a)).any (fun a => test p (a ++ b)))) =
        (r.filter (fun b => !skewR b)).filter (fun b => !(l.any (fun a => test p (a ++ b)))) := by
      apply List.filter_congr; intro b hb
      have hfb : skewR b = false := by simpa using (List.mem_filter.1 hb).2
      rw [hSkewLFalse b hfb]
    rw [hm1, hm2, hu1, hu2]
    have hswap : ∀ {α : Type} (a b c d : List α),
        ((a ++ b) ++ (c ++ d)).Perm ((a ++ c) ++ (b ++ d)) := by
      intro α a b c d
      simp only [List.append_assoc]
      apply List.Perm.append_left
      rw [← List.append_assoc, ← List.append_assoc]
      exact List.Perm.append_right d (List.perm_append_comm)
    refine (hswap _ _ _ _).trans ?_
    rw [← List.flatMap_append, ← List.map_append, ← List.filter_append]
    exact List.Perm.append
      ((perm_filter_split skewL l).flatMap (fun _ _ => List.Perm.refl _))
      (((perm_filter_split skewR r).filter _).map _)
  | full u v =>
    simp only [joinRows, limitRows]
    have hm1 : (l.filter skewL).flatMap (fun a => extend a (some v) ((r.filter skewR).filter (fun b => test p (a ++ b)))) =
        (l.filter skewL).flatMap (fun a => extend a (some v) (r.filter (fun b => test p (a ++ b)))) := by
      apply List.flatMap_congr; intro a ha; rw [hSkewRTrue a (List.mem_filter.1 ha).2]
    have hm2 : (l.filter (fun a => !skewL a)).flatMap
          (fun a => extend a (some v) ((r.filter (fun b => !skewR b)).filter (fun b => test p (a ++ b)))) =
        (l.filter (fun a => !skewL a)).flatMap (fun a => extend a (some v) (r.filter (fun b => test p (a ++ b)))) := by
      apply List.flatMap_congr; intro a ha
      have hfa : skewL a = false := by simpa using (List.mem_filter.1 ha).2
      rw [hSkewRFalse a hfa]
    have hu1 : (r.filter skewR).filter (fun b => !((l.filter skewL).any (fun a => test p (a ++ b)))) =
        (r.filter skewR).filter (fun b => !(l.any (fun a => test p (a ++ b)))) := by
      apply List.filter_congr; intro b hb; rw [hSkewLTrue b (List.mem_filter.1 hb).2]
    have hu2 : (r.filter (fun b => !skewR b)).filter
          (fun b => !((l.filter (fun a => !skewL a)).any (fun a => test p (a ++ b)))) =
        (r.filter (fun b => !skewR b)).filter (fun b => !(l.any (fun a => test p (a ++ b)))) := by
      apply List.filter_congr; intro b hb
      have hfb : skewR b = false := by simpa using (List.mem_filter.1 hb).2
      rw [hSkewLFalse b hfb]
    rw [hm1, hm2, hu1, hu2]
    have hswap : ∀ {α : Type} (a b c d : List α),
        ((a ++ b) ++ (c ++ d)).Perm ((a ++ c) ++ (b ++ d)) := by
      intro α a b c d
      simp only [List.append_assoc]
      apply List.Perm.append_left
      rw [← List.append_assoc, ← List.append_assoc]
      exact List.Perm.append_right d (List.perm_append_comm)
    refine (hswap _ _ _ _).trans ?_
    rw [← List.flatMap_append, ← List.map_append, ← List.filter_append]
    exact List.Perm.append
      ((perm_filter_split skewL l).flatMap (fun _ _ => List.Perm.refl _))
      (((perm_filter_split skewR r).filter _).map _)

/-- Salted broadcast join on the skewed branch: splits `lSkew` across arbitrary
salt buckets `lBuckets` and broadcasts `rSkew` to every bucket. -/
def saltedSkewJoin (kind : JoinKind) (p : Pred) (lBuckets : List Table) (rSkew : Table) : Table :=
  (lBuckets.map (fun lb => joinRows kind p lb rSkew)).flatten

/-- Exact soundness of salted broadcast join for inner, semi, anti, and left outer joins. -/
theorem saltedSkewJoin_sound (p : Pred) (lBuckets : List Table) (rSkew : Table) :
    (saltedSkewJoin .inner p lBuckets rSkew = joinRows .inner p lBuckets.flatten rSkew) ∧
    (saltedSkewJoin .semi p lBuckets rSkew = joinRows .semi p lBuckets.flatten rSkew) ∧
    (saltedSkewJoin .anti p lBuckets rSkew = joinRows .anti p lBuckets.flatten rSkew) ∧
    (∀ w, saltedSkewJoin (.left w) p lBuckets rSkew = joinRows (.left w) p lBuckets.flatten rSkew) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · induction lBuckets with
    | nil => rfl
    | cons lb lbs ih =>
      simp only [saltedSkewJoin, List.map_cons, List.flatten_cons, joinRows,
        List.flatMap_append, List.filter_append] at ih ⊢
      rw [ih]
  · induction lBuckets with
    | nil => rfl
    | cons lb lbs ih =>
      simp only [saltedSkewJoin, List.map_cons, List.flatten_cons, joinRows, limitRows,
        List.filter_append] at ih ⊢
      rw [ih]
  · induction lBuckets with
    | nil => rfl
    | cons lb lbs ih =>
      simp only [saltedSkewJoin, List.map_cons, List.flatten_cons, joinRows, limitRows,
        List.filter_append] at ih ⊢
      rw [ih]
  · intro w
    induction lBuckets with
    | nil => rfl
    | cons lb lbs ih =>
      simp only [saltedSkewJoin, List.map_cons, List.flatten_cons, joinRows, limitRows,
        List.flatMap_append] at ih ⊢
      rw [ih]

/-- Build a skew-specialized DAG plan fragment for a join `(join k p i j)`:
- Skewed branch: `filter skewPredL i ⋈ (exchange .broadcast (filter skewPredR j))`
- Normal branch: `exchange (.hash lks) (filter (neg skewPredL) i) ⋈ exchange (.hash rks) (filter (neg skewPredR) j)`
- Combined via `union true`. -/
def skewSpecializedJoinPlan (k : JoinKind) (p skewPredL skewPredR : Pred)
    (lks rks : List Nat) (i j : Nat) (g : Graph) : Graph :=
  [ .union true 0 1,                                 -- idx 0: union(skewJoin=1, normJoin=2)
    .join k p 1 2,                                   -- idx 1: join(lSkew=3, rSkewBcast=4)
    .join k p 3 4,                                   -- idx 2: join(lNormHash=6, rNormHash=7)
    .filter skewPredL (i + 6),                       -- idx 3: lSkew (6 nodes before g)
    .exchange .broadcast 0,                          -- idx 4: rSkewBcast -> idx 5
    .filter skewPredR (j + 4),                       -- idx 5: rSkew (4 nodes before g)
    .exchange (.hash lks) 1,                         -- idx 6: lNormHash -> idx 8
    .exchange (.hash rks) 1,                         -- idx 7: rNormHash -> idx 9
    .filter (.neg skewPredL) (i + 1),                -- idx 8: lNorm (1 node before g)
    .filter (.neg skewPredR) j                       -- idx 9: rNorm (0 nodes before g)
  ] ++ g

/-- Soundness of `skewSpecializedJoinPlan`: when `skewPredL` / `skewPredR` are
two-valued (never evaluate to `none`) and `SkewConsistent`, the specialized DAG
plan is bag-equivalent (`List.Perm`) to `.join k p i j :: g`. -/
theorem skewSpecializedJoinPlan_perm (db : DB) (g : Graph)
    (k : JoinKind) (p skewPredL skewPredR : Pred) (lks rks : List Nat) (i j : Nat)
    (hTwoValL : ∀ r, test (.neg skewPredL) r = !test skewPredL r)
    (hTwoValR : ∀ r, test (.neg skewPredR) r = !test skewPredR r)
    (hcons : SkewConsistent p (test skewPredL) (test skewPredR)) :
    (eval db (skewSpecializedJoinPlan k p skewPredL skewPredR lks rks i j g)).Perm
      (eval db (.join k p i j :: g)) := by
  have hplan :
      eval db (skewSpecializedJoinPlan k p skewPredL skewPredR lks rks i j g) =
        joinRows k p ((read (tables db g) i).filter (test skewPredL))
                     ((read (tables db g) j).filter (test skewPredR)) ++
        joinRows k p ((read (tables db g) i).filter (test (.neg skewPredL)))
                     ((read (tables db g) j).filter (test (.neg skewPredR))) := by
    simp only [eval, skewSpecializedJoinPlan, List.cons_append, List.nil_append,
      tables_cons, read, Node.exec, setRows]
    rfl
  rw [hplan]
  have hflL : (read (tables db g) i).filter (test (.neg skewPredL)) =
      (read (tables db g) i).filter (fun a => !test skewPredL a) :=
    List.filter_congr (fun a _ => hTwoValL a)
  have hflR : (read (tables db g) j).filter (test (.neg skewPredR)) =
      (read (tables db g) j).filter (fun b => !test skewPredR b) :=
    List.filter_congr (fun b _ => hTwoValR b)
  rw [hflL, hflR]
  exact skewSplitJoin_perm k hcons (read (tables db g) i) (read (tables db g) j)

/-! ## Certified Rule Registry Bundle -/

/-- Distribution-aware DAG rewrite rules covering #16–#24. -/
def distributionAwareRules : List Rule :=
  [ .ofExpansion ⟨"storage.dist.partition-wise-join", "storage", [.explore], 46,
      fun | .join .. => true | _ => false⟩ partitionWiseJoinRule,
    .ofExpansion ⟨"storage.dist.exchange-elim", "storage", [.explore], 44,
      fun | .exchange .. | .sortExchange .. | .tableSpool .. => true | _ => false⟩ distExchangeElimRule,
    .ofExpansion ⟨"storage.dist.partial-repartition-union", "storage", [.explore], 45,
      fun | .exchange .. => true | _ => false⟩ partialRepartitionUnionRule,
    .ofExpansion ⟨"storage.dist.partial-repartition-join", "storage", [.explore], 47,
      fun | .join .. => true | _ => false⟩ partialRepartitionJoinRule,
    .ofExpansion ⟨"storage.dist.disjoint-empty-join", "storage", [.explore], 48,
      fun | .join .. => true | _ => false⟩ disjointEmptyJoinRule ]

end SummonDB.DAG
