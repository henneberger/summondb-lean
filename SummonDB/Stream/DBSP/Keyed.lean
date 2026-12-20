import SummonDB.Stream.DBSP.Groups
import SummonDB.Stream.DBSP.Index

namespace SummonDB.Stream.DBSP
open Arrangement

def groupKeys (spec : Grouping) (indices : List Nat) : List Expr :=
  spec.keys.zipIdx.map fun (e,i) => if indices.contains i then e else .lit .null

def groupSets (spec : Grouping) := spec.sets.getD [List.range spec.keys.length]

private theorem masked (spec : Grouping) (indices : List Nat) (r : Row) :
    (project spec.keys r).zipIdx.map (fun (x,i) => if indices.contains i then x else Cell.null) =
      project (groupKeys spec indices) r := by
  simp only [project, groupKeys, List.zipIdx_map, List.map_map]
  apply List.map_congr_left
  rintro ⟨e,i⟩ _
  by_cases h : i ∈ indices <;> simp [Function.comp_def, h, Expr.eval]

private def groupRows (keys : List Expr) (t : Table) (k : Row) :=
  t.filter fun r => project keys r == k

private def readGroup {s : Snapshot} (idx : List (Index s)) (keys : List Expr) (k : Row) :=
  (Snapshot.mk (Delta.compact (bucket idx keys k))).toTable

private theorem bucket_fits {s : Snapshot} {t : Table} (hs : Fits s t)
    (idx : List (Index s)) (keys : List Expr) (k : Row) :
    Fits (Snapshot.empty.apply (bucket idx keys k)) (groupRows keys t k) := by
  intro x
  rw [Snapshot.weight_apply, Snapshot.weight_empty, zero_add, bucket_eq idx keys k x,
    lookup_weight, hs, groupRows, Snapshot.count_filter_eq]
  simp

private theorem readGroup_perm {s : Snapshot} {t : Table} (hs : Fits s t)
    (idx : List (Index s)) (keys : List Expr) (k : Row) :
    (readGroup idx keys k).Perm (groupRows keys t k) := by
  have hb := bucket_fits hs idx keys k
  have hv : (Snapshot.empty.apply (bucket idx keys k)).Valid :=
    ⟨Delta.canonical_compact _, fun x => by rw [hb]; simp⟩
  rw [Snapshot.perm_iff_count_row]
  exact fun x => Int.ofNat_inj.mp ((Snapshot.count_toTable hv x).trans (hb x))

def cells {s : Snapshot} (idx : List (Index s)) (keys : List Expr) (k : Row)
    (calls : List AggCall) : Row :=
  let rows := Thunk.mk fun _ => readGroup idx keys k
  calls.map fun a => if supports a then
    ((finish a.fn (total idx keys k a)).map Cell.num).getD .null
    else a.run rows.get

private theorem cells_eq {s : Snapshot} {t : Table} (hs : Fits s t)
    (idx : List (Index s)) (keys : List Expr) (k : Row) (calls : List AggCall) :
    cells idx keys k calls = calls.map (fun a => a.run (groupRows keys t k)) := by
  apply List.map_congr_left
  intro a _
  split
  · rename_i h
    rw [total_eq]
    exact measure_sound (bucket_fits hs idx keys k) a h
  · exact a.run_bag_congr (readGroup_perm hs idx keys k)

private def renderKey (calls : List AggCall) (global : Bool) (k : Row) (rows : Table) : Table :=
  if global || !rows.isEmpty then [k ++ calls.map (fun a => a.run rows)] else []

private theorem render_perm {a b : Table} (h : a.Perm b) (calls : List AggCall)
    (global : Bool) (k : Row) : renderKey calls global k a = renderKey calls global k b := by
  have he : (fun c : AggCall => c.run a) = (fun c => c.run b) :=
    funext fun c => c.run_bag_congr h
  rw [renderKey, renderKey, h.isEmpty_eq, he]

def touched (spec : Grouping) (indices : List Nat) (d : Delta) : List Row :=
  if indices.isEmpty then [List.replicate spec.keys.length Cell.null]
  else (d.map fun c => project (groupKeys spec indices) c.row).eraseDups

def changedGroups {s : Snapshot} (idx : List (Index s)) (spec : Grouping)
    (indices : List Nat) (d : Delta) : Table :=
  let keys := groupKeys spec indices
  (touched spec indices d).flatMap fun k =>
    if indices.isEmpty || (total idx keys k rowCount).1 != 0 then
      [k ++ cells idx keys k spec.calls] else []

/-- Only ordered reads need the order of first occurrences. The aggregate values
    come from the same maintained buckets used for signed output. -/
def orderedGroups {s : Snapshot} (idx : List (Index s)) (spec : Grouping) (t : Table) :=
  (groupSets spec).flatMap fun is =>
    let keys := groupKeys spec is
    let groups := if is.isEmpty then [List.replicate spec.keys.length Cell.null]
                  else (t.map (project keys)).eraseDups
    groups.map fun k => k ++ cells idx keys k spec.calls

def groupDelta {s u : Snapshot} (prior : List (Index s)) (current : List (Index u))
    (spec : Grouping) (d : Delta) : Delta :=
  let rows := fun (v : Snapshot) (idx : List (Index v)) =>
    (groupSets spec).flatMap fun is => changedGroups idx spec is d
  Delta.diffTable (rows s prior) (rows u current)

private def part (spec : Grouping) (indices : List Nat) (t : Table) :=
  let keys := groupKeys spec indices
  let groups := if indices.isEmpty then [List.replicate spec.keys.length Cell.null]
                else (t.map (project keys)).eraseDups
  groups.map fun k => k ++ spec.calls.map fun c => c.run (groupRows keys t k)

private theorem parts (spec : Grouping) (t : Table) :
    spec.run t = (groupSets spec).flatMap (fun is => part spec is t) := by
  simp only [Grouping.run, groupSets, part, masked, groupRows]

theorem orderedGroups_eq {s : Snapshot} {t : Table} (hs : Fits s t)
    (idx : List (Index s)) (spec : Grouping) : orderedGroups idx spec t = spec.run t := by
  simp only [parts, orderedGroups, part, cells_eq hs]

private theorem changed_eq {s : Snapshot} {t : Table} (hs : Fits s t) (idx : List (Index s))
    (spec : Grouping) (is : List Nat) (d : Delta) :
    changedGroups idx spec is d = (touched spec is d).flatMap fun k =>
      renderKey spec.calls is.isEmpty k (groupRows (groupKeys spec is) t k) := by
  apply List.flatMap_congr
  intro k _
  simp only [total_eq, measure_size (bucket_fits hs idx _ k), cells_eq hs, renderKey]
  cases groupRows (groupKeys spec is) t k <;> simp
  omega

private theorem partition (domain ks : Table) (hd : domain.Nodup) (hk : ks.Nodup)
    (sub : ∀ k ∈ ks, k ∈ domain) (f : Row → Table) (x : Row) :
    (domain.flatMap f).count x = (ks.flatMap f).count x +
      ((domain.filter fun k => !ks.contains k).flatMap f).count x := by
  have hp : (domain.filter ks.contains).Perm ks := by
    apply (List.perm_ext_iff_of_nodup (hd.filter _) hk).mpr
    intro k
    simp only [List.mem_filter, List.contains_iff_mem]
    exact ⟨And.right, fun h => ⟨sub k h, h⟩⟩
  rw [← Snapshot.perm_iff_count_row.mp ((List.filter_append_perm ks.contains domain).flatMap_right f) x,
    List.flatMap_append, List.count_append, Snapshot.perm_iff_count_row.mp (hp.flatMap_right f) x]

private theorem present (keys : List Expr) (t : Table) (k : Row) :
    groupRows keys t k = [] ↔ k ∉ t.map (project keys) := by
  simp [groupRows, List.filter_eq_nil_iff]

private def one (spec : Grouping) (is : List Nat) (t : Table) (k : Row) :=
  renderKey spec.calls false k (groupRows (groupKeys spec is) t k)

private theorem domain_count (spec : Grouping) (is : List Nat) (hn : is.isEmpty = false)
    (t domain : Table) (hd : domain.Nodup)
    (sub : ∀ k ∈ t.map (project (groupKeys spec is)), k ∈ domain) (x : Row) :
    (domain.flatMap (one spec is t)).count x = (part spec is t).count x := by
  let ks := (t.map (project (groupKeys spec is))).eraseDups
  have hs : ∀ k ∈ ks, k ∈ domain := fun k h => sub k (SetEq.mem_eraseDups.mp h)
  rw [partition domain ks hd (SetEq.nodup_eraseDups _) hs]
  have hz : ((domain.filter fun k => !ks.contains k).flatMap (one spec is t)) = [] := by
    rw [List.flatMap_eq_nil_iff]
    intro k hk
    have hm : k ∉ ks := by simpa using (List.mem_filter.mp hk).2
    have he := (present _ _ _).mpr (fun h => hm (SetEq.mem_eraseDups.mpr h))
    simp [one, renderKey, he]
  rw [hz, List.count_nil, Nat.add_zero]
  unfold part
  simp only [hn, Bool.false_eq_true, ↓reduceIte]
  rw [List.map_eq_flatMap]
  congr 1
  apply List.flatMap_congr
  intro k hk
  have he := mt (present (groupKeys spec is) t k).mp
    (not_not.mpr (SetEq.mem_eraseDups.mp hk))
  simp [one, renderKey, he]

private theorem unchanged {a b : Table} {d : Delta}
    (h : Delta.Equiv d (Delta.diffTable a b)) (spec : Grouping) (is : List Nat)
    (hn : is.isEmpty = false) (k : Row) (hk : k ∉ touched spec is d) :
    one spec is a k = one spec is b k := by
  apply render_perm
  rw [Snapshot.perm_iff_count_row]
  intro x
  apply Int.ofNat_inj.mp
  unfold groupRows
  rw [Snapshot.count_filter_eq, Snapshot.count_filter_eq]
  split
  · rename_i hx
    have hz : Delta.weight d x = 0 := by
      apply Delta.weight_eq_zero_of_not_mem
      rintro hm
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hm
      apply hk
      simp only [touched, hn, Bool.false_eq_true, ↓reduceIte, SetEq.mem_eraseDups]
      exact List.mem_map.mpr ⟨c, hc, eq_of_beq hx⟩
    rw [h x, Delta.weight_diffTable] at hz
    omega
  · rfl

private theorem part_change {s u : Snapshot} {a b : Table} {d : Delta}
    (ha : Fits s a) (hb : Fits u b) (h : Delta.Equiv d (Delta.diffTable a b))
    (prior : List (Index s)) (current : List (Index u)) (spec : Grouping) (is : List Nat) (x : Row) :
    ((changedGroups current spec is d).count x : Int) - (changedGroups prior spec is d).count x =
    ((part spec is b).count x : Int) - (part spec is a).count x := by
  rw [changed_eq ha, changed_eq hb]
  cases hn : is.isEmpty with
  | true => simp [touched, hn, renderKey, part]
  | false =>
    let keys := groupKeys spec is
    let ks := touched spec is d
    let domain := (ks ++ a.map (project keys) ++ b.map (project keys)).eraseDups
    have hd : domain.Nodup := SetEq.nodup_eraseDups _
    have hk : ks.Nodup := by simp only [ks, touched, hn, Bool.false_eq_true, ↓reduceIte]; exact SetEq.nodup_eraseDups _
    have sub : ∀ k ∈ ks, k ∈ domain := by intro k hm; simp [domain, SetEq.mem_eraseDups, hm]
    have aux (t : Table) (ht : ∀ k ∈ t.map (project keys), k ∈ domain) :=
      (domain_count spec is hn t domain hd ht x).symm.trans (partition domain ks hd hk sub _ x)
    have he : ((domain.filter fun k => !ks.contains k).flatMap (one spec is a)) =
        ((domain.filter fun k => !ks.contains k).flatMap (one spec is b)) := by
      apply List.flatMap_congr
      intro k hm
      exact unchanged h spec is hn k (by simpa using (List.mem_filter.mp hm).2)
    rw [aux a (by intro k hm; simp [domain, SetEq.mem_eraseDups, hm]),
        aux b (by intro k hm; simp [domain, SetEq.mem_eraseDups, hm]), he]
    change ((ks.flatMap (one spec is b)).count x : Int) - (ks.flatMap (one spec is a)).count x = _
    omega

theorem groupDelta_sound {s u : Snapshot} {a b : Table} {d : Delta}
    (ha : Fits s a) (hb : Fits u b) (h : Delta.Equiv d (Delta.diffTable a b))
    (prior : List (Index s)) (current : List (Index u)) (spec : Grouping) :
    Delta.Equiv (groupDelta prior current spec d) (Delta.diffTable (spec.run a) (spec.run b)) := by
  intro x
  rw [groupDelta, Delta.weight_diffTable, parts, parts, Delta.weight_diffTable]
  dsimp only
  induction groupSets spec with
  | nil => rfl
  | cons is sets ih =>
    simp only [List.flatMap_cons, List.count_append, Int.natCast_add]
    have := part_change ha hb h prior current spec is x
    omega

end SummonDB.Stream.DBSP
