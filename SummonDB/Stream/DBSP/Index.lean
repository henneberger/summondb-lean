import SummonDB.Stream.DBSP.Totals
import SummonDB.Physical.Join.Adaptive

namespace SummonDB.Stream.Arrangement

/-- A materialized key map refining the existing arrangement lookup. -/
structure Index (s : Snapshot) where
  keys : List Expr
  buckets : Buckets
  correct : ∀ k, Delta.Equiv (buckets.getD k []) ((init keys s).lookupSnapshot k).entries
  summaries : List (Summary keys buckets)

theorem fill_weight (keys : List Expr) (m : Buckets) (d : Delta) (k x : Row) :
    Delta.weight ((fill keys m d).getD k []) x =
      (if project keys x = k then Delta.weight d x else 0) + Delta.weight (m.getD k []) x := by
  induction d with
  | nil => simp [fill]
  | cons c d ih =>
    rw [fill, get_store, Delta.weight_cons]
    by_cases hc : c.row = x
    · subst x
      by_cases he : project keys c.row = k
      · subst k
        simp [Delta.weight_addEntry, ih, add_assoc]
      · simp [he, ih]
    · split
      · rename_i h
        rw [show project keys c.row = k from eq_of_beq h, Delta.weight_addEntry, ih]
        simp [hc]
      · rw [ih]; simp [hc]

theorem lookup_weight (keys : List Expr) (s : Snapshot) (k x : Row) :
    Delta.weight ((init keys s).lookupSnapshot k).entries x =
      if project keys x = k then s.weight x else 0 := by
  simp only [lookupSnapshot, init, Snapshot.weight]
  induction s.entries with
  | nil => simp
  | cons c cs ih =>
    rw [List.filter_cons, Delta.weight_cons]
    by_cases h : c.row = x
    · subst x
      split <;> simp_all
    · split <;> simp [Delta.weight_cons, h, ih]

def build (keys : List Expr) (s : Snapshot) (calls : List AggCall := []) : Index s :=
  ⟨keys, fill keys ∅ s.entries, fun k x => by
    rw [fill_weight, lookup_weight]; simp [Snapshot.weight],
    calls.map fun a => (Summary.empty keys a).update s.entries⟩

def Index.update {s : Snapshot} (d : Delta) (idx : Index s) :
    Index ((init idx.keys s).apply d).state :=
  ⟨idx.keys, fill idx.keys idx.buckets d, fun k x => by
    rw [fill_weight, idx.correct k x, lookup_weight, lookup_weight]
    simp only [apply, init, Snapshot.weight_apply]
    split <;> omega, idx.summaries.map (Summary.update d)⟩

def bucket {s : Snapshot} (indexes : List (Index s)) (keys : List Expr) (k : Row) : Delta :=
  match indexes.find? (fun idx => idx.keys == keys) with
  | some idx => idx.buckets.getD k []
  | none => ((init keys s).lookupSnapshot k).entries

theorem bucket_eq {s : Snapshot} (indexes : List (Index s)) (keys : List Expr) (k : Row) :
    Delta.Equiv (bucket indexes keys k) ((init keys s).lookupSnapshot k).entries := by
  unfold bucket
  split
  · rename_i idx h
    have found := List.find?_some h
    have he : idx.keys = keys := eq_of_beq found
    subst keys
    exact idx.correct k
  · exact Delta.Equiv.refl _

def total {s : Snapshot} (indexes : List (Index s)) (keys : List Expr) (k : Row)
    (a : AggCall) : Int × ℚ :=
  match indexes.find? (fun idx => idx.keys == keys) with
  | some idx => match idx.summaries.find? (fun v => v.call == a) with
    | some v => v.totals.getD k (0,0)
    | none => measure a (idx.buckets.getD k [])
  | none => measure a ((init keys s).lookupSnapshot k).entries

theorem total_eq {s : Snapshot} (indexes : List (Index s)) (keys : List Expr) (k : Row)
    (a : AggCall) : total indexes keys k a = measure a (bucket indexes keys k) := by
  unfold total bucket
  split
  · split
    · rename_i v hv
      have he := List.find?_some hv
      rw [v.exactAt, show v.call = a from eq_of_beq he]
    · rfl
  · rfl

end SummonDB.Stream.Arrangement

namespace SummonDB.Stream.DBSP
open Physical Arrangement

def leftKey (s : EquiJoinSpec) := s.leftCols.map Expr.col
def rightKey (s : EquiJoinSpec) := s.rightCols.map Expr.col

private theorem projected (cs : List Nat) (r k : Row) (h : extractKey? cs r = some k) :
    project (cs.map Expr.col) r = k := by
  induction cs generalizing k with
  | nil => exact (Option.some.inj h)
  | cons i cs ih =>
    unfold extractKey? at h
    rw [List.mapM_cons] at h
    dsimp only at h
    split at h
    · contradiction
    · cases he : extractKey? cs r with
      | none => unfold extractKey? at he; rw [he] at h; contradiction
      | some t =>
        have eq := he
        unfold extractKey? at eq
        rw [eq] at h
        change some (Row.atCol r i :: t) = some k at h
        rw [← Option.some.inj h, ← ih t he]
        rfl

private theorem matchKey (p : Pred) (w : Nat) (a b : Row) (hw : a.length = w)
    (hit : test p (a ++ b)) :
    project (leftKey (extractEquiSpec w p)) a = project (rightKey (extractEquiSpec w p)) b := by
  obtain ⟨k, hl, hr⟩ := Adaptive.matchingKeys w p a b hw hit
  exact (projected _ _ k hl).trans (projected _ _ k hr).symm

def probeRight (p : Pred) {s : Snapshot} (idx : List (Index s)) (a : Change) :=
  let spec := extractEquiSpec a.row.length p
  if spec.eligible then
    Delta.join p [a] (bucket idx (rightKey spec) (project (leftKey spec) a.row))
  else Delta.join p [a] s.entries

theorem probeRight_eq (p : Pred) {s : Snapshot} (idx : List (Index s)) (a : Change) :
    Delta.Equiv (probeRight p idx a) (Delta.join p [a] s.entries) := by
  unfold probeRight
  dsimp only
  split
  · apply Delta.Equiv.trans (Delta.join_congr_equiv p (Delta.Equiv.refl _) (bucket_eq _ _ _))
    suffices h : Delta.join p [a] ((init (rightKey (extractEquiSpec a.row.length p)) s).lookupSnapshot
        (project (leftKey (extractEquiSpec a.row.length p)) a.row)).entries =
        Delta.join p [a] s.entries by rw [h]; exact Delta.Equiv.refl _
    simp only [Delta.join, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      lookupSnapshot, Arrangement.init, List.filterMap_filter]
    apply List.filterMap_congr
    intro b _
    by_cases hit : test p (a.row ++ b.row)
    · simp [matchKey p _ _ _ rfl hit]
    · simp [hit]
  · exact Delta.Equiv.refl _

def probeLeft (p : Pred) {s : Snapshot} (idx : List (Index s)) (w : Nat) (b : Change) :=
  let spec := extractEquiSpec w p
  Delta.join p (bucket idx (leftKey spec) (project (rightKey spec) b.row)) [b]

theorem probeLeft_eq (p : Pred) {s : Snapshot} (idx : List (Index s)) (w : Nat) (b : Change)
    (hw : ∀ a ∈ s.entries, a.row.length = w) :
    Delta.Equiv (probeLeft p idx w b) (Delta.join p s.entries [b]) := by
  unfold probeLeft
  dsimp only
  apply Delta.Equiv.trans (Delta.join_congr_equiv p (bucket_eq _ _ _) (Delta.Equiv.refl _))
  suffices h : ∀ ds : Delta, (∀ a ∈ ds, a.row.length = w) →
      Delta.join p (ds.filter fun a => project (leftKey (extractEquiSpec w p)) a.row ==
        project (rightKey (extractEquiSpec w p)) b.row) [b] = Delta.join p ds [b] by
    simp only [lookupSnapshot, Arrangement.init, h s.entries hw]
    exact Delta.Equiv.refl _
  intro ds ha
  induction ds with
  | nil => rfl
  | cons a ds ih =>
    specialize ih (fun x hx => ha x (by simp [hx]))
    unfold Delta.join at *
    rw [List.filter_cons, List.flatMap_cons]
    split
    · rw [List.flatMap_cons, ih]
    · rename_i miss
      have hn : ¬ test p (a.row ++ b.row) := fun hit =>
        miss (beq_iff_eq.mpr (matchKey p w _ _ (ha a (by simp)) hit))
      simp [hn, ih]

def indexedJoin (p : Pred) {l r : Snapshot} (il : List (Index l)) (ir : List (Index r))
    (dl dr : Delta) : Delta :=
  let w := (l.entries.head?.map (·.row.length)).getD 0
  let second := if dr.isEmpty then [] else if (extractEquiSpec w p).eligible &&
      l.entries.all (fun a => a.row.length == w) then dr.flatMap (probeLeft p il w)
    else Delta.join p l.entries dr
  dl.flatMap (probeRight p ir) ++ second ++ Delta.join p dl dr

theorem indexedJoin_eq (p : Pred) {l r : Snapshot} (il : List (Index l)) (ir : List (Index r))
    (dl dr : Delta) : Delta.Equiv (indexedJoin p il ir dl dr) (Delta.joinDelta p l r dl dr) := by
  intro x
  have first : Delta.weight (dl.flatMap (probeRight p ir)) x = Delta.weight (Delta.join p dl r.entries) x := by
    induction dl with
    | nil => rfl
    | cons a ds ih =>
      rw [List.flatMap_cons, Delta.weight_append, probeRight_eq p ir a x, ih,
        ← Delta.weight_append, ← Delta.join_add_left_equiv p [a] ds r.entries x]
      rfl
  simp only [indexedJoin, Delta.joinDelta, Delta.weight_append, first]
  have hnil (t : Delta) : Delta.join p t [] = [] := by
    unfold Delta.join
    induction t with
    | nil => rfl
    | cons c cs ih => rw [List.flatMap_cons, ih]; rfl
  split
  · rename_i h
    simp only [List.isEmpty_iff] at h
    simp [h, hnil]
  rename_i ne
  clear ne
  split
  · rename_i h
    have hw := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2
    clear h
    induction dr with
    | nil => simp [hnil]
    | cons b ds ih =>
      simp only [List.flatMap_cons, Delta.weight_append,
        probeLeft_eq p il _ b (fun a ha => eq_of_beq (hw a ha)) x]
      have he := Delta.join_add_right_equiv p l.entries [b] ds x
      rw [Delta.weight_append] at he
      simp only [List.singleton_append] at he
      rw [he]
      omega
  · rfl

end SummonDB.Stream.DBSP
