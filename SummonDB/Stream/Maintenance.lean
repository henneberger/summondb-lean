import SummonDB.Stream.Refresh
import SummonDB.Stream.EventTime
import SummonDB.Physical.Join.EquiIndex
import SummonDB.Metadata.Iteration
import SummonDB.Metadata.Ordering.TopK
import SummonDB.Stream.Updates

namespace SummonDB.Stream
open DAG

structure Commit where
  base : Snapshot
  delivery : Delivery := .exactlyOnce
  batches : List Batch

inductive Mode where
  | append | upsert | retract
  deriving BEq, Repr

namespace Commit

def fresh (c : Commit) : List Delta :=
  let pending := c.batches.foldl (fun (s : List Nat × List Delta) b =>
    if c.delivery == .atLeastOnce && s.1.contains b.id then s
    else (b.id :: s.1, b.delta :: s.2)) ([], [])
  pending.2.reverse

def changes (c : Commit) : Delta :=
  match c.fresh with
  | [a, b] => if b == Delta.neg a then [] else Delta.filterNoopUpdates (a ++ b)
  | ds => Delta.filterNoopUpdates ds.flatten

theorem changes_eq (c : Commit) : c.changes = Delta.compact c.fresh.flatten := by
  unfold changes
  split
  · next a b he =>
      rw [he]
      split
      · next hn => rw [eq_of_beq hn]; simp [Delta.add_neg_compact]
      · simp [Delta.filterNoopUpdates]
  · rfl

def current (c : Commit) := c.base.apply c.changes

def mode (c : Commit) (keys : List Expr) : Mode :=
  if c.changes.all (·.weight > 0) then .append
  else if !keys.isEmpty && [c.base, c.current].all (fun s =>
      let ks := s.toTable.map (project keys)
      ks.eraseDups == ks && ks.all (!·.contains .null)) then .upsert
  else .retract

def sink (c : Commit) (keys : List Expr) : Table :=
  match c.mode keys with
  | .append => c.base.toTable ++ c.changes.flatMap Change.replicateRow
  | .upsert =>
    let inserts := (c.changes.filter (·.weight > 0)).map Change.row
    let touched := c.changes.map (fun x => project keys x.row)
    inserts ++ c.base.toTable.filter (fun r => !touched.contains (project keys r))
  | .retract => c.current.toTable

end Commit

structure Versions where
  rows : Table
  time : Nat
  sorted : Table
  correct : sorted = orderRows [{col := time, descending := true}] rows

def Versions.build (time : Nat) (rows : Table) : Versions :=
  ⟨rows, time, _, rfl⟩

def Versions.lookup (v : Versions) (spec : AsOf) (l : Table) : Table :=
  l.flatMap fun a =>
    let hit := v.sorted.find? fun b =>
      let ord := (Row.atCol b spec.rightTime).compare? (Row.atCol a spec.leftTime)
      ord.any (· != .gt) && test spec.condition (a ++ b)
    extend a spec.rightWidth hit.toList

theorem Versions.lookup_eq (v : Versions) (spec : AsOf) (l r : Table)
    (ht : v.time = spec.rightTime) (hr : v.rows = r) :
    v.lookup spec l = spec.run l r := by
  unfold lookup
  rw [v.correct, ht, hr]
  rfl

structure Lookup where
  rows : Table
  index : Physical.EquiIndex
  valid : index.Matches rows

def Lookup.build (cols : List Nat) (rows : Table) : Lookup :=
  ⟨rows, .build cols rows, Physical.EquiIndex.build_matches cols rows⟩

structure Maintenance where
  projection : Option Serving.JoinProjection := none
  ranking : Option Serving.RankStore := none
  rolling : Option Serving.Rolling := none
  firstBy : Option Serving.FirstBy := none
  grouped : Option Serving.DistinctGroups := none
  branches : Option Serving.BranchCounts := none
  parents : Option Serving.Parents := none
  sharedJoin : Option Serving.Materialized := none
  event : EventTime.Config := {}
  versions : Option Versions := none
  lookup : Option Lookup := none
  commit : Option Commit := none
  source : String := "items"
  keys : List Expr := []
  schema : Schema := [.number]
  batchSize : Nat := 128
  hotRows : Nat := 256
  extraShards : Nat := 4
  distinctEstimate : Nat := 0

private theorem uniqueLoop (xs old : Table) :
    xs.foldl (fun seen r => if seen.any (fun a => r == a) then seen else seen ++ [r]) old =
      List.eraseDups.loop xs old.reverse := by
  induction xs generalizing old with
  | nil => simp [List.eraseDups.loop]
  | cons a xs ih =>
    simp only [List.foldl_cons, List.eraseDups.loop]
    have he : old.reverse.elem a = old.any (fun b => a == b) := by
      apply Bool.eq_iff_iff.mpr
      simp [List.any_eq_true]
    rw [he]
    cases old.any (fun b => a == b) <;> simp only [Bool.false_eq_true, ↓reduceIte, ih,
      List.reverse_append, List.reverse_singleton, List.singleton_append]

theorem uniqueRows (xs : Table) : distinctBy (fun a b => a == b) xs = xs.eraseDups :=
  uniqueLoop xs []

private theorem keepLoop (xs seen emit : Table) :
    (xs.foldl (fun (acc : Table × Table) r =>
      if acc.1.contains r then acc else (acc.1 ++ [r], acc.2 ++ [r])) (seen, emit)).1 =
    xs.foldl (fun acc r => if acc.any (fun a => r == a) then acc else acc ++ [r]) seen := by
  induction xs generalizing seen emit with
  | nil => rfl
  | cons a xs ih =>
    have he : seen.contains a = seen.any (fun b => a == b) := by
      apply Bool.eq_iff_iff.mpr
      simp [List.any_eq_true]
    simp only [List.foldl_cons, he]
    split <;> apply ih

def unionFirst (l r : Table) := (dedupKeepFirst l.eraseDups r).1

theorem unionFirst_eq (l r : Table) : unionFirst l r = setRows false (l ++ r) := by
  unfold unionFirst dedupKeepFirst
  rw [keepLoop]
  change _ = (l ++ r).eraseDups
  rw [← uniqueRows, ← uniqueRows]
  simp [distinctBy, List.foldl_append]

def Maintenance.salt (m : Maintenance) (rows : Table) :=
  if rows.length ≥ m.hotRows then m.extraShards + 1 else 1

def rowBucket (r : Row) := (hash r).toNat

def countPartitions (n : Nat) (rows : Table) : List Table :=
  let tagged := rows.zipIdx.map fun (r, i) => Cell.num i :: r
  saltBuckets n (fun r => match r.head? with
    | some (.num i) => i.num.natAbs
    | _ => 0) tagged

theorem countPartitions_eq {n : Nat} (hn : 0 < n) (rows : Table) :
    ((countPartitions n rows).map SummonDB.count).sum = SummonDB.count rows := by
  unfold countPartitions
  rw [saltedCountStar_sound hn]
  simp [SummonDB.count]

def Maintenance.partialCount (m : Maintenance) (rows : Table) :=
  let n := m.salt rows
  let localCount := fun xs => ((countPartitions n xs).map SummonDB.count).sum
  localCount (rows.take m.batchSize) + localCount (rows.drop m.batchSize)

theorem Maintenance.partialCount_eq (m : Maintenance) (rows : Table) :
    m.partialCount rows = SummonDB.count rows := by
  have hn : 0 < m.salt rows := by unfold salt; split <;> omega
  simp only [partialCount, countPartitions_eq hn, SummonDB.count, List.length_take, List.length_drop]
  omega

def Maintenance.distinctBuckets (m : Maintenance) (rows : Table) :=
  if m.distinctEstimate ≥ m.hotRows then m.salt rows else 1

def Maintenance.distinctCount (m : Maintenance) (rows : Table) :=
  let n := m.distinctBuckets rows
  ((saltBuckets n rowBucket rows).map fun b => b.eraseDups.length).sum

theorem Maintenance.distinctCount_eq (m : Maintenance) (rows : Table) :
    m.distinctCount rows = (distinctBy (fun a b => a == b) rows).length := by
  rw [uniqueRows]
  apply saltedCountDistinct_sound
  unfold distinctBuckets salt
  split_ifs <;> omega


namespace Maintenance

def filteredCount (m : Maintenance) (p : Pred) (t : Table) :
    {x : Cell // x = (AggCall.mk .count false p []).run t} :=
  let fallback := fun (_ : Unit) =>
    (⟨.num (m.partialCount (t.filter (test p))), by rw [partialCount_eq]; rfl⟩ :
      {x : Cell // x = (AggCall.mk .count false p []).run t})
  if let some hit := m.branches.bind (fun s => s.result p t) then hit else
  if let some c := m.commit then
    if hd : c.changes.applicableBool c.base then
      if ht : c.current.toTable = t then
        ⟨.num (Serving.CountVM.applyBatch (Serving.CountVM.compile p)
            (Delta.aggCount p c.base.entries) c.changes : ℚ), by
          rw [Serving.CountVM.applyBatch_eq]
          subst t
          have he := Snapshot.aggCount_incremental_sound p ((Snapshot.applicableBool_iff _ _).mp hd)
          exact congrArg (fun x : Option ℚ => (x.map Cell.num).getD .null) he⟩
      else fallback ()
    else fallback ()
  else fallback ()

private def values (e : Expr) (rows : Table) : Table :=
  (present e rows).map fun r => [e.eval r]

private theorem values_fold (e : Expr) (rows acc : Table) :
    values e (rows.foldl (fun seen r =>
        if seen.any (fun a => e.eval r == e.eval a) then seen else seen ++ [r]) acc) =
    (values e rows).foldl (fun seen r =>
        if seen.any (fun a => r == a) then seen else seen ++ [r]) (values e acc) := by
  induction rows generalizing acc with
  | nil => simp [values, present]
  | cons a rows ih =>
    rw [List.foldl_cons, ih]
    by_cases h : e.eval a = .null
    · simp only [values, present, List.filter_cons, h, bne_self_eq_false, Bool.false_eq_true,
        ↓reduceIte]
      split
      · rfl
      · simp [h]
    · have he : (values e acc).any (fun b => [e.eval a] == b) =
          acc.any (fun b => e.eval a == e.eval b) := by
        apply Bool.eq_iff_iff.mpr
        simp [values, present, List.any_eq_true]
        constructor
        · rintro ⟨b, hb, _, eq⟩
          exact ⟨b, hb, eq⟩
        · rintro ⟨b, hb, eq⟩
          exact ⟨b, hb, eq ▸ h, eq⟩
      rw [show values e (a :: rows) = [e.eval a] :: values e rows by simp [values, present, h],
        List.foldl_cons, he]
      split
      · rfl
      · simp [values, present, h]

theorem countValues (m : Maintenance) (e : Expr) (rows : Table) :
    m.distinctCount (values e rows) =
      (present e (distinctBy (fun a b => e.eval a == e.eval b) rows)).length := by
  have he : values e (distinctBy (fun a b => e.eval a == e.eval b) rows) =
      distinctBy (fun a b => a == b) (values e rows) := values_fold e rows []
  rw [distinctCount_eq, ← he]
  simp [values]

def call (m : Maintenance) (t : Table) (a : AggCall) : {x : Cell // x = a.run t} :=
  match a with
  | ⟨.count, false, p, []⟩ => m.filteredCount p t
  | ⟨.countExpr e, true, p, []⟩ =>
    ⟨.num (m.distinctCount (values e (t.filter (test p)))), by rw [countValues]; rfl⟩
  | ⟨.min e, false, p, []⟩ =>
    let rows := t.filter (test p)
    let old := rows.take m.batchSize
    let batch := rows.drop m.batchSize
    ⟨((appendOnlyMinStep ((Aggregate.min e).eval old) e batch).map Cell.num).getD .null, by
      rw [appendOnlyMinStep_sound, show old ++ batch = rows from List.take_append_drop ..]
      rfl⟩
  | a => ⟨a.run t, rfl⟩

def groupKeys (m : Maintenance) (rows : Table) :=
  unionFirst (rows.take m.batchSize) (rows.drop m.batchSize)

theorem groupKeys_eq (m : Maintenance) (rows : Table) :
    m.groupKeys rows = rows.eraseDups := by
  rw [groupKeys, unionFirst_eq, List.take_append_drop]
  rfl

def aggregate (m : Maintenance) (spec : Grouping) (t : Table) : Table :=
  let sets := spec.sets.getD [List.range spec.keys.length]
  sets.flatMap fun indices =>
    let key := fun r => (project spec.keys r).zipIdx.map fun (x,i) =>
      if indices.contains i then x else Cell.null
    let groups := if indices.isEmpty then [List.replicate spec.keys.length Cell.null]
                  else m.groupKeys (t.map key)
    groups.map fun k =>
      let group := t.filter fun r => key r == k
      k ++ spec.calls.map (fun a => (m.call group a).val)

theorem aggregate_eq (m : Maintenance) (spec : Grouping) (t : Table) :
    m.aggregate spec t = spec.run t := by
  simp only [aggregate, groupKeys_eq, Grouping.run, fun t a => (m.call t a).property]

def anti (c : Commit) (p : Pred) (l : Table) :=
  l.filter fun a => Snapshot.matchCount p a c.base + Snapshot.deltaMatchCount p a c.changes == 0

theorem anti_eq (c : Commit) (p : Pred) (l : Table) (hv : c.current.Valid) :
    anti c p l = joinRows .anti p l c.current.toTable := by
  apply List.filter_congr
  intro a _
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq, ← Snapshot.matchCount_apply]
  exact Snapshot.matchCount_eq_zero_iff p a hv

def asyncProbe (x : Lookup) (spec : Physical.EquiJoinSpec) (l : Table) (k : Nat) : Table :=
  let first := Task.spawn fun _ => x.index.probeInner spec (l.take k)
  let rest := x.index.probeInner spec (l.drop k)
  first.get ++ rest

theorem asyncProbe_eq (x : Lookup) (spec : Physical.EquiJoinSpec) (l : Table) (k : Nat) :
    asyncProbe x spec l k = x.index.probeInner spec l := by
  unfold asyncProbe Task.spawn Physical.EquiIndex.probeInner Physical.HashIndex.probeInner
  simp only [← List.flatMap_append, List.take_append_drop]

def probe (m : Maintenance) (p : Pred) (l r : Table) :
    Option {out : Table // out = joinRows .inner p l r} := do
  let x ← m.lookup
  let spec := Physical.extractEquiSpec m.schema.length p
  guard (!spec.rightCols.isEmpty)
  if hc : x.index.cols = spec.rightCols then
    if hr : x.rows = r then
      if hl : l.all m.schema.accepts then
        some ⟨asyncProbe x spec l m.batchSize, (asyncProbe_eq ..).trans (x.index.probeInner_extract_eq_joinRows
          m.schema.length p l r hc (hr ▸ x.valid) (Physical.schema_accepts_length _ _ hl))⟩
      else none
    else none
  else none

def offer (m : Maintenance) (db : DB) (get : Nat → Table) (n : Node) :
    Option {out : Table // out = n.exec db get} :=
  match n with
  | .scan name => do
    let c ← m.commit
    guard (name == m.source && c.changes.applicableBool c.base)
    if h : c.sink m.keys = db name then some ⟨_, h⟩ else none
  | .project es i => m.projection.bind (fun s => s.serve es (get i))
  | .filter p i =>
    (m.firstBy.bind (fun s => s.select p (get i))) <|>
      (m.rolling.bind (fun s => s.select p (get i))) <|>
      (m.parents.bind (fun s => s.select p (get i))) <|>
      (m.event.source.bind (fun s => s.select p (get i)))
  | .calc p es i => do
    let c ← m.commit
    if h : c.current.toTable = get i then
      some ⟨Serving.calcChanges p es c.current.entries, by
        rw [Serving.calcChanges_eq]
        change (c.current.toTable.filter (test p)).map (project es) = _
        rw [h] <;> rfl⟩
    else none
  | .correlate kind p none i j => do
    let s ← m.parents
    s.correlated kind p (get i) (get j)
  | .join .semi p i j => do
    let s ← m.parents
    s.correlated .semi p (get i) (get j)
  | .sort keys 0 none i => do
    let watermark ← m.event.watermark
    if h : keys = EventTime.timeKeys then
      let result ← EventTime.emit watermark (get i)
      some ⟨result.val, by rw [result.property, h]; rfl⟩
    else none
  | .sort (k :: ks) skip (some len) i =>
    if let some hit := m.ranking.bind (fun s => s.serve (k :: ks) skip len (get i))
      then some hit else
    if hs : m.schema.sortable (k :: ks) then
      if ha : (get i).all m.schema.accepts then
        some ⟨topKSlice (k :: ks) skip len (get i),
          topKSlice_eq_sort_slice (List.cons_ne_nil k ks) _ _ _
            (keysComparable_of_sortable_accepts _ _ _ hs ha)⟩
      else none
    else none
  | .aggregate spec i =>
    if let some hit := m.grouped.bind (fun s => s.serve spec (get i)) then some hit else
    if let some hit := m.event.aggregate spec (get i) then some hit else
    some ⟨m.aggregate spec (get i), m.aggregate_eq spec (get i)⟩
  | .union false i j =>
    if h : (get i ++ get j).Nodup then
      some ⟨get i ++ get j, (eraseDups_eq_self_of_nodup h).symm⟩
    else some ⟨unionFirst (get i) (get j), unionFirst_eq ..⟩
  | .asofJoin spec i j => do
    let v ← m.versions
    if h : v.time = spec.rightTime ∧ v.rows = get j then
      some ⟨v.lookup spec (get i), v.lookup_eq spec _ _ h.1 h.2⟩
    else none
  | .join .inner p i j =>
    if let some hit := m.sharedJoin.bind (fun s => s.serve p (get i) (get j)) then some hit else
    if let some hit := m.parents.bind (fun s => s.fk p (get i) (get j)) then some hit else
    if let some hit := Serving.indexedRewrite m.schema p (get i) (get j) then some hit else
    if let some hit := m.event.frontier.bind (fun w => EventTime.interval w p (get i) (get j))
      then some hit else
    if let some hit := m.probe p (get i) (get j) then some hit else
    let b := m.salt (get i)
    some ⟨saltedReplicatedJoin b rowBucket p (get i) (get j),
      saltedReplicatedJoin_eq (by unfold b salt; split <;> omega) ..⟩
  | .join .anti p i j => do
    let c ← m.commit
    if hv : c.current.validBool then
      if hr : c.current.toTable = get j then
        some ⟨anti c p (get i), by
          rw [anti_eq c p _ ((Snapshot.validBool_iff_valid _).mp hv), hr]; rfl⟩
      else none
    else none
  | _ => none

end Maintenance
end SummonDB.Stream
