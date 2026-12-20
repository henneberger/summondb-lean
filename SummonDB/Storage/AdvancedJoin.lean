import SummonDB.Physical.Join.Kinds
import SummonDB.Physical.Join.FirstMatch
import SummonDB.Storage.AdvancedIndex
import SummonDB.Semantics.Observation

namespace SummonDB.Storage.AdvancedJoin
open Physical

def suspend (p : Row → Bool) : Nat → Table → Table
  | 0, _ => []
  | _, [] => []
  | n+1, x :: xs =>
    if p x then x :: suspend p n xs else suspend p (n+1) xs


theorem suspend_eq (p : Row → Bool) (n : Nat) (rows : Table) :
    suspend p n rows = (rows.filter p).take n := by
  induction rows generalizing n with
  | nil => cases n <;> rfl
  | cons x xs ih =>
    cases n with
    | zero => rfl
    | succ n =>
      rw [suspend, List.filter_cons]
      split <;> simp [ih]

def limited (p : Pred) (fetch : Nat) (l r : Table) : Table :=
  l.flatMap fun a => (suspend (fun b => test p (a ++ b)) fetch r).map (a ++ ·)

theorem limited_eq (p : Pred) (fetch : Nat) (l r : Table) :
    limited p fetch l r = joinRows .inner p l r (some fetch) := by
  simp only [limited, suspend_eq, joinRows, limitRows, extend]

def marker (p : Pred) (a : Row) (r : Table) : Bool :=
  match p with
  | .or x y =>
    r.any (fun b => test x (a ++ b)) || r.any (fun b => test y (a ++ b))
  | other => r.any (fun b => test other (a ++ b))

private theorem orTest (x y : Pred) (row : Row) :
    test (.or x y) row = (test x row || test y row) := by
  simp only [test, Pred.eval]
  rcases x.eval row with _ | (_ | _) <;> rcases y.eval row with _ | (_ | _) <;> decide

theorem marker_eq (p : Pred) (a : Row) (r : Table) :
    marker p a r = r.any (fun b => test p (a ++ b)) := by
  cases p <;> try rfl
  induction r with
  | nil => rfl
  | cons x xs ih =>
    simp only [marker, List.any_cons, orTest] at ih ⊢
    rw [← ih]
    simp only [Bool.or_assoc, Bool.or_left_comm, Bool.or_comm]

private def marked (f : Row → Bool) (l : Table) : Table :=
  let flags := l.map (fun a => (a, f a))
  flags.filterMap (fun x => if x.2 then some x.1 else none)

private theorem marked_eq (f : Row → Bool) (l : Table) : marked f l = l.filter f := by
  induction l with
  | nil => rfl
  | cons a xs ih =>
    unfold marked at ih ⊢
    cases h : f a <;> simp only [List.map_cons, List.filterMap_cons, List.filter_cons, h,
      Bool.false_eq_true, ↓reduceIte, ih]

def weed (p : Pred) (l r : Table) :=
  let unique := r.eraseDups
  marked (fun a => marker p a unique) l

theorem weed_eq (p : Pred) (l r : Table) :
    weed p l r = joinRows .semi p l r (some 1) := by
  rw [← firstMatch_correct]
  unfold weed
  rw [marked_eq]
  apply List.filter_congr
  intro a _
  rw [marker_eq]
  apply Bool.eq_iff_iff.mpr
  simp [List.any_eq_true, SetEq.mem_eraseDups]

def constant (p : Pred) (l : Table) (b : Row) :=
  l.filterMap (fun a => if test p (a ++ b) then some (a ++ b) else none)

theorem constant_eq (p : Pred) (l : Table) (b : Row) :
    constant p l b = joinRows .inner p l [b] := by
  induction l with
  | nil => rfl
  | cons a xs ih =>
    unfold constant joinRows at ih ⊢
    cases h : test p (a ++ b) <;>
      simp only [List.filterMap_cons, List.flatMap_cons, List.map_cons, List.map_nil,
        List.cons_append, List.nil_append, List.filter_cons, h, Bool.false_eq_true, ↓reduceIte, ih]

structure Derived where
  rows : Table
  index : EquiIndex
  valid : index.Matches rows

def Derived.build (cols : List Nat) (rows : Table) : Derived :=
  ⟨rows, .build cols rows, EquiIndex.build_matches cols rows⟩

def Derived.inner (d : Derived) (width : Nat) (p : Pred) (l r : Table) :
    Option {out : Table // out = joinRows .inner p l r} := do
  let spec := extractEquiSpec width p
  guard (!spec.keys.isEmpty)
  if h : d.rows = r ∧ d.index.cols = spec.rightCols ∧ ∀ a ∈ l, a.length = width then
    let pruned := d.index.domainFilter spec.leftCols l
    have hv : d.index.Matches r := h.1 ▸ d.valid
    have hw : ∀ a ∈ pruned, a.length = width := fun a ha =>
      h.2.2 a (List.mem_filter.mp ha).1
    some ⟨d.index.probeInner spec pruned,
      (d.index.probeInner_extract_eq_joinRows width p pruned r h.2.1 hv hw).trans
        (d.index.domainFilter_inner_eq width p l r h.2.1 hv h.2.2)⟩
  else none

def Derived.existsRows (d : Derived) (width : Nat) (p : Pred) (l r : Table) :
    Option {out : Table // out = joinRows .semi p l r} := do
  let spec := extractEquiSpec width p
  guard (!spec.keys.isEmpty)
  if h : d.rows = r ∧ d.index.cols = spec.rightCols ∧ ∀ a ∈ l, a.length = width then
    some ⟨d.index.probeSemi spec l,
      d.index.probeSemi_extract_eq_joinRows width p l r h.2.1 (h.1 ▸ d.valid) h.2.2⟩
  else none

structure Lookup where
  left : Table
  right : Table
  kind : JoinKind
  condition : Pred
  fetch : Option Nat
  result : Table
  valid : result = joinRows kind condition left right fetch

def Lookup.serve (s : Lookup) (kind : JoinKind) (p : Pred) (fetch : Option Nat) (l r : Table) :
    Option {out : Table // out = joinRows kind p l r fetch} :=
  if h : l = s.left ∧ r = s.right ∧ kind = s.kind ∧ p = s.condition ∧ fetch = s.fetch then
    some ⟨s.result, by rw [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2]; exact s.valid⟩
  else none

private def store (kind : JoinKind) (p : Pred) (fetch : Option Nat) (l r output : Table) :
    Option Lookup :=
  if h : output = joinRows kind p l r fetch then some ⟨l, r, kind, p, fetch, output, h⟩
  else none

def Lookup.ranked (width n : Nat) (p : Pred) (l r : Table) : Option Lookup := do
  let spec := extractEquiSpec width p
  guard (spec.eligible && spec.residual == .const true)
  let index := EquiIndex.build spec.rightCols r
  let groups := (r.filterMap (extractKey? spec.rightCols)).eraseDups
  let top := groups.foldl (fun (m : Std.HashMap Row Table) k =>
    m.insert k ((index.lookup k).take n)) ∅
  let output := l.flatMap fun a =>
    match extractKey? spec.leftCols a with
    | none => []
    | some k => (top.getD k []).map (a ++ ·)
  store .inner p (some n) l r output

def Lookup.extremum (descending : Bool) (p : Pred) (l r : Table) : Option Lookup := do
  let values := l.eraseDups.map fun a =>
    let foundRows := r.filter fun b => test p (a ++ b)
    let agg := if descending then Aggregate.max (.col 0) else Aggregate.min (.col 0)
    (a, agg.eval foundRows)
  let index := values.foldl (fun (m : Std.HashMap Row (Option ℚ)) x => m.insert x.1 x.2) ∅
  let out := l.filterMap fun a => (index.getD a none).map (fun v => a ++ [.num v])
  store .inner p (some 1) l r out

def Lookup.selfRange (key metric : Nat) (t : Table) : Option Lookup := do
  let first ← t.head?
  let p := Pred.and (.eq (.col key) (.col (first.length + key)))
    (.neg (.eq (.col metric) (.col (first.length + metric))))
  let index := EquiIndex.build [key] t
  let keys := (t.filterMap (extractKey? [key])).eraseDups
  let varied := keys.filter fun k =>
    let group := index.lookup k
    (Aggregate.min (.col metric)).eval group != (Aggregate.max (.col metric)).eval group
  let out := t.filter fun a =>
    (Row.atCol a metric).number?.isSome && (extractKey? [key] a).any varied.contains
  store .semi p none t t out



def Lookup.shards (width partitions : Nat) (replicate : Bool) (p : Pred) (l r : Table) :
    Option Lookup := do
  let spec := extractEquiSpec width p
  guard (spec.eligible && partitions > 0)
  let route := fun (cols : List Nat) (row : Row) => (hash (extractKey? cols row)).toNat % partitions
  let jobs := (List.range partitions).map fun bucket => Task.spawn fun _ =>
    let localRight := if replicate then r else
      r.filter (fun row => route spec.rightCols row == bucket)
    let index := EquiIndex.build spec.rightCols localRight
    let localLeft := l.zipIdx.filter fun x =>
      if replicate then x.2 % partitions == bucket else route spec.leftCols x.1 == bucket
    localLeft.map (fun x => (x.2, index.probeInner spec [x.1]))
  let foundRows := jobs.flatMap (fun job => job.get)
  let output := (foundRows.mergeSort (fun x y => decide (x.1 ≤ y.1))).flatMap Prod.snd
  store .inner p none l r output

def Lookup.valueSet (width : Nat) (p : Pred) (l r : Table) : Option Lookup := do
  let spec := extractEquiSpec width p
  guard (spec.eligible && spec.residual == .const true)
  let count := if r.length < 256 then 1 else 64
  let keys := (r.filterMap (extractKey? spec.rightCols)).eraseDups
  let jobs := (List.range count).map fun bucket => Task.spawn fun _ =>
    (keys.filter fun k => (hash k).toNat % count == bucket).foldl
      (fun (m : Std.HashMap Row Bool) k => m.insert k true) ∅
  let sets := (jobs.map Task.get).toArray
  let hits := l.filter fun a =>
    (extractKey? spec.leftCols a).any (fun key =>
      sets[(hash key).toNat % count]?.any (fun set => set.contains key))
  store .semi p none l r hits

def Lookup.terms (col width : Nat) (l : Table) (directory : AdvancedIndex.Directory) :
    Option Lookup := do
  let wanted := (l.map (fun row => Row.atCol row col)).eraseDups
  let requests := wanted.filterMap fun k =>
    match k with
    | .scalar (.text _) => some (k, Task.spawn fun _ => directory.hits.getD k [])
    | _ => none
  let rows := directory.rows.toArray
  let resolved := requests.foldl (fun (m : Std.HashMap Cell Table) req =>
    m.insert req.1 (req.2.get.map (fun i => rows[i]?.getD []))) ∅
  let out := l.flatMap (fun a => (resolved.getD (Row.atCol a col) []).map (a ++ ·))
  store .inner (.eq (.col col) (.col (width + directory.col))) none l directory.rows out

structure Links where
  left : Table
  right : Table
  pred : Pred
  ldata : Array Row
  rdata : Array Row
  ids : List (Nat × Nat)
  valid : ids.map (fun pair =>
    (ldata[pair.1]?.getD []) ++ (rdata[pair.2]?.getD [])) = joinRows .inner pred left right

def Links.make (width : Nat) (p : Pred) (l r : Table) (unique : Bool) :
    Option Links := do
  let spec := extractEquiSpec width p
  guard (spec.eligible && spec.residual == .const true)
  let heap := ((r.filterMap (extractKey? spec.rightCols)) ++
    (l.filterMap (extractKey? spec.leftCols))).eraseDups
  let dictionary := heap.zipIdx.foldl (fun (m : Std.HashMap Row Nat) x => m.insert x.1 x.2) ∅
  let code := fun (cols : List Nat) (row : Row) =>
    (extractKey? cols row).bind (fun k => dictionary[k]?)
  let postings := r.zipIdx.foldr (fun x (m : Std.HashMap Nat (List Nat)) =>
    match code spec.rightCols x.1 with
    | none => m
    | some k => m.insert k (x.2 :: m.getD k [])) ∅
  guard (!unique || postings.toList.all (fun kv => kv.2.length == 1))
  let ids := l.zipIdx.flatMap fun x =>
    match code spec.leftCols x.1 with
    | none => []
    | some k =>
      let found := postings.getD k []
      (if unique then found.head?.toList else found).map (x.2, ·)
  let data := l.toArray
  let other := r.toArray
  if h : ids.map (fun pair =>
      (data[pair.1]?.getD []) ++ (other[pair.2]?.getD [])) = joinRows .inner p l r then
    some ⟨l,r,p,data,other,ids,h⟩
  else none

def Links.serve (s : Links) (p : Pred) (l r : Table) :
    Option {out : Table // out = joinRows .inner p l r} :=
  if h : p = s.pred ∧ l = s.left ∧ r = s.right then
    some ⟨s.ids.map (fun pair =>
      (s.ldata[pair.1]?.getD []) ++ (s.rdata[pair.2]?.getD [])), by
      rw [h.1, h.2.1, h.2.2]
      exact s.valid⟩
  else none

end SummonDB.Storage.AdvancedJoin
