import SummonDB.Storage.Batches
import SummonDB.Physical.Join.EquiIndex

namespace SummonDB.Storage
open DAG Physical

structure SourceBlocks (rows : Table) where
  site : String
  blocks : List Table
  exactRows : blocks.flatten = rows
  filter : Bool := true
  project : Bool := true
  join : Bool := false
  parallel : Bool := false
  sizing : Option BatchSizing := none
  index : (cols : List Nat) → Option {idx : EquiIndex // idx.cols = cols ∧ idx.Matches rows} :=
    fun _ => none

namespace SourceBlocks
variable {rows : Table}

def dispatch (parallel : Bool) (op : Table → Table) (bs : List Table) : Table :=
  if parallel then
    let jobs := bs.map fun b => Task.spawn fun _ => op b
    jobs.flatMap Task.get
  else bs.flatMap op

theorem dispatch_eq (parallel : Bool) (op : Table → Table) (bs : List Table) :
    dispatch parallel op bs = bs.flatMap op := by
  cases parallel <;> simp [dispatch, Task.spawn, List.flatMap_map, Function.comp_def]

def chunks (s : SourceBlocks rows) :=
  match s.sizing with
  | none => s.blocks
  | some cfg => cfg.layout s.blocks

theorem flatten_chunks (s : SourceBlocks rows) : s.chunks.flatten = rows := by
  unfold chunks
  split
  · exact s.exactRows
  · next cfg _ => exact (cfg.layout_eq _).trans s.exactRows

def concurrent (s : SourceBlocks rows) :=
  s.parallel && s.sizing.all (fun c => c.workers > 1 && rows.length > c.target)

def run (s : SourceBlocks rows) (op : Table → Table) (empty : op [] = [])
    (append : ∀ a b, op (a ++ b) = op a ++ op b) :
    {out : Table // out = op rows} :=
  ⟨dispatch s.concurrent op s.chunks, by
    rw [dispatch_eq]
    refine Eq.trans ?_ (congrArg op s.flatten_chunks)
    generalize s.chunks = bs
    induction bs with
    | nil => exact empty.symm
    | cons b bs ih => rw [List.flatMap_cons, List.flatten_cons, append, ih]⟩

def lookupJoin {right : Table} (s : SourceBlocks rows) (t : SourceBlocks right) (p : Pred) :
    Option {out : Table // out = joinRows .inner p rows right} := do
  let first ← rows.head?
  let spec := extractEquiSpec first.length p
  guard (!spec.keys.isEmpty)
  let idx ← t.index spec.rightCols
  if h : ∀ a ∈ rows, a.length = first.length then
    let out := s.run (idx.val.probeInner spec) rfl (by
      intros
      simp [EquiIndex.probeInner, HashIndex.probeInner, List.flatMap_append])
    return ⟨out.val, out.property.trans (idx.val.probeInner_extract_eq_joinRows
      first.length p rows right idx.property.1 idx.property.2 h)⟩
  else none

end SourceBlocks

def cachedProject (es : List Expr) : Row → Row :=
  let reads := es.countP fun | .col _ => true | _ => false
  if reads < 4 then project es else fun row =>
    let cells := row.toArray
    es.map fun
      | .col i => cells[i]?.getD .null
      | e => e.eval row

theorem cachedProject_eq (es : List Expr) : cachedProject es = project es := by
  unfold cachedProject
  dsimp only
  split
  · rfl
  · funext r
    apply List.map_congr_left
    intro e _
    cases e <;> simp [Expr.eval, Row.atCol]

structure Connector where
  remote : (site : String) → (db : DB) → (get : Nat → Table) → (n : Node) →
    Option {out : Table // out = n.exec db get} := fun _ _ _ _ => none
  source : (rows : Table) → Option (SourceBlocks rows)
  redirect : (db : DB) → (name : String) → Option {target : String // db target = db name} :=
    fun _ _ => none

private def Connector.localOffer (c : Connector) (db : DB) (get : Nat → Table) (n : Node) :
    Option {out : Table // out = n.exec db get} :=
  match n with
  | .scan name => do
    let target ← c.redirect db name
    return ⟨db target.val, target.property⟩
  | .exchange _ i => do
    let s ← c.source (get i)
    guard s.sizing.isSome
    return ⟨s.chunks.flatten, s.flatten_chunks⟩
  | .filter p i => do
    let s ← c.source (get i)
    guard s.filter
    return s.run (·.filter (test p)) rfl (by intros; simp)
  | .project es i => do
    let s ← c.source (get i)
    guard s.project
    let out := s.run (·.map (cachedProject es)) rfl (by intros; simp)
    return ⟨out.val, by rw [out.property, cachedProject_eq]; rfl⟩
  | .calc p es i => do
    let s ← c.source (get i)
    guard (s.filter && s.project)
    let out := s.run (fun t => (t.filter (test p)).map (cachedProject es)) rfl (by intros; simp)
    return ⟨out.val, by rw [out.property, cachedProject_eq]; rfl⟩
  | .join .inner p i j => do
    let s ← c.source (get i)
    let t ← c.source (get j)
    guard (s.join && t.join && s.site == t.site)
    if let some hit := s.lookupJoin t p then return hit
    let out := s.run (fun l => nestedLoopInnerJoin p l (get j)) rfl
      (by intros; simp [nestedLoopInnerJoin, List.flatMap_append])
    return ⟨out.val, out.property.trans (nestedLoopInnerJoin_eq_joinRows ..)⟩
  | _ => none

def Connector.offload (c : Connector) (db : DB) (get : Nat → Table) (n : Node) :
    Option {out : Table // out = n.exec db get} := do
  let first ← n.refs.head?
  let source ← c.source (get first)
  guard (!source.site.isEmpty)
  let ok : Bool := match n with
    | .filter .. => source.filter
    | .project .. => source.project
    | .calc .. => source.filter && source.project
    | .join _ _ _ j =>
      match c.source (get j) with
      | some other => source.join && other.join && source.site == other.site
      | none => false
    | .tableModify .. | .aggregate .. | .sort .. => true
    | _ => false
  guard ok
  c.remote source.site db get n

def Connector.offer (c : Connector) (db : DB) (get : Nat → Table) (n : Node) :
    Option {out : Table // out = n.exec db get} :=
  c.offload db get n <|> c.localOffer db get n

end SummonDB.Storage
