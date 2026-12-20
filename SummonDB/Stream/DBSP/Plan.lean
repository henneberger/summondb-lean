import SummonDB.Stream.DBSP.Keyed
import SummonDB.Stream.DBSP.Algebra
import SummonDB.DAG.MultiRoot
import SummonDB.Physical.Planning

namespace SummonDB.Stream.DBSP
open DAG

inductive Mode where
  | initialize | source | constant | filter | project | calc | inner | unionAll | distinct | forward
  | hashRefresh | keyed | regroup | outerJoin | window | recursive | recompute
  deriving Repr, DecidableEq

def Mode.isFallback : Mode → Bool
  | .hashRefresh | .outerJoin | .window | .recursive | .recompute => true
  | _ => false

inductive Coverage where
  | incremental | partialUpdate | recomputed
  deriving Repr, DecidableEq

/-- Signed maintenance and materialization are separate operations. Exact reads
    can force the ordered evaluator even when the signed path is incremental. -/
def Mode.coverage (mode : Mode) (ordered : Bool := false) : Coverage :=
  if mode.isFallback then .recomputed else match mode with
  | .regroup => .partialUpdate
  | .source | .constant | .forward => .incremental
  | _ => if ordered then .partialUpdate else .incremental

def aggregateMode (spec : Grouping) : Mode :=
  if spec.calls.all Arrangement.supports then .keyed else .regroup

def fallback : Node → Mode
  | .join (.left _) .. | .join (.right _) .. | .join (.full ..) .. => .outerJoin
  | .window .. => .window
  | .repeatUnion .. => .recursive
  | _ => .recompute

def modeAt (policy : Physical.Policy) (offset : Nat) : Node → Mode
  | .scan _ => .source
  | .values .. | .tableFunctionScan .. => .constant
  | .filter .. => .filter
  | .project .. => .project
  | .calc .. => .calc
  | .join .inner .. => if (policy.widthAt offset).isSome then .hashRefresh else .inner
  | .union all .. => if all then .unionAll else .distinct
  | .exchange .. | .tableSpool .. => .forward
  | .aggregate spec _ => aggregateMode spec
  | n => fallback n

/-- Ordered evaluation is memoized and forced for exact reads, regrouping and fallback. -/
structure Output where
  mode : Mode
  delta : Delta
  ordered : Thunk Table

structure Port where
  prior : Snapshot
  out : Output
  current : Snapshot
  before : List (Arrangement.Index prior) := []
  indexes : List (Arrangement.Index current) := []

instance : Inhabited Port := ⟨⟨Snapshot.empty, ⟨.constant, [], Thunk.mk fun _ => []⟩, Snapshot.empty, [], []⟩⟩

def replace (old : Snapshot) (mode : Mode) (t : Table) : Output :=
  ⟨mode, Delta.compact (Delta.sub (Delta.ofTable t) old.entries), Thunk.mk fun _ => t⟩

def compute (db : DB) (d : DBDelta) (old : Snapshot) (get : Nat → Port) (n : Node) : Output :=
  let exactRows := Thunk.mk fun _ => n.exec db (fun i => (get i).out.ordered.get)
  let emit := fun mode delta => Output.mk mode delta exactRows
  match n with
  | .scan name => emit .source (d name)
  | .values .. | .tableFunctionScan .. => emit .constant []
  | .filter p i => emit .filter (Delta.filterPred p (get i).out.delta)
  | .project es i => emit .project (Delta.project es (get i).out.delta)
  | .calc p es i => emit .calc (Delta.project es (Delta.filterPred p (get i).out.delta))
  | .join .inner p i j => emit .inner (indexedJoin p (get i).before (get j).before
      (get i).out.delta (get j).out.delta)
  | .union all i j =>
    let changes := (get i).out.delta ++ (get j).out.delta
    if all then emit .unionAll changes else
      emit .distinct (Snapshot.distinctDelta
        ⟨(get i).prior.entries ++ (get j).prior.entries⟩ changes)
  | .exchange _ i | .tableSpool i => emit .forward (get i).out.delta
  | .aggregate spec i =>
    let child := get i
    ⟨aggregateMode spec, groupDelta child.before child.indexes spec child.out.delta,
      Thunk.mk fun _ => orderedGroups child.indexes spec child.out.ordered.get⟩
  | _ => replace old (fallback n) exactRows.get

structure Edge (p : Port) (a b : Table) : Prop where
  prior : Fits p.prior a
  change : Delta.Equiv p.out.delta (Delta.diffTable a b)
  current : Fits p.current b
  valid : p.current.Valid
  ordered : p.out.ordered.get = b

private theorem join_change {l r : Port} {a b c e : Table}
    (hl : Edge l a b) (hr : Edge r c e) (p : Pred) (x : Row) :
    Delta.weight (Delta.joinDelta p l.prior r.prior l.out.delta r.out.delta) x =
      ((joinRows .inner p b e).count x : Int) - ((joinRows .inner p a c).count x : Int) := by
  have before {u : Port} {s t : Table} (h : Edge u s t) :
      Delta.Equiv u.prior.entries (Delta.ofTable s) := by
    intro y
    rw [Delta.weight_ofTable]
    exact h.prior y
  have after {u : Port} {s t : Table} (h : Edge u s t) :
      Delta.Equiv (u.prior.entries ++ u.out.delta) (Delta.ofTable t) := by
    intro y
    rw [Delta.weight_append, before h y, h.change y, Delta.weight_diffTable,
      Delta.weight_ofTable, Delta.weight_ofTable]
    omega
  have h := Delta.join_bilinear_equiv p l.prior.entries l.out.delta r.prior.entries r.out.delta x
  rw [Delta.join_congr_equiv p (after hl) (after hr) x, Delta.weight_join_ofTable] at h
  simp only [Delta.weight_append, Delta.join_congr_equiv p (before hl) (before hr) x,
    Delta.weight_join_ofTable] at h
  simp only [Delta.joinDelta, Delta.weight_append]
  omega

private theorem union_change {l r : Port} {a b c e : Table}
    (hl : Edge l a b) (hr : Edge r c e) (x : Row) :
    Delta.weight (Snapshot.distinctDelta ⟨l.prior.entries ++ r.prior.entries⟩
      (l.out.delta ++ r.out.delta)) x =
      ((b ++ e).eraseDups.count x : Int) - ((a ++ c).eraseDups.count x : Int) := by
  have hp : (Snapshot.mk (l.prior.entries ++ r.prior.entries)).weight x =
      (a.count x : Int) + c.count x := by
    exact (Delta.weight_append _ _ _).trans (congrArg₂ (· + ·) (hl.prior x) (hr.prior x))
  rw [Snapshot.weight_distinctDelta, hp, Delta.weight_append, hl.change x, hr.change x]
  simp only [Delta.weight_diffTable, Snapshot.count_eraseDups_eq, List.count_append,
    Delta.thresholdWeight]
  congr 1 <;> split <;> split <;> omega

theorem project_change {d : Delta} {a b : Table} (h : Delta.Equiv d (Delta.diffTable a b))
    (es : List Expr) : Delta.Equiv (Delta.project es d)
      (Delta.diffTable (a.map (project es)) (b.map (project es))) := by
  have hz : Delta.compact (d ++ Delta.ofTable a ++ Delta.neg (Delta.ofTable b)) = [] := by
    apply (Delta.compact_eq_nil_iff _).mpr
    intro x
    rw [Delta.weight_append, Delta.weight_append, h x, Delta.weight_diffTable, Delta.weight_neg,
      Delta.weight_ofTable, Delta.weight_ofTable]
    omega
  have ht (t : Table) : Delta.project es (Delta.ofTable t) = Delta.ofTable (t.map (project es)) := by
    simp [Delta.project, Delta.ofTable, List.map_map, Function.comp_def, Change.insert]
  have hn (xs : Delta) : Delta.project es (Delta.neg xs) = Delta.neg (Delta.project es xs) := by
    simp [Delta.project, Delta.neg, List.map_map, Function.comp_def, Change.neg]
  intro x
  have hw := Delta.weight_project_compact es (d ++ Delta.ofTable a ++ Delta.neg (Delta.ofTable b)) x
  rw [hz, Delta.weight_project_append, Delta.weight_project_append, hn, ht, ht,
    Delta.weight_neg, Delta.weight_ofTable, Delta.weight_ofTable] at hw
  change (0 : Int) = _ at hw
  rw [Delta.weight_diffTable]
  omega

theorem filter_change {d : Delta} {a b : Table} (h : Delta.Equiv d (Delta.diffTable a b))
    (p : Pred) : Delta.Equiv (Delta.filterPred p d)
      (Delta.diffTable (a.filter (test p)) (b.filter (test p))) := by
  intro x
  simp only [Delta.weight_filterPred, h x, Delta.weight_diffTable, Snapshot.count_filter_eq]
  split <;> simp

theorem compute_sound {db db' : DB} {d : DBDelta} (hd : ∀ s, Delta.Equiv (d s)
    (Delta.diffTable (db s) (db' s))) {old : Snapshot} {get : Nat → Port} {a b : Nat → Table}
    (h : ∀ i, Edge (get i) (a i) (b i)) (n : Node)
    (ho : Fits old (n.exec db a)) :
    let out := compute db' d old get n
    out.ordered.get = n.exec db' b ∧ Delta.Equiv out.delta
      (Delta.diffTable (n.exec db a) (n.exec db' b)) := by
  have he : (fun i => (get i).out.ordered.get) = b := funext fun i => (h i).ordered
  simp only [compute, he]
  split
  · exact ⟨rfl, hd _⟩
  · exact ⟨rfl, fun r => by simp [Node.exec]⟩
  · exact ⟨rfl, fun r => by simp [Node.exec]⟩
  · rename_i p i
    exact ⟨rfl, filter_change (h i).change p⟩
  · rename_i es i
    exact ⟨rfl, project_change (h i).change es⟩
  · rename_i p es i
    exact ⟨rfl, project_change (filter_change (h i).change p) es⟩
  · rename_i p i j
    exact ⟨rfl, fun x => (indexedJoin_eq p (get i).before (get j).before _ _ x).trans
      ((join_change (h i) (h j) p x).trans (Delta.weight_diffTable _ _ x).symm)⟩
  · rename_i all i j
    cases all
    · exact ⟨rfl, fun x => (union_change (h i) (h j) x).trans (Delta.weight_diffTable _ _ x).symm⟩
    · refine ⟨rfl, fun x => ?_⟩
      simp [Delta.weight_append, (h i).change x, (h j).change x, Node.exec, setRows]
      omega
  · exact ⟨rfl, (h _).change⟩
  · exact ⟨rfl, (h _).change⟩
  · rename_i spec i
    exact ⟨by rw [(h i).ordered]; exact orderedGroups_eq (h i).current _ spec,
      groupDelta_sound (h i).prior (h i).current (h i).change _ _ spec⟩
  · unfold replace; exact ⟨rfl, fun x => by rw [Delta.weight_compact, Delta.weight_sub, Delta.weight_ofTable, Delta.weight_diffTable,
      show Delta.weight old.entries x = _ from ho x]; rfl⟩

def refresh (policy : Physical.Policy) (offset : Nat) (db : DB) (d : DBDelta)
    (old : Snapshot) (get : Nat → Port) (n : Node) : Output :=
  if modeAt policy offset n = .hashRefresh then
    replace old .hashRefresh (Physical.runNode policy offset db (fun i => (get i).out.ordered.get) n)
  else compute db d old get n

theorem refresh_mode (policy : Physical.Policy) (offset : Nat) (db : DB) (d : DBDelta)
    (old : Snapshot) (get : Nat → Port) (n : Node) :
    (refresh policy offset db d old get n).mode = modeAt policy offset n := by
  unfold refresh
  split
  · rename_i h
    exact h.symm
  · rename_i h
    cases n <;> try rfl
    · rename_i k _ _ _
      cases k <;> try rfl
      simp [modeAt] at h
      simp [modeAt, h, compute]
    · rename_i all _ _
      cases all <;> rfl

theorem refresh_sound (policy : Physical.Policy) (offset : Nat) {db db' : DB} {d : DBDelta}
    (hd : ∀ s, Delta.Equiv (d s) (Delta.diffTable (db s) (db' s)))
    {old : Snapshot} {get : Nat → Port} {a b : Nat → Table}
    (h : ∀ i, Edge (get i) (a i) (b i)) (n : Node)
    (ho : Fits old (n.exec db a)) :
    let out := refresh policy offset db' d old get n
    out.ordered.get = n.exec db' b ∧ Delta.Equiv out.delta
      (Delta.diffTable (n.exec db a) (n.exec db' b)) := by
  unfold refresh
  split
  · rw [Physical.runNode_correct, show (fun i => (get i).out.ordered.get) = b from
      funext fun i => (h i).ordered]
    refine ⟨rfl, fun x => ?_⟩
    simp only [replace, Delta.weight_compact, Delta.weight_sub, Delta.weight_ofTable,
      Delta.weight_diffTable, show Delta.weight old.entries x = _ from ho x]
  · exact compute_sound hd h n ho

end SummonDB.Stream.DBSP
