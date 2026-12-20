import SummonDB.Stream.DBSP.Algebra
import SummonDB.Stream.DBSP.Groups
import SummonDB.DAG.MultiRoot
import SummonDB.Physical.Planning

namespace SummonDB.Stream.DBSP
open DAG

inductive Mode where
  | initialize | source | constant | filter | inner | unionAll | distinct | forward
  | hashRefresh | regroup | outerJoin | window | recursive | recompute
  deriving Repr, DecidableEq

def Mode.isFallback : Mode → Bool
  | .hashRefresh | .outerJoin | .window | .recursive | .recompute => true
  | _ => false

def fallback : Node → Mode
  | .join (.left _) .. | .join (.right _) .. | .join (.full ..) .. => .outerJoin
  | .window .. => .window
  | .repeatUnion .. => .recursive
  | _ => .recompute

def modeAt (policy : Physical.Policy) (offset : Nat) : Node → Mode
  | .scan _ => .source
  | .values .. | .tableFunctionScan .. => .constant
  | .filter .. => .filter
  | .join .inner .. => if (policy.widthAt offset).isSome then .hashRefresh else .inner
  | .union all .. => if all then .unionAll else .distinct
  | .exchange .. | .tableSpool .. => .forward
  | .aggregate .. => .regroup
  | n => fallback n

structure Store where
  bag : Snapshot := Snapshot.empty
  buckets : List Bucket := []

/-- Ordered evaluation is memoized and forced for exact reads, regrouping and fallback. -/
structure Output where
  mode : Mode
  delta : Delta
  ordered : Thunk Table
  buckets : List Bucket := []

structure Port where
  prior : Snapshot
  out : Output
  current : Snapshot

instance : Inhabited Port := ⟨⟨Snapshot.empty, ⟨.constant, [], Thunk.mk fun _ => [], []⟩, Snapshot.empty⟩⟩

def Port.save (p : Port) : Store := ⟨p.current, p.out.buckets⟩

def replace (old : Store) (mode : Mode) (t : Table) (cache : List Bucket := []) : Output :=
  ⟨mode, Delta.compact (Delta.sub (Delta.ofTable t) old.bag.entries), Thunk.mk fun _ => t, cache⟩

def grouped (old : Store) (s : Snapshot) (d : Delta) (spec : Grouping) (t : Table) : Output :=
  let groups := regroup old.buckets s d spec t
  replace old .regroup (render groups) (groups.map Prod.snd)

def compute (db : DB) (d : DBDelta) (old : Store) (get : Nat → Port) (n : Node) : Output :=
  let exactRows := Thunk.mk fun _ => n.exec db (fun i => (get i).out.ordered.get)
  let emit := fun mode delta => Output.mk mode delta exactRows []
  match n with
  | .scan name => emit .source (d name)
  | .values .. | .tableFunctionScan .. => emit .constant []
  | .filter p i => emit .filter (Delta.filterPred p (get i).out.delta)
  | .join .inner p i j => emit .inner (Delta.joinDelta p (get i).prior (get j).prior
      (get i).out.delta (get j).out.delta)
  | .union all i j =>
    let changes := (get i).out.delta ++ (get j).out.delta
    if all then emit .unionAll changes else
      emit .distinct (Snapshot.distinctDelta
        ⟨(get i).prior.entries ++ (get j).prior.entries⟩ changes)
  | .exchange _ i | .tableSpool i => emit .forward (get i).out.delta
  | .aggregate spec i => grouped old (get i).prior (get i).out.delta spec (get i).out.ordered.get
  | _ => replace old (fallback n) exactRows.get

structure Edge (p : Port) (a b : Table) : Prop where
  prior : Fits p.prior a
  change : Delta.Equiv p.out.delta (Delta.diffTable a b)
  current : Fits p.current b
  valid : p.current.Valid
  ordered : p.out.ordered.get = b
  cached : Cached p.out.buckets

theorem Edge.applied {p : Port} {a b : Table} (h : Edge p a b) :
    Fits (p.prior.apply p.out.delta) b := by
  intro r
  rw [Snapshot.weight_apply, h.prior, h.change r, Delta.weight_diffTable]
  omega

theorem cached_nil : Cached [] := by simp [Cached]

theorem compute_cached (db : DB) (d : DBDelta) (old : Store) (get : Nat → Port)
    {a b : Nat → Table} (h : ∀ i, Edge (get i) (a i) (b i)) (n : Node)
    (hc : Cached old.buckets) : Cached (compute db d old get n).buckets := by
  simp only [compute]
  split
  all_goals try exact cached_nil
  · split <;> exact cached_nil
  · rename_i spec i
    rw [(h i).ordered]
    exact cached_regroup hc (h i).applied spec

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

theorem compute_sound {db db' : DB} {d : DBDelta} (hd : ∀ s, Delta.Equiv (d s)
    (Delta.diffTable (db s) (db' s))) {old : Store} {get : Nat → Port} {a b : Nat → Table}
    (h : ∀ i, Edge (get i) (a i) (b i)) (n : Node) (hc : Cached old.buckets)
    (ho : Fits old.bag (n.exec db a)) :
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
    refine ⟨rfl, fun x => ?_⟩
    simp only [Delta.weight_filterPred, (h i).change x, Delta.weight_diffTable, Node.exec,
      Snapshot.count_filter_eq]
    split <;> simp
  · rename_i p i j
    exact ⟨rfl, fun x => (join_change (h i) (h j) p x).trans (Delta.weight_diffTable _ _ x).symm⟩
  · rename_i all i j
    cases all
    · exact ⟨rfl, fun x => (union_change (h i) (h j) x).trans (Delta.weight_diffTable _ _ x).symm⟩
    · refine ⟨rfl, fun x => ?_⟩
      simp [Delta.weight_append, (h i).change x, (h j).change x, Node.exec, setRows]
      omega
  · exact ⟨rfl, (h _).change⟩
  · exact ⟨rfl, (h _).change⟩
  · rename_i spec i
    simp only [grouped, render_regroup hc (h i).applied, replace, (h i).ordered]
    exact ⟨rfl, fun x => by rw [Delta.weight_compact, Delta.weight_sub, Delta.weight_ofTable, Delta.weight_diffTable,
      show Delta.weight old.bag.entries x = _ from ho x]; rfl⟩
  · unfold replace; exact ⟨rfl, fun x => by rw [Delta.weight_compact, Delta.weight_sub, Delta.weight_ofTable, Delta.weight_diffTable,
      show Delta.weight old.bag.entries x = _ from ho x]; rfl⟩

def refresh (policy : Physical.Policy) (offset : Nat) (db : DB) (d : DBDelta)
    (old : Store) (get : Nat → Port) (n : Node) : Output :=
  if modeAt policy offset n = .hashRefresh then
    replace old .hashRefresh (Physical.runNode policy offset db (fun i => (get i).out.ordered.get) n)
  else compute db d old get n

theorem refresh_mode (policy : Physical.Policy) (offset : Nat) (db : DB) (d : DBDelta)
    (old : Store) (get : Nat → Port) (n : Node) :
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
    {old : Store} {get : Nat → Port} {a b : Nat → Table}
    (h : ∀ i, Edge (get i) (a i) (b i)) (n : Node) (hc : Cached old.buckets)
    (ho : Fits old.bag (n.exec db a)) :
    let out := refresh policy offset db' d old get n
    out.ordered.get = n.exec db' b ∧ Delta.Equiv out.delta
      (Delta.diffTable (n.exec db a) (n.exec db' b)) ∧ Cached out.buckets := by
  unfold refresh
  split
  · rw [Physical.runNode_correct, show (fun i => (get i).out.ordered.get) = b from
      funext fun i => (h i).ordered]
    refine ⟨rfl, fun x => ?_, cached_nil⟩
    simp only [replace, Delta.weight_compact, Delta.weight_sub, Delta.weight_ofTable,
      Delta.weight_diffTable, show Delta.weight old.bag.entries x = _ from ho x]
  · have ok := compute_sound hd h n hc ho
    exact ⟨ok.1, ok.2, compute_cached db' d old get h n hc⟩

end SummonDB.Stream.DBSP
