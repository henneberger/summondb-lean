import SummonDB.Stream.DBSP.Order
import SummonDB.Stream.DBSP.Plan

namespace SummonDB.Stream.DBSP
open DAG

def initialPort (out : Output) : Port :=
  ⟨Snapshot.empty, out, Snapshot.ofTable out.ordered.get, [], []⟩

def seedWith (exec : (Nat → Table) → Node → Table) (get : Nat → Port) (n : Node) : Port :=
  let rows := fun i => (get i).out.ordered.get
  let out := replace Snapshot.empty .initialize (exec rows n)
  initialPort out

def seed (db : DB) := seedWith (fun get n => n.exec db get)

def advance (policy : Physical.Policy) (db : DB) (d : DBDelta) : Nat → Graph → List Port → List Port
  | _, [], _ => []
  | offset, n :: g, prev =>
    let tail := advance policy db d (offset+1) g prev.tail
    let old := (read prev 0).current
    let out := refresh policy offset db d old (read tail) n
    let indexes := (read prev 0).indexes
    ⟨old, out, old.apply out.delta, indexes, indexes.map (Arrangement.Index.update out.delta)⟩ :: tail

theorem advance_modes (p : Physical.Policy) (db : DB) (d : DBDelta)
    (offset : Nat) (g : Graph) (prev : List Port) :
    (advance p db d offset g prev).map (·.out.mode) =
      (g.zipIdx offset).map fun (n, i) => modeAt p i n := by
  induction g generalizing offset prev with
  | nil => rfl
  | cons n g ih => simp only [advance, List.map_cons, List.zipIdx_cons, refresh_mode, ih]

structure State where
  db : DB
  input : DBSnapshot
  ports : List Port
  policy : Physical.Policy := default

def arrangementKeys (m : MultiRoot) (policy : Physical.Policy) (widthAt : Nat → Nat)
    (producer : Nat) : List (List Expr) :=
  (m.graph.zipIdx.flatMap fun (n, i) => match n with
    | .join .inner pred l j =>
      let width := widthAt (i+1+l)
      let spec := Physical.extractEquiSpec width pred
      if spec.eligible && modeAt policy i n == .inner then
        (if producer == i+1+l then [leftKey spec] else []) ++
        (if producer == i+1+j then [rightKey spec] else [])
      else []
    | .aggregate spec j =>
      if producer == i+1+j then (groupSets spec).map (groupKeys spec) else []
    | _ => []).eraseDups

def arrangements (m : MultiRoot) (policy : Physical.Policy) (widthAt : Nat → Nat)
    (producer : Nat) :=
  (arrangementKeys m policy widthAt producer).map fun keys =>
    let calls := m.graph.zipIdx.flatMap fun (n, i) => match n with
      | .aggregate spec j =>
        if producer == i+1+j && ((groupSets spec).map (groupKeys spec)).contains keys
        then rowCount :: spec.calls.filter Arrangement.supports else []
      | _ => []
    (keys, calls.eraseDups)

def attach (keys : Nat → List (List Expr × List AggCall)) (ports : List Port) :=
  ports.mapIdx fun i p => { p with indexes := (keys i).map fun (es, calls) => Arrangement.build es p.current calls }

def init (m : MultiRoot) (db : DB) : State :=
  let ports := tabulate (seed db) m.graph
  let width := fun i => ((read ports i).out.ordered.get.head?.map List.length).getD 0
  ⟨db, DBSnapshot.ofDB db, attach (arrangements m default width) ports, default⟩

def step (m : MultiRoot) (s : State) (d : DBDelta) : State :=
  let next := applyDB s.db d
  ⟨next, DBSnapshot.apply s.input d, advance s.policy next d 0 m.graph s.ports, s.policy⟩

def roots (m : MultiRoot) (s : State) : List Table :=
  m.roots.map fun i => (read s.ports i).out.ordered.get

structure Ready (p : Port) (t : Table) : Prop where
  fits : Fits p.current t
  valid : p.current.Valid
  ordered : p.out.ordered.get = t

def Sound (m : MultiRoot) (s : State) : Prop :=
  (s.input.Valid ∧ ∀ k, Fits (s.input k) (s.db k)) ∧ ∀ i, Ready (read s.ports i) (read (tables s.db m.graph) i)

theorem seeded (db : DB) (g : Graph) (i : Nat) :
    Ready (read (tabulate (seed db) g) i) (read (tables db g) i) := by
  induction g generalizing i with
  | nil => exact ⟨fun _ => rfl, Snapshot.valid_empty, rfl⟩
  | cons n g ih =>
    cases i with
    | succ i => exact ih i
    | zero =>
      have he : (fun i => (read (tabulate (seed db) g) i).out.ordered.get) =
          read (tables db g) := funext fun j => (ih j).ordered
      change Ready (seed db (read (tabulate (seed db) g)) n) (n.exec db (read (tables db g)))
      unfold seed at he ih
      simp only [seed, seedWith, he]
      exact ⟨Snapshot.weight_ofTable _, Snapshot.valid_ofTable _, rfl⟩

theorem attach_ready (keys : Nat → List (List Expr × List AggCall)) (ports : List Port) (i : Nat)
    {t : Table} (hp : Ready (read ports i) t) : Ready (read (attach keys ports) i) t := by
  simp only [attach, DAG.read, List.getElem?_mapIdx] at *
  cases h : ports[i]? <;> rw [h] at hp
  · exact hp
  · exact ⟨hp.fits, hp.valid, hp.ordered⟩

theorem init_sound (m : MultiRoot) (db : DB) :
    Sound m (init m db) := ⟨⟨DBSnapshot.valid_ofDB db, fun _ => Snapshot.weight_ofTable _⟩,
      fun i => attach_ready _ _ i (seeded db m.graph i)⟩

private theorem propagated {db db' : DB} {d : DBDelta}
    (hd : ∀ name, Delta.Equiv (d name) (Delta.diffTable (db name) (db' name)))
    (policy : Physical.Policy) (offset : Nat) (g : Graph) (prev : List Port)
    (hp : ∀ i, Ready (read prev i) (read (tables db g) i)) (i : Nat) :
    Edge (read (advance policy db' d offset g prev) i) (read (tables db g) i) (read (tables db' g) i) := by
  induction g generalizing offset prev i with
  | nil => exact ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, Snapshot.valid_empty, rfl⟩
  | cons n g ih =>
    have ht := ih (offset+1) prev.tail (fun j => by
      simpa [DAG.read, List.getElem?_tail, tables_cons, Nat.add_comm] using hp (j+1))
    cases i with
    | succ j => exact ht j
    | zero =>
      let old := (read prev 0).current
      let out := refresh policy offset db' d old (read (advance policy db' d (offset+1) g prev.tail)) n
      have ho : Fits old (n.exec db (read (tables db g))) := (hp 0).fits
      have hc := refresh_sound policy offset hd ht n ho
      have hw (r : Row) : old.weight r + Delta.weight out.delta r =
          ((n.exec db' (read (tables db' g))).count r : Int) := by
        rw [ho, show Delta.weight out.delta r = _ from hc.2 r, Delta.weight_diffTable]
        omega
      exact ⟨ho, hc.2, fun r => (Snapshot.weight_apply old out.delta r).trans (hw r),
        Snapshot.apply_valid (s := old) (d := out.delta) (fun r => by rw [hw]; simp), hc.1⟩

theorem step_edge {m : MultiRoot} {s : State} {d : DBDelta} (hs : Sound m s)
    (hd : DBSnapshot.Applicable d s.input) (i : Nat) :
    Edge (read (step m s d).ports i) (read (tables s.db m.graph) i)
      (read (tables (applyDB s.db d) m.graph) i) := by
  apply propagated _ _ _ _ _ hs.2
  intro name r
  rw [Delta.weight_diffTable]
  unfold applyDB
  rw [← fits_apply (hs.1.2 name) (hd name) r, ← hs.1.2 name r, Snapshot.weight_apply]
  omega

theorem step_sound {m : MultiRoot} {s : State} {d : DBDelta} (hs : Sound m s)
    (hd : DBSnapshot.Applicable d s.input) : Sound m (step m s d) := by
  refine ⟨⟨DBSnapshot.apply_valid hd, fun k => fits_apply (hs.1.2 k) (hd k)⟩, fun i => ?_⟩
  have h := step_edge hs hd i
  exact ⟨h.current, h.valid, h.ordered⟩

theorem roots_exact {m : MultiRoot} {s : State} (hs : Sound m s) :
    roots m s = m.eval s.db :=
  List.map_congr_left fun i _ => (hs.2 i).ordered

def ValidFrom : DBSnapshot → List DBDelta → Prop
  | s, [] => DBSnapshot.Valid s
  | s, d :: ds => DBSnapshot.Applicable d s ∧ ValidFrom (DBSnapshot.apply s d) ds

def run (m : MultiRoot) (s : State) (ds : List DBDelta) : State := ds.foldl (step m) s

theorem run_db (m : MultiRoot) (s : State) (ds : List DBDelta) :
    (run m s ds).db = ds.foldl applyDB s.db := by
  induction ds generalizing s with
  | nil => rfl
  | cons d ds ih => exact ih (step m s d)

def emitted (m : MultiRoot) (i : Nat) : State → List DBDelta → Delta
  | _, [] => []
  | s, d :: ds =>
    let next := step m s d
    (read next.ports i).out.delta ++ emitted m i next ds

theorem prefix_sound {m : MultiRoot} {s : State} (hs : Sound m s)
    (ds : List DBDelta) (hv : ValidFrom s.input ds) :
    Sound m (run m s ds) ∧ ∀ i, net (read s.ports i).current.entries + net (emitted m i s ds) =
      net (read (run m s ds).ports i).current.entries := by
  induction ds generalizing s with
  | nil => exact ⟨hs, fun i => by simp [emitted, run, AddCommGroup.add_zero]⟩
  | cons d ds ih =>
    obtain ⟨hd, hv⟩ := hv
    obtain ⟨ht, hi⟩ := ih (step_sound hs hd) hv
    refine ⟨ht, fun i => ?_⟩
    have h := step_edge hs hd i
    have one : net (read s.ports i).current.entries + net (read (step m s d).ports i).out.delta =
        net (read (step m s d).ports i).current.entries := by
      rw [← net_add, net_eq]
      intro r
      rw [Delta.weight_append, h.change r, Delta.weight_diffTable]
      change (read s.ports i).current.weight r + _ = (read (step m s d).ports i).current.weight r
      rw [(hs.2 i).fits, h.current]
      omega
    rw [emitted, net_add, ← AddCommGroup.add_assoc, one]
    exact hi i

theorem fresh {m : MultiRoot} {s : State} (hs : Sound m s) (i : Nat) :
    Snapshot.Equiv (read s.ports i).current (read (init m s.db).ports i).current :=
  fun r => ((hs.2 i).fits r).trans (((init_sound m s.db).2 i).fits r).symm

def trajectory (m : MultiRoot) (s : State) (d : Signal DBDelta) : Signal State
  | 0 => s
  | n+1 => step m (trajectory m s d n) (d n)

def batchBag (m : MultiRoot) (i : Nat) (s : State) : Bag :=
  net (Delta.ofTable (read (tables s.db m.graph) i))

theorem integrate_outputs {m : MultiRoot} {s : State} (hs : Sound m s)
    (d : Signal DBDelta) (hv : ∀ n, DBSnapshot.Applicable (d n) (trajectory m s d n).input)
    (i : Nat) :
    integrate (batchBag m i s) (fun n => net (read (trajectory m s d (n+1)).ports i).out.delta) =
      fun n => batchBag m i (trajectory m s d (n+1)) := by
  have sound (n : Nat) : Sound m (trajectory m s d n) := by
    induction n with
    | zero => exact hs
    | succ n ih => exact step_sound ih (hv n)
  let x := fun n => batchBag m i (trajectory m s d (n+1))
  have hd : (fun n => net (read (trajectory m s d (n+1)).ports i).out.delta) =
      diff (batchBag m i s) x := by
    funext n
    have hp : delay (batchBag m i s) x n = batchBag m i (trajectory m s d n) := by
      cases n <;> rfl
    rw [diff, hp]
    simp only [x, batchBag, ← net_sub, net_eq]
    intro r
    rw [Delta.weight_sub, Delta.weight_ofTable, Delta.weight_ofTable]
    exact ((step_edge (sound n) (hv n) i).change r).trans (Delta.weight_diffTable _ _ r)
  rw [hd, integrate_diff]

end SummonDB.Stream.DBSP
