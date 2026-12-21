import SummonDB.Optimizer.Execution.Run
import SummonDB.Stream.DBSP

namespace SummonDB.OptimizationResult
open Stream Stream.DBSP

variable {o : Optimizer} {q : OptimizationRequest} (r : OptimizationResult o q)

def maintenanceModes : List DBSP.Mode :=
  r.plan.graph.zipIdx.map fun (n, i) => modeAt (o.maintenancePolicy r.policy) i n

/-- Fallback operators force ordered reads of their inputs even for a delta-only sink. -/
def maintenanceCoverage (ordered := false) : List DBSP.Coverage :=
  let modes := r.maintenanceModes
  let forced := modes.zipIdx.filterMap fun (m, i) => if m.isFallback then some i else none
  let exactNodes := DAG.reachableFrom r.plan.graph (forced ++ if ordered then r.plan.roots else [])
  modes.mapIdx fun i mode => mode.coverage (exactNodes.contains i)

private def producerWidth (i : Nat) :=
  ((r.selected.logical.output.analysis.schemaAt i).map List.length).getD 0

def arrangementKeys := DBSP.arrangementKeys r.plan (o.maintenancePolicy r.policy) r.producerWidth

def arrangements := DBSP.arrangements r.plan (o.maintenancePolicy r.policy) r.producerWidth

def initStream (s : DB) (backend : Execution := {}) : State :=
  let ports := DAG.tabulateAt (fun i =>
    seedWith (backend.runNode r.policy i s)) r.plan.graph 0
  ⟨s, DBSnapshot.ofDB s, attach r.arrangements ports, o.maintenancePolicy r.policy⟩

def maintain (s : State) (changes : DBDelta) := step r.plan s changes

theorem maintenanceModes_correct (s : State) (changes : DBDelta)
    (hp : s.policy = o.maintenancePolicy r.policy) :
    (r.maintain s changes).ports.map (·.out.mode) = r.maintenanceModes := by
  simp only [maintain, step, advance_modes, hp, maintenanceModes]

def materialized (s : State) := roots r.plan s

theorem initStream_sound (s : DB)
    (backend : Execution := {}) : Sound r.plan (r.initStream s backend) := by
  unfold initStream
  dsimp only
  rw [DAG.tabulateAt_eq _ (seed s) (by
    intro i get n
    have eq : backend.runNode r.policy i s =
        (fun get n => n.exec s get) :=
      funext fun g => funext fun node => backend.runNode_correct _ _ _ g node
    rw [eq]
    rfl)]
  exact ⟨⟨DBSnapshot.valid_ofDB s, fun _ => Snapshot.weight_ofTable _⟩,
    fun i => attach_ready _ _ i (seeded s r.plan.graph i)⟩

theorem materialized_eq_eval {s : State} (hs : Sound r.plan s) :
    r.materialized s = r.plan.eval s.db :=
  roots_exact hs

theorem materialized_correct {s : State} (hs : Sound r.plan s)
    (hdb : s.db.Conforms q.sources) :
    List.Forall₂ BagEq (r.materialized s) (q.plan.eval s.db) := by
  rw [r.materialized_eq_eval hs, ← r.execute_eq_eval s.db]
  exact r.execute_correct hdb

theorem maintain_correct {s : State} {d : DBDelta} (hs : Sound r.plan s)
    (hd : DBSnapshot.Applicable d s.input)
    (hdb : (applyDB s.db d).Conforms q.sources) :
    Sound r.plan (r.maintain s d) ∧
    List.Forall₂ BagEq (r.materialized (r.maintain s d)) (q.plan.eval (applyDB s.db d)) :=
  ⟨step_sound hs hd, r.materialized_correct (step_sound hs hd) hdb⟩

theorem initialize_preserves_order (db : DB) :
    r.materialized (r.initStream db) = r.execute db :=
  (r.materialized_eq_eval (r.initStream_sound db)).trans (r.execute_eq_eval db).symm

theorem prefix_correct (db : DB) (ds : List DBDelta) (hv : ValidFrom (DBSnapshot.ofDB db) ds) :
    r.materialized (run r.plan (r.initStream db) ds) = r.execute (ds.foldl applyDB db) := by
  rw [r.materialized_eq_eval (prefix_sound (r.initStream_sound db) ds hv).1, run_db, execute_eq_eval]
  rfl

/-- Only the checked path constructs these cuts. The plan travels with its state. -/
structure Saved where
  private mk ::
  plan : DAG.MultiRoot
  cut : Checkpoint
  sound : Sound plan cut.state

def checkpoint (s : DB) : Saved :=
  ⟨r.plan, ⟨r.initStream s, { origin := (sources r.plan).map fun k => (k, s k) }⟩,
    r.initStream_sound s⟩

def restore (saved : Saved) (bs : List DBSP.Batch) : Option Saved :=
  if h : saved.plan = r.plan then
    if saved.cut.state.policy = o.maintenancePolicy r.policy then
      match ok : checkedReplay r.plan saved.cut bs with
      | none => none
      | some next => some ⟨r.plan, next, (checkedReplay_sound (h ▸ saved.sound) ok).1⟩
    else none
  else none

theorem replay_order (saved : Saved) (bs : List DBSP.Batch) :
    (replay r.plan saved.cut bs).state.db =
      (accepted saved.cut.frontier.committed bs).foldl applyDB saved.cut.state.db := by
  rw [replay_state, run_db]

def Saved.version (s : Saved) := DBSP.version s.plan s.cut

def commitBatch (saved : Saved) (b : DBSP.Batch) := r.restore saved [b]

theorem restore_correct {saved next : Saved} {bs : List DBSP.Batch}
    (ok : r.restore saved bs = some next) :
    next.plan = r.plan ∧ next.cut = replay r.plan saved.cut (bs.map (restrictBatch r.plan)) ∧
    r.materialized next.cut.state = r.plan.eval next.cut.state.db ∧
    (next.cut.state.db.Conforms q.sources →
      List.Forall₂ BagEq (r.materialized next.cut.state) (q.plan.eval next.cut.state.db)) ∧
    next.version.extendsHistory saved.version := by
  unfold restore at ok
  split at ok <;> try contradiction
  rename_i h
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i c he
  have hs : Sound r.plan saved.cut.state := h ▸ saved.sound
  obtain ⟨hc, heq⟩ := checkedReplay_sound hs he
  cases ok
  refine ⟨rfl, heq, r.materialized_eq_eval hc, fun hdb => r.materialized_correct hc hdb, ?_⟩
  unfold Saved.version
  rw [h]
  exact checkedReplay_frontier he

theorem restore_order {saved next : Saved} {bs : List DBSP.Batch}
    (ok : r.restore saved bs = some next) :
    r.materialized next.cut.state = r.execute
      ((accepted saved.cut.frontier.committed (bs.map (restrictBatch r.plan))).foldl
        applyDB saved.cut.state.db) := by
  obtain ⟨_, he, hr, _, _⟩ := r.restore_correct ok
  rw [hr, he, replay_order, execute_eq_eval]

theorem resume_correct {start saved next : Saved} {xs ys : List DBSP.Batch}
    (first : r.restore start xs = some saved) (second : r.restore saved ys = some next) :
    next.cut = replay r.plan start.cut ((xs ++ ys).map (restrictBatch r.plan)) := by
  rw [(r.restore_correct second).2.1, (r.restore_correct first).2.1,
    DBSP.restore, List.map_append]

theorem publish_correct {saved next : Saved} {bs : List DBSP.Batch}
    (ok : r.restore saved bs = some next) (capacity : Nat) (w : Write) (old : Version) :
    publish capacity w old next.version = old ∨
    publish capacity w old next.version =
      ⟨r.plan, next.cut.frontier, r.plan.eval next.cut.state.db⟩ := by
  obtain ⟨hp, _, he, _, _⟩ := r.restore_correct ok
  unfold publish
  split
  · right
    unfold Saved.version DBSP.version
    rw [hp, ← he]
    rfl
  · exact Or.inl rfl

theorem publish_resumed {saved next : Saved} {bs : List DBSP.Batch}
    (ok : r.restore saved bs = some next) (capacity : Nat)
    (fits : next.version.rows.flatten.length ≤ capacity)
    (fresh : saved.version.frontier.committed.length < next.version.frontier.committed.length) :
    publish capacity .acknowledged saved.version next.version =
      ⟨r.plan, next.cut.frontier, r.plan.eval next.cut.state.db⟩ := by
  obtain ⟨hp, _, he, _, history⟩ := r.restore_correct ok
  unfold publish
  rw [if_pos (by simp only [bne_iff_ne, ne_eq, reduceCtorEq, not_false_eq_true,
    decide_eq_true_eq, Bool.and_eq_true, fits, fresh, history, and_self])]
  unfold Saved.version DBSP.version
  rw [hp, ← he]
  rfl

end SummonDB.OptimizationResult
