import SummonDB.Rewrite.Expansion
import SummonDB.Metadata.Schema

namespace SummonDB.DAG

theorem node_schema_mapRefs (sources : Schemas) (n : Node) (f : Nat → Nat)
    (get : Nat → Option Schema) :
    (n.mapRefs f).schema sources get = n.schema sources (get ∘ f) := by
  cases n with
  | tableFunctionScan fn => cases fn <;> rfl
  | _ => rfl

theorem node_schema_congr (sources : Schemas) (n : Node) (a b : Nat → Option Schema)
    (h : ∀ i ∈ n.refs, a i = b i) :
    n.schema sources a = n.schema sources b := by
  cases n with
  | scan _ | values _ _ => rfl
  | tableFunctionScan fn => cases fn <;> rfl
  | filter _ i | project _ i | «calc» _ _ i | aggregate _ i | sort _ _ _ i
  | window _ i | exchange _ i | sortExchange _ _ i | uncollect _ _ i
  | snapshot _ _ _ i | tableSpool i | matchRows _ i | tableModify _ _ i =>
    dsimp only [Node.schema]
    rw [h i (.head _)]
  | join _ _ i j | union _ i j | intersect _ i j | minus _ i j
  | correlate _ _ _ i j | repeatUnion _ i j | asofJoin _ i j =>
    dsimp only [Node.schema]
    rw [h i (.head _), h j (.tail _ (.head _))]

theorem read_drop_tabulate {α : Type} [Inhabited α] (xs : List α) (k : Nat) :
    read (xs.drop k) 0 = read xs k := by
  induction xs generalizing k with
  | nil => cases k <;> rfl
  | cons _ xs ih =>
    cases k with
    | zero => rfl
    | succ k => exact ih k

theorem valid_drop (g : Graph) (k : Nat) (h : valid g = true) :
    valid (g.drop k) = true := by
  induction g generalizing k with
  | nil => simp [valid]
  | cons n g ih =>
    cases k with
    | zero => exact h
    | succ k =>
      simp only [valid, Bool.and_eq_true] at h
      exact ih k h.2

theorem all_drop {α : Type} (p : α → Bool) (xs : List α) (k : Nat)
    (h : xs.all p = true) : (xs.drop k).all p = true := by
  induction xs generalizing k with
  | nil => simp
  | cons x xs ih =>
    cases k with
    | zero => exact h
    | succ k =>
      simp only [List.all_cons, Bool.and_eq_true] at h
      exact ih k h.2

theorem prune_schema_local (sources : Schemas) (g : Graph) (live : List Nat)
    (hs : (tabulate (Node.schema sources) g).all Option.isSome = true) :
    (tabulate (Node.schema sources) (prune g live)).all Option.isSome = true ∧
      ∀ i ∈ live,
        read (tabulate (Node.schema sources) (prune g live)) i =
          read (tabulate (Node.schema sources) g) i := by
  induction g generalizing live with
  | nil =>
    simp [prune, tabulate]
  | cons n g ih =>
    simp only [tabulate, List.all_cons, Bool.and_eq_true] at hs
    rcases hs with ⟨hns, hgs⟩
    let keep := if 0 ∈ live then n else Node.values [] []
    let nextLive := (keep.refs ++ older live).dedup
    obtain ⟨hps, hpr⟩ := ih nextLive hgs
    have hkeep_eq : 0 ∈ live →
        keep.schema sources (read (tabulate (Node.schema sources) (prune g nextLive))) =
          n.schema sources (read (tabulate (Node.schema sources) g)) := by
      intro h0
      have hk : keep = n := if_pos h0
      rw [hk]
      apply node_schema_congr
      intro j hj
      apply hpr
      simp [nextLive, hk, hj]
    have hkeep_some :
        (keep.schema sources (read (tabulate (Node.schema sources) (prune g nextLive)))).isSome =
          true := by
      by_cases h0 : 0 ∈ live
      · rw [hkeep_eq h0]
        exact hns
      · have hk : keep = Node.values [] [] := if_neg h0
        simp [hk, Node.schema]
    refine ⟨?_, ?_⟩
    · simp only [prune, tabulate, List.all_cons, Bool.and_eq_true]
      exact ⟨hkeep_some, hps⟩
    · intro i hi
      cases i with
      | zero =>
        change keep.schema sources (read (tabulate (Node.schema sources) (prune g nextLive))) =
          n.schema sources (read (tabulate (Node.schema sources) g))
        exact hkeep_eq hi
      | succ i =>
        simp only [prune, tabulate, read_cons]
        apply hpr
        rw [List.mem_dedup, List.mem_append]
        exact .inr (List.mem_filterMap.mpr ⟨i + 1, hi, rfl⟩)


def Replacement.Typed (a : Replacement) (src : Schemas) (g : Graph) (n : Node) : Prop :=
  valid (a.nodes ++ g) ∧ a.output < (a.nodes ++ g).length ∧
  (tabulate (Node.schema src) (a.nodes ++ g)).all Option.isSome ∧
  read (tabulate (Node.schema src) (a.nodes ++ g)) a.output =
    n.schema src (read (tabulate (Node.schema src) g))

def Expansion.Typed (r : Expansion) : Prop :=
  ∀ src g n, valid (n :: g) → (tabulate (Node.schema src) (n :: g)).all Option.isSome →
    (r.apply g n).Typed src g n

theorem Replacement.keep_typed (src : Schemas) (g : Graph) (n : Node)
    (hv : valid (n :: g)) (hs : (tabulate (Node.schema src) (n :: g)).all Option.isSome) :
    (keep n).Typed src g n := ⟨hv, Nat.zero_lt_succ _, hs, rfl⟩

private theorem read_prefix (src : Schemas) (xs ys : Graph) (i : Nat) :
    read (tabulate (Node.schema src) (xs ++ ys)) (i + xs.length) =
    read (tabulate (Node.schema src) ys) i := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem Expansion.Typed.rebuild {r : Expansion} (hr : r.Typed) (atId : Option Nat) (src : Schemas)
    (g : Graph) (hv : valid g) (hs : (tabulate (Node.schema src) g).all Option.isSome) :
    let b := r.rebuild atId g
    valid b.graph ∧ (tabulate (Node.schema src) b.graph).all Option.isSome ∧
      ∀ i < g.length, b.translate i < b.graph.length ∧
        read (tabulate (Node.schema src) b.graph) (b.translate i) =
        read (tabulate (Node.schema src) g) i := by
  induction g with
  | nil => exact ⟨rfl, rfl, fun i hi => by cases hi⟩
  | cons n g ih =>
    simp only [valid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hv
    simp only [tabulate, List.all_cons, Bool.and_eq_true] at hs
    obtain ⟨vb, sb, tr⟩ := ih hv.2 hs.2
    let b := r.rebuild atId g
    let m := n.mapRefs b.translate
    let a := if atId.all (· == g.length) then r.apply b.graph m else Replacement.keep m
    have vm : valid (m :: b.graph) := by
      rw [valid, Bool.and_eq_true]
      refine ⟨?_, vb⟩
      simp only [m, Node.refs_map, List.all_map, List.all_eq_true, Function.comp_apply,
        decide_eq_true_eq]
      exact fun i hi => (tr i (hv.1 i hi)).1
    have sm : m.schema src (read (tabulate (Node.schema src) b.graph)) =
        n.schema src (read (tabulate (Node.schema src) g)) := by
      unfold m
      rw [node_schema_mapRefs]
      exact node_schema_congr _ _ _ _ fun i hi => (tr i (hv.1 i hi)).2
    have hms : (tabulate (Node.schema src) (m :: b.graph)).all Option.isSome := by
      rw [tabulate, List.all_cons, Bool.and_eq_true, sm]
      exact ⟨hs.1, sb⟩
    have typed : a.Typed src b.graph m := by
      unfold a
      split
      · exact hr src b.graph m vm hms
      · exact Replacement.keep_typed _ _ _ vm hms
    obtain ⟨va, ha, sa, ea⟩ := typed
    refine ⟨va, sa, ?_⟩
    intro i hi
    cases i with
    | zero => exact ⟨ha, ea.trans sm⟩
    | succ i =>
      obtain ⟨lt, eq⟩ := tr i (Nat.lt_of_succ_lt_succ hi)
      change b.translate i + a.nodes.length < (a.nodes ++ b.graph).length ∧ _
      rw [List.length_append, Nat.add_comm a.nodes.length]
      exact ⟨Nat.add_lt_add_right lt _, (read_prefix src a.nodes b.graph _).trans eq⟩

theorem validate_iff (src : Schemas) (g : Graph) (s : Schema) :
    validate src g = some s ↔ valid g ∧
      (tabulate (Node.schema src) g).all Option.isSome ∧
      read (tabulate (Node.schema src) g) 0 = some s := by
  unfold validate checkedSchemas
  cases hv : valid g <;> cases hs : (tabulate (Node.schema src) g).all Option.isSome <;>
    simp [hv, hs, guard, failure, -List.all_eq_true]

theorem Expansion.Typed.validate_apply {r : Expansion} (hr : r.Typed) (name : String) (atId : Option Nat)
    (src : Schemas) (g : Graph) (s : Schema) (h : validate src g = some s) :
    validate src ((r.toPass name atId).apply g) = some s := by
  cases g with
  | nil => exact h
  | cons n g =>
    obtain ⟨hv, hs, he⟩ := (validate_iff ..).mp h
    obtain ⟨vb, sb, tr⟩ := hr.rebuild atId src _ hv hs
    let b := r.rebuild atId (n :: g)
    apply (validate_iff ..).mpr
    change valid (b.graph.drop (b.translate 0)) ∧ _
    refine ⟨valid_drop _ _ vb, ?_, ?_⟩
    · simp only [Pass.apply, MultiRoot.first, MultiRoot.single, MultiRoot.rebuild, Expansion.toPass, List.map_cons, List.map_nil, tabulate_drop]
      exact all_drop _ _ _ sb
    · simp only [Pass.apply, MultiRoot.first, MultiRoot.single, MultiRoot.rebuild, Expansion.toPass, List.map_cons, List.map_nil, tabulate_drop, read_drop_tabulate]
      exact (tr 0 (Nat.zero_lt_succ _)).2.trans he

theorem step_validate (r : Pass) (src : Schemas) (g : Graph) (s : Schema)
    (h : validate src (r.apply g) = some s) :
    validate src (step r g) = some s := by
  obtain ⟨hv, hs, he⟩ := (validate_iff ..).mp h
  obtain ⟨sp, ep⟩ := prune_schema_local src _ [0] hs
  have vp := prune_valid _ [0] hv
  have hn : 0 < (r.apply g).length := by
    cases hx : r.apply g with
    | nil => rw [hx] at he; contradiction
    | cons => simp
  rw [step_eq, if_pos (by simp [MultiRoot.valid, MultiRoot.single, vp, prune_length, hn])]
  exact (validate_iff ..).mpr ⟨vp, sp, (ep 0 (by simp)).trans he⟩

end SummonDB.DAG
