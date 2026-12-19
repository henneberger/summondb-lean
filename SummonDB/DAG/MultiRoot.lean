import SummonDB.DAG.Prune
import SummonDB.DAG.Validation
import SummonDB.DAG.Equivalence
import SummonDB.DAG.Replacement

namespace SummonDB.DAG

/-- Stable bottom-up node identifier matching `Expansion.rebuild`'s `g.length` convention.
In a graph `g`, the oldest node has id `0` (offset `g.length - 1`) and the head node has id `g.length - 1` (offset `0`). -/
abbrev NodeId := Nat

/-- Convert a relative offset in `g` to its stable bottom-up `NodeId`. -/
def offsetToId (g : Graph) (pos : Nat) : Option NodeId :=
  if pos < g.length then some (g.length - 1 - pos) else none

/-- Convert a stable bottom-up `NodeId` to its current offset in `g`. -/
def idToOffset (g : Graph) (id : NodeId) : Option Nat :=
  if id < g.length then some (g.length - 1 - id) else none

theorem offsetToId_lt {g : Graph} {pos : Nat} {id : NodeId}
    (h : offsetToId g pos = some id) : pos < g.length ∧ id < g.length := by
  unfold offsetToId at h
  split at h
  · rename_i hlt
    injection h with hid
    subst hid
    exact ⟨hlt, by change g.length - 1 - pos < g.length; omega⟩
  · cases h

theorem idToOffset_lt {g : Graph} {id : NodeId} {pos : Nat}
    (h : idToOffset g id = some pos) : id < g.length ∧ pos < g.length := by
  unfold idToOffset at h
  split at h
  · rename_i hlt
    injection h with hpos
    subst hpos
    exact ⟨hlt, by dsimp [NodeId] at *; omega⟩
  · cases h

theorem idToOffset_offsetToId {g : Graph} {pos : Nat} {id : NodeId}
    (h : offsetToId g pos = some id) : idToOffset g id = some pos := by
  unfold offsetToId at h
  split at h
  · rename_i hlt
    injection h with hid
    subst hid
    unfold idToOffset
    have hlt' : g.length - 1 - pos < g.length := by omega
    rw [if_pos hlt']
    congr 1
    omega
  · cases h

theorem offsetToId_idToOffset {g : Graph} {id : NodeId} {pos : Nat}
    (h : idToOffset g id = some pos) : offsetToId g pos = some id := by
  unfold idToOffset at h
  split at h
  · rename_i hlt
    injection h with hpos
    subst hpos
    unfold offsetToId
    dsimp [NodeId] at *
    rw [if_pos (by omega)]
    congr 1
    omega
  · cases h

theorem idToOffset_prepend (xs g : Graph) (id : NodeId) (h : id < g.length) :
    idToOffset (xs ++ g) id = some (g.length - 1 - id + xs.length) := by
  unfold idToOffset
  have hlen : (xs ++ g).length = xs.length + g.length := List.length_append
  have hid : Nat.lt id g.length := h
  have hlt : id < (xs ++ g).length := by
    change Nat.lt id (xs ++ g).length
    rw [hlen]
    exact Nat.lt_of_lt_of_le hid (Nat.le_add_left _ _)
  rw [if_pos hlt]
  apply congrArg some
  change (xs ++ g).length - 1 - (id : Nat) = g.length - 1 - (id : Nat) + xs.length
  rw [hlen]
  have hid' : 1 + (id : Nat) ≤ g.length := by
    rw [Nat.add_comm]
    exact Nat.succ_le_of_lt hid
  rw [Nat.sub_sub, Nat.sub_sub, Nat.add_comm xs.length g.length, Nat.sub_add_comm hid']

theorem offsetToId_prepend (xs g : Graph) (pos : Nat) (h : pos < g.length) :
    offsetToId (xs ++ g) (pos + xs.length) = offsetToId g pos := by
  unfold offsetToId
  have hlen : (xs ++ g).length = xs.length + g.length := List.length_append
  have hlt : pos + xs.length < (xs ++ g).length := by rw [hlen]; omega
  rw [if_pos hlt, if_pos h]
  apply congrArg some
  change (xs ++ g).length - 1 - (pos + xs.length) = g.length - 1 - pos
  rw [hlen]
  omega

theorem eval_at_id_prepend (db : DB) (xs g : Graph) (id : NodeId) (pos : Nat)
    (h : idToOffset g id = some pos) :
    ∃ pos', idToOffset (xs ++ g) id = some pos' ∧
      read (tables db (xs ++ g)) pos' = read (tables db g) pos := by
  unfold idToOffset at h
  split at h
  · rename_i hlt
    injection h with hpos
    refine ⟨pos + xs.length, ?_, read_append db xs g pos⟩
    rw [idToOffset_prepend xs g id hlt, hpos]
  · cases h

/-- Evaluate an ordered list of root offsets against the existing `tables` cache.
Preserves root order and repeated root multiplicity. -/
def evalRoots (db : DB) (g : Graph) (roots : List Nat) : List Table :=
  roots.map (read (tables db g))

theorem evalRoots_nil (db : DB) (g : Graph) : evalRoots db g [] = [] := rfl

theorem evalRoots_cons (db : DB) (g : Graph) (r : Nat) (rs : List Nat) :
    evalRoots db g (r :: rs) = read (tables db g) r :: evalRoots db g rs := rfl

theorem evalRoots_append (db : DB) (g : Graph) (rs₁ rs₂ : List Nat) :
    evalRoots db g (rs₁ ++ rs₂) = evalRoots db g rs₁ ++ evalRoots db g rs₂ := by
  simp [evalRoots]

theorem evalRoots_single (db : DB) (g : Graph) :
    evalRoots db g [0] = [DAG.eval db g] := rfl

theorem evalRoots_length (db : DB) (g : Graph) (roots : List Nat) :
    (evalRoots db g roots).length = roots.length := by
  simp [evalRoots]

theorem evalRoots_getElem? (db : DB) (g : Graph) (roots : List Nat) (k : Nat) :
    (evalRoots db g roots)[k]? = roots[k]?.map (read (tables db g)) := by
  simp [evalRoots]

theorem evalRoots_replicate (db : DB) (g : Graph) (k r : Nat) :
    evalRoots db g (List.replicate k r) = List.replicate k (read (tables db g) r) := by
  simp [evalRoots]

theorem evalRoots_prepend (db : DB) (xs ys : Graph) (roots : List Nat) :
    evalRoots db (xs ++ ys) (roots.map (· + xs.length)) = evalRoots db ys roots := by
  unfold evalRoots
  rw [List.map_map]
  apply List.map_congr_left
  intro r _
  exact read_append db xs ys r

theorem evalRoots_congr (db : DB) (g₁ g₂ : Graph) (roots : List Nat)
    (h : ∀ r ∈ roots, read (tables db g₁) r = read (tables db g₂) r) :
    evalRoots db g₁ roots = evalRoots db g₂ roots := by
  unfold evalRoots
  exact List.map_congr_left h

theorem evalRoots_prune (db : DB) (g : Graph) (roots : List Nat) :
    evalRoots db (prune g roots) roots = evalRoots db g roots := by
  apply evalRoots_congr
  intro r hr
  exact prune_correct db g roots r hr

theorem prune_length (g : Graph) (live : List Nat) :
    (prune g live).length = g.length := by
  induction g generalizing live with
  | nil => rfl
  | cons n g ih =>
    simp [prune, ih]

theorem prune_valid (g : Graph) (live : List Nat) (hv : valid g = true) :
    valid (prune g live) = true := by
  induction g generalizing live with
  | nil => rfl
  | cons n g ih =>
    simp only [valid, Bool.and_eq_true] at hv
    simp only [prune, valid, Bool.and_eq_true, prune_length]
    refine ⟨?_, ih _ hv.2⟩
    split
    · exact hv.1
    · rfl

/-- Ordered multi-root view over an existing `Graph = List Node`.
Supports ordered outputs, repeated roots, shared subgraphs, and empty root lists. -/
structure MultiRoot where
  graph : Graph
  roots : List Nat
  deriving Repr, DecidableEq

/-- Embed a single-root `Graph` as a `MultiRoot` with root `[0]`. -/
def MultiRoot.single (g : Graph) : MultiRoot := ⟨g, [0]⟩

/-- Empty multi-root graph with no nodes and no output roots. -/
def MultiRoot.empty : MultiRoot := ⟨[], []⟩

/-- Evaluate all roots of a `MultiRoot` in order using the shared `tables` cache. -/
def MultiRoot.eval (db : DB) (m : MultiRoot) : List Table :=
  evalRoots db m.graph m.roots

/-- A `MultiRoot` is valid when the underlying graph is valid and every root offset is in bounds. -/
def MultiRoot.valid (m : MultiRoot) : Bool :=
  DAG.valid m.graph && m.roots.all (· < m.graph.length)

/-- Semantic equivalence of ordered multi-root plans across all databases. -/
def MultiRoot.Equivalent (m₁ m₂ : MultiRoot) : Prop :=
  ∀ db, m₁.eval db = m₂.eval db

theorem MultiRoot.eval_single (db : DB) (g : Graph) :
    (MultiRoot.single g).eval db = [DAG.eval db g] := rfl

theorem MultiRoot.valid_empty : MultiRoot.empty.valid = true := rfl

theorem MultiRoot.equivalent_refl (m : MultiRoot) : MultiRoot.Equivalent m m :=
  fun _ => rfl

theorem MultiRoot.equivalent_symm {m₁ m₂ : MultiRoot} (h : MultiRoot.Equivalent m₁ m₂) :
    MultiRoot.Equivalent m₂ m₁ :=
  fun db => (h db).symm

theorem MultiRoot.equivalent_trans {m₁ m₂ m₃ : MultiRoot}
    (h₁ : MultiRoot.Equivalent m₁ m₂) (h₂ : MultiRoot.Equivalent m₂ m₃) :
    MultiRoot.Equivalent m₁ m₃ :=
  fun db => (h₁ db).trans (h₂ db)

theorem MultiRoot.equivalent_single_iff (g u : Graph) :
    MultiRoot.Equivalent (.single g) (.single u) ↔ DAG.Equivalent g u := by
  constructor
  · intro h db
    have hdb := h db
    simp only [MultiRoot.eval_single, List.cons.injEq, and_true] at hdb
    exact hdb
  · intro h db
    simp only [MultiRoot.eval_single, h db]

/-- Prepend new nodes to a `MultiRoot` while translating all root offsets to preserve outputs. -/
def MultiRoot.appendNodes (m : MultiRoot) (xs : Graph) : MultiRoot :=
  ⟨xs ++ m.graph, m.roots.map (· + xs.length)⟩

theorem MultiRoot.appendNodes_eval (db : DB) (m : MultiRoot) (xs : Graph) :
    (m.appendNodes xs).eval db = m.eval db :=
  evalRoots_prepend db xs m.graph m.roots

/-- Append an additional output root offset to the ordered root list. -/
def MultiRoot.addRoot (m : MultiRoot) (r : Nat) : MultiRoot :=
  ⟨m.graph, m.roots ++ [r]⟩

theorem MultiRoot.addRoot_eval (db : DB) (m : MultiRoot) (r : Nat) :
    (m.addRoot r).eval db = m.eval db ++ [read (tables db m.graph) r] := by
  simp [MultiRoot.addRoot, MultiRoot.eval, evalRoots]

/-- Prune nodes unreachable from any root in `m.roots`, preserving offsets and all root results. -/
def MultiRoot.prune (m : MultiRoot) : MultiRoot :=
  ⟨DAG.prune m.graph m.roots, m.roots⟩

theorem MultiRoot.prune_correct (db : DB) (m : MultiRoot) :
    m.prune.eval db = m.eval db :=
  evalRoots_prune db m.graph m.roots

theorem MultiRoot.prune_valid (m : MultiRoot) (hv : m.valid = true) :
    m.prune.valid = true := by
  simp only [MultiRoot.valid, Bool.and_eq_true] at hv ⊢
  refine ⟨DAG.prune_valid m.graph m.roots hv.1, ?_⟩
  simpa [MultiRoot.prune, prune_length] using hv.2

/-- Apply an existing `Expansion` to a `MultiRoot`, translating every output root through `Rebuild.translate`. -/
def MultiRoot.rebuild (r : Expansion) (atId : Option Nat) (m : MultiRoot) : MultiRoot :=
  let b := r.rebuild atId m.graph
  ⟨b.graph, m.roots.map b.translate⟩

theorem MultiRoot.rebuild_correct (r : Expansion) (atId : Option Nat) (db : DB) (m : MultiRoot) :
    (m.rebuild r atId).eval db = m.eval db := by
  unfold MultiRoot.rebuild MultiRoot.eval evalRoots
  rw [List.map_map]
  apply List.map_congr_left
  intro i _
  exact r.correct db atId m.graph i

end SummonDB.DAG
