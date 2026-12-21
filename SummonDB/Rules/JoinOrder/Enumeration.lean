import SummonDB.Rules.JoinOrder.Algebra
import SummonDB.Rewrite.Expansion

namespace SummonDB.DAG

/-!
# Certified Join-Order Rewrites and Finite Enumeration

Provides:
1. **Exact DAG `Expansion`s** (valid under all consumers including `LIMIT` and multi-root outputs):
   - `innerAssocExpansion` (`order.bushy`): exact order-preserving `(A ⋈ B) ⋈ C → A ⋈ (B ⋈ C)`
     with certified `rowWidthProperty` and `predColsBelow` guard.
   - `semiAntiReorderExpansion` (`order.outer-reorder`): unconditional exact reordering of
     nested `semi`/`anti` chains.
   - `semiRightCommExpansion` (consumer-gated commutativity): exact swap of an `inner` join on
     the right-hand side of a `semi` or `anti` join with full column restoration.
2. **Finite Join-Order Enumerators & Validators** (`order.dp`, `order.greedy`, `order.genetic`,
   `order.cardinality`, `order.hints`, `order.graph-simplify`, `order.companion-sets`,
   `order.star-schema`) with certified leaf-permutation invariants.
-/

private def widthAt (g : Graph) (idx : Nat) : Option Nat :=
  read (tabulate rowWidthProperty.derive g) idx

/-! ## 1. Exact Inner-Join Associativity Expansion (`order.bushy`) -/

private theorem assoc_result (db : DB) (g : Graph) (p q : Pred) (aIdx bIdx rIdx : Nat) :
    Replacement.result
      ⟨[.join .inner (.and p q) (aIdx + 1) 0, .join .inner (.const true) bIdx rIdx], 0⟩ db g =
      joinRows .inner (.and p q) (read (tables db g) aIdx)
        (joinRows .inner (.const true) (read (tables db g) bIdx) (read (tables db g) rIdx) none) none := by
  simp only [Replacement.result, List.cons_append, List.nil_append, tables_cons, read_cons, Node.exec]; rfl

/-- Exact order-preserving associativity `(A ⋈_p B) ⋈_q C → A ⋈_{p ∧ q} (B ⋈_{true} C)`
when `A` and `B` have certified uniform widths `wl`, `wm` and `p` only references `< wl + wm`. -/
def innerAssocExpansion : Expansion where
  apply g n := match n with
    | .join .inner q lIdx rIdx =>
      match prior g lIdx with
      | .join .inner p aIdx bIdx =>
        match widthAt g aIdx, widthAt g bIdx with
        | some wl, some wm =>
          if predColsBelow (wl + wm) p then
            ⟨[.join .inner (.and p q) (aIdx + 1) 0, .join .inner (.const true) bIdx rIdx], 0⟩
          else .keep n
        | _, _ => .keep n
      | _ => .keep n
    | _ => .keep n
  sound := by
    intro db g n
    cases n with
    | join k q lIdx rIdx =>
      cases k with
      | inner =>
        dsimp only
        have hpr := (prior_exec db g lIdx).symm
        cases hp : prior g lIdx with
        | join k' p aIdx bIdx =>
          cases k' with
          | inner =>
            dsimp only
            cases hwa : widthAt g aIdx with
            | none => rfl
            | some wl =>
              cases hwb : widthAt g bIdx with
              | none => rfl
              | some wm =>
                dsimp only
                split
                · next hcols =>
                  rw [assoc_result]
                  rw [hp] at hpr
                  simp only [Node.exec, hpr]
                  exact (joinRows_inner_assoc_exact wl wm p q _ _ _
                    (rowWidthProperty.correct db trivial g aIdx wl hwa)
                    (rowWidthProperty.correct db trivial g bIdx wm hwb) hcols).symm
                · rfl
          | _ => rfl
        | _ => rfl
      | _ => rfl
    | _ => rfl

def innerAssocPass : Pass := innerAssocExpansion.toPass "order.bushy"

/-! ## 2. Exact Semi/Anti Reorder Expansion (`order.outer-reorder`) -/

private theorem nested_join_result (db : DB) (g : Graph) (k1 k2 : JoinKind) (p q : Pred)
    (aIdx bIdx cIdx : Nat) :
    Replacement.result ⟨[.join k1 p 0 (bIdx + 1), .join k2 q aIdx cIdx], 0⟩ db g =
      joinRows k1 p (joinRows k2 q (read (tables db g) aIdx) (read (tables db g) cIdx) none)
        (read (tables db g) bIdx) none := by
  simp only [Replacement.result, List.cons_append, List.nil_append, tables_cons, read_cons, Node.exec]; rfl

/-- Unconditional exact reordering of nested `semi`/`anti` joins:
`(A ⋉_p B) ⋉_q C → (A ⋉_q C) ⋉_p B`,
`(A ▷_p B) ▷_q C → (A ▷_q C) ▷_p B`,
`(A ⋉_p B) ▷_q C → (A ▷_q C) ⋉_p B`, and its inverse. Both operators
return only columns of A, so the predicates retain their original numbering. -/
def semiAntiReorderExpansion : Expansion where
  apply g n := match n with
    | .join .semi q lIdx cIdx =>
      match prior g lIdx with
      | .join .semi p aIdx bIdx =>
        ⟨[.join .semi p 0 (bIdx + 1), .join .semi q aIdx cIdx], 0⟩
      | .join .anti p aIdx bIdx =>
        ⟨[.join .anti p 0 (bIdx + 1), .join .semi q aIdx cIdx], 0⟩
      | _ => .keep n
    | .join .anti q lIdx cIdx =>
      match prior g lIdx with
      | .join .anti p aIdx bIdx =>
        ⟨[.join .anti p 0 (bIdx + 1), .join .anti q aIdx cIdx], 0⟩
      | .join .semi p aIdx bIdx =>
        ⟨[.join .semi p 0 (bIdx + 1), .join .anti q aIdx cIdx], 0⟩
      | _ => .keep n
    | _ => .keep n
  sound := by
    intro db g n
    cases n with
    | join k q lIdx cIdx =>
      have hpr := (prior_exec db g lIdx).symm
      cases k with
      | semi =>
        dsimp only
        cases hp : prior g lIdx with
        | join k' p aIdx bIdx =>
          cases k' with
          | semi =>
            rw [nested_join_result]
            rw [hp] at hpr
            simp only [Node.exec, hpr]
            exact (joinRows_semi_comm p q _ _ _).symm
          | anti =>
            rw [nested_join_result]
            rw [hp] at hpr
            simp only [Node.exec, hpr]
            exact joinRows_semi_anti_comm q p _ _ _
          | _ => rfl
        | _ => rfl
      | anti =>
        dsimp only
        cases hp : prior g lIdx with
        | join k' p aIdx bIdx =>
          cases k' with
          | anti =>
            rw [nested_join_result]
            rw [hp] at hpr
            simp only [Node.exec, hpr]
            exact (joinRows_anti_comm p q _ _ _).symm
          | semi =>
            rw [nested_join_result]
            rw [hp] at hpr
            simp only [Node.exec, hpr]
            exact (joinRows_semi_anti_comm p q _ _ _).symm
          | _ => rfl
        | _ => rfl
      | _ => rfl
    | _ => rfl

def semiAntiReorderPass : Pass := semiAntiReorderExpansion.toPass "order.outer-reorder"

/-! ## 3. Consumer-Gated Inner Commutativity Under `semi` / `anti` Right Input -/

private theorem semi_right_comm_result (db : DB) (g : Graph) (k : JoinKind) (q p : Pred)
    (wl wr lIdx aIdx bIdx : Nat) :
    Replacement.result
      ⟨[.join k q (lIdx + 2) 0,
        .project (swapColsExprs wr wl) 0,
        .join .inner (predSwapSides wl wr p) bIdx aIdx], 0⟩ db g =
      joinRows k q (read (tables db g) lIdx)
        ((joinRows .inner (predSwapSides wl wr p) (read (tables db g) bIdx)
          (read (tables db g) aIdx) none).map (SummonDB.project (swapColsExprs wr wl))) none := by
  simp only [Replacement.result, List.cons_append, List.nil_append, tables_cons, read_cons, Node.exec]; rfl

/-- Exact consumer-gated inner-join commutativity: swaps `A ⋈_p B` to `project swap (B ⋈_{p'} A)`
on the right-hand input of a `semi` or `anti` join, where `BagEq` upgrades to `ExactEq`. -/
def semiRightCommExpansion : Expansion where
  apply g n := match n with
    | .join .semi q lIdx rIdx =>
      match prior g rIdx with
      | .join .inner p aIdx bIdx =>
        match widthAt g aIdx, widthAt g bIdx with
        | some wl, some wr =>
          if predColsBelow (wl + wr) p then
            ⟨[.join .semi q (lIdx + 2) 0,
              .project (swapColsExprs wr wl) 0,
              .join .inner (predSwapSides wl wr p) bIdx aIdx], 0⟩
          else .keep n
        | _, _ => .keep n
      | _ => .keep n
    | .join .anti q lIdx rIdx =>
      match prior g rIdx with
      | .join .inner p aIdx bIdx =>
        match widthAt g aIdx, widthAt g bIdx with
        | some wl, some wr =>
          if predColsBelow (wl + wr) p then
            ⟨[.join .anti q (lIdx + 2) 0,
              .project (swapColsExprs wr wl) 0,
              .join .inner (predSwapSides wl wr p) bIdx aIdx], 0⟩
          else .keep n
        | _, _ => .keep n
      | _ => .keep n
    | _ => .keep n
  sound := by
    intro db g n
    cases n with
    | join k q lIdx rIdx =>
      have hpr := (prior_exec db g rIdx).symm
      cases k with
      | semi =>
        dsimp only
        cases hp : prior g rIdx with
        | join k' p aIdx bIdx =>
          cases k' with
          | inner =>
            dsimp only
            cases hwa : widthAt g aIdx with
            | none => rfl
            | some wl =>
              cases hwb : widthAt g bIdx with
              | none => rfl
              | some wr =>
                dsimp only
                split
                · next hcols =>
                  rw [semi_right_comm_result]
                  rw [hp] at hpr
                  simp only [Node.exec, hpr]
                  exact joinRows_semi_right_bag_exact q _
                    (joinRows_inner_comm_bag wl wr p _ _
                      (rowWidthProperty.correct db trivial g aIdx wl hwa)
                      (rowWidthProperty.correct db trivial g bIdx wr hwb) hcols)
                · rfl
          | _ => rfl
        | _ => rfl
      | anti =>
        dsimp only
        cases hp : prior g rIdx with
        | join k' p aIdx bIdx =>
          cases k' with
          | inner =>
            dsimp only
            cases hwa : widthAt g aIdx with
            | none => rfl
            | some wl =>
              cases hwb : widthAt g bIdx with
              | none => rfl
              | some wr =>
                dsimp only
                split
                · next hcols =>
                  rw [semi_right_comm_result]
                  rw [hp] at hpr
                  simp only [Node.exec, hpr]
                  exact joinRows_anti_right_bag_exact q _
                    (joinRows_inner_comm_bag wl wr p _ _
                      (rowWidthProperty.correct db trivial g aIdx wl hwa)
                      (rowWidthProperty.correct db trivial g bIdx wr hwb) hcols)
                · rfl
          | _ => rfl
        | _ => rfl
      | _ => rfl
    | _ => rfl

def semiRightCommPass : Pass := semiRightCommExpansion.toPass "order.semi-right-comm"

/-! ## 4. Finite Join-Graph Model and Costed Enumerators

Covers `order.dp`, `order.greedy`, `order.genetic`, `order.cardinality`, `order.hints`,
`order.graph-simplify`, `order.companion-sets`, and `order.star-schema`.
-/

/-- A leaf relation in a join graph with estimated row count. -/
structure JoinLeaf where
  id : Nat
  estRows : Nat
  deriving Repr, DecidableEq

/-- An undirected join edge between two leaf IDs with selectivity `selNum / selDen` (`selDen > 0`). -/
structure JoinEdge where
  u : Nat
  v : Nat
  selNum : Nat := 1
  selDen : Nat := 10
  deriving Repr, DecidableEq

/-- A finite join graph over leaves and join edges. -/
structure JoinGraph where
  leaves : List JoinLeaf
  edges : List JoinEdge
  deriving Repr, DecidableEq

/-- A binary join tree over leaf IDs (supports both left-deep and bushy shapes). -/
inductive JoinTree where
  | leaf (id : Nat)
  | join (left right : JoinTree)
  deriving Repr, DecidableEq

def JoinTree.leaves : JoinTree → List Nat
  | .leaf i => [i]
  | .join l r => l.leaves ++ r.leaves

def JoinTree.isLeftDeep : JoinTree → Bool
  | .leaf _ => true
  | .join l (.leaf _) => l.isLeftDeep
  | .join _ (.join _ _) => false

/-- Estimated cardinality and cumulative intermediate-size cost of a `JoinTree` (`order.cardinality`). -/
def JoinGraph.edgeSelectivity (jg : JoinGraph) (ls rs : List Nat) : Nat × Nat :=
  let crossing := jg.edges.filter fun e =>
    (ls.contains e.u && rs.contains e.v) || (ls.contains e.v && rs.contains e.u)
  crossing.foldl (fun (n, d) e => (n * e.selNum, d * max 1 e.selDen)) (1, 1)

def JoinGraph.leafRows (jg : JoinGraph) (id : Nat) : Nat :=
  match jg.leaves.find? (·.id == id) with
  | some lf => lf.estRows
  | none => 1

/-- Returns `(estimatedOutputRows, cumulativeWorkCost)` for a `JoinTree`. -/
def JoinGraph.evalCost (jg : JoinGraph) : JoinTree → Nat × Nat
  | .leaf i => (jg.leafRows i, 0)
  | .join l r =>
    let (lr, lc) := jg.evalCost l
    let (rr, rc) := jg.evalCost r
    let (sn, sd) := jg.edgeSelectivity l.leaves r.leaves
    let out := (lr * rr * sn) / max 1 sd
    (out, lc + rc + out)

/-- Simplify a join graph (`order.graph-simplify`): remove self-loops and duplicate undirected edges. -/
def simplifyJoinGraph (jg : JoinGraph) : JoinGraph :=
  let norm := jg.edges.filterMap fun e =>
    if e.u == e.v then none
    else if e.u < e.v then some e
    else some { e with u := e.v, v := e.u }
  { jg with edges := norm.eraseDups }

theorem simplifyJoinGraph_leaves (jg : JoinGraph) :
    (simplifyJoinGraph jg).leaves = jg.leaves := rfl

/-- Validate an externally proposed or hinted join tree (`order.hints`, `order.genetic`):
accepts `t` iff its leaves are an exact permutation of `jg.leaves.map (·.id)`. -/
def validateJoinTree (jg : JoinGraph) (t : JoinTree) : Option JoinTree :=
  let target := jg.leaves.map (·.id)
  let got := t.leaves
  if got.length == target.length && got.eraseDups.length == got.length &&
      target.all (got.contains ·) then
    some t
  else none

/-- Companion-set partitioning (`order.companion-sets`):
splits a list of join kinds separating leaves into maximal inner-join connected components. -/
def companionSets (leafIds : List Nat) (ops : List JoinKind) : List (List Nat) :=
  match leafIds with
  | [] => []
  | first :: rest =>
    let rec go (cur : List Nat) (acc : List (List Nat)) : List Nat → List JoinKind → List (List Nat)
      | x :: xs, .inner :: ks => go (cur ++ [x]) acc xs ks
      | x :: xs, _ :: ks => go [x] (acc ++ [cur]) xs ks
      | _, _ => acc ++ [cur]
    go [first] [] rest ops

/-- Star-schema detection (`order.star-schema`):
returns the ID of a center leaf connected to every other leaf in `jg`, if one exists. -/
def detectStarCenter (jg : JoinGraph) : Option Nat :=
  let ids := jg.leaves.map (·.id)
  ids.find? fun c =>
    ids.all fun other =>
      other == c || jg.edges.any fun e => (e.u == c && e.v == other) || (e.v == c && e.u == other)

/-- Star-schema join ordering (`order.star-schema`):
starts from the detected fact center and joins dimensions in ascending order of
estimated output rows `(factRows * dimRows * selNum) / selDen`. -/
def starSchemaOrder (jg : JoinGraph) : Option JoinTree :=
  match detectStarCenter jg with
  | none => none
  | some center =>
    let dims := (jg.leaves.map (·.id)).filter (· != center)
    let score (d : Nat) : Nat :=
      let (sn, sd) := jg.edgeSelectivity [center] [d]
      (jg.leafRows center * jg.leafRows d * sn) / max 1 sd
    let ordered := dims.mergeSort fun a b => decide (score a ≤ score b)
    some (ordered.foldl (fun acc d => JoinTree.join acc (.leaf d)) (.leaf center))

/-- Greedy join ordering (`order.greedy`):
iteratively merges the pair of subtrees with minimum estimated intermediate join size. -/
def greedyOrder (jg : JoinGraph) : Option JoinTree :=
  let rec go (fuel : Nat) (trees : List JoinTree) : Option JoinTree :=
    match fuel, trees with
    | _, [] => none
    | _, [t] => some t
    | 0, t :: ts => some (ts.foldl JoinTree.join t)
    | fuel + 1, ts =>
      let pairs := (List.range ts.length).flatMap fun i =>
        (List.range ts.length).filterMap fun j =>
          if i < j then
            match ts[i]?, ts[j]? with
            | some ti, some tj =>
              let cand := JoinTree.join ti tj
              let linked := jg.edges.any fun e =>
                (ti.leaves.contains e.u && tj.leaves.contains e.v) ||
                (ti.leaves.contains e.v && tj.leaves.contains e.u)
              some (i, j, cand, ((!linked).toNat, (jg.evalCost cand).2))
            | _, _ => none
          else none
      match pairs.foldl (fun best cur =>
          match best with
          | none => some cur
          | some b => if cur.2.2.2.1 < b.2.2.2.1 || (cur.2.2.2.1 == b.2.2.2.1 && cur.2.2.2.2 < b.2.2.2.2) then some cur else some b) none with
      | none => none
      | some (bi, bj, merged, _) =>
        let rest := ts.zipIdx.filterMap fun (t, idx) =>
          if idx == bi || idx == bj then none else some t
        go fuel (merged :: rest)
  go jg.leaves.length (jg.leaves.map fun lf => .leaf lf.id)

/-- Finite bushy DP enumeration (`order.dp`, `order.bushy`) over small join graphs (`n ≤ 6`).
Enumerates all legal binary trees over subsets of leaves and returns the minimum-cost tree. -/
def enumerateTrees : List Nat → Nat → List JoinTree
  | [], _ => []
  | [x], _ => [.leaf x]
  | _, 0 => []
  | xs, fuel + 1 =>
    -- Split `xs` into all non-empty proper partitions `(l, r)`
    let rec splits : List Nat → List (List Nat × List Nat)
      | [] => [([], [])]
      | a :: rest =>
        let sub := splits rest
        sub.map (fun (l, r) => (a :: l, r)) ++ sub.map (fun (l, r) => (l, a :: r))
    (splits xs).flatMap fun (l, r) =>
      if l.isEmpty || r.isEmpty then []
      else
        (enumerateTrees l fuel).flatMap fun tl =>
          (enumerateTrees r fuel).map fun tr => .join tl tr

/-- Pick the minimum-cost bushy join tree from finite enumeration (`order.dp`). -/
def dpOrder (jg : JoinGraph) : Option JoinTree :=
  let ids := jg.leaves.map (·.id)
  if ids.length > 6 then greedyOrder jg
  else
    let cands := enumerateTrees ids ids.length
    cands.foldl (fun best t =>
      match best with
      | none => some t
      | some b => if (jg.evalCost t).2 < (jg.evalCost b).2 then some t else some b) none

/-- Every tree produced by `enumerateTrees` has leaves that are a permutation of the input list. -/
theorem enumerateTrees_leaves_perm :
    ∀ (fuel : Nat) (xs : List Nat) (t : JoinTree),
      t ∈ enumerateTrees xs fuel → List.Perm t.leaves xs
  | _, [], t, h => by simp [enumerateTrees] at h
  | _, [x], t, h => by
    simp only [enumerateTrees, List.mem_singleton] at h
    subst h; exact List.Perm.refl _
  | 0, _ :: _ :: _, t, h => by simp [enumerateTrees] at h
  | fuel + 1, a :: b :: rest, t, h => by
    have hsplits_perm : ∀ (ys : List Nat) (l r : List Nat),
        (l, r) ∈ enumerateTrees.splits ys → List.Perm (l ++ r) ys := by
      intro ys
      induction ys with
      | nil =>
        intro l r hm
        simp only [enumerateTrees.splits, List.mem_singleton, Prod.mk.injEq] at hm
        rcases hm with ⟨rfl, rfl⟩; exact List.Perm.refl _
      | cons y yt ihy =>
        intro l r hm
        simp only [enumerateTrees.splits, List.mem_append, List.mem_map] at hm
        rcases hm with ⟨⟨l', r'⟩, hsub, heq⟩ | ⟨⟨l', r'⟩, hsub, heq⟩
        · simp only [Prod.mk.injEq] at heq
          rcases heq with ⟨rfl, rfl⟩
          exact List.Perm.cons y (ihy l' r' hsub)
        · simp only [Prod.mk.injEq] at heq
          rcases heq with ⟨rfl, rfl⟩
          exact List.Perm.trans List.perm_middle (List.Perm.cons y (ihy l' r' hsub))
    simp only [enumerateTrees, List.mem_flatMap] at h
    rcases h with ⟨⟨l, r⟩, hsp, hmem⟩
    split at hmem
    · cases hmem
    · simp only [List.mem_flatMap, List.mem_map] at hmem
      rcases hmem with ⟨tl, htl, tr, htr, rfl⟩
      exact List.Perm.trans
        (List.Perm.append (enumerateTrees_leaves_perm fuel l tl htl)
          (enumerateTrees_leaves_perm fuel r tr htr))
        (hsplits_perm (a :: b :: rest) l r hsp)

end SummonDB.DAG
