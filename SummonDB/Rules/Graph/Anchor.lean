import SummonDB.Rules.Graph.BoundedReuse
import SummonDB.Rewrite.Registry.Core

namespace SummonDB.Rules.Graph.Anchor
open SummonDB.DAG
open SummonDB.Rules.Graph.Pruning
open SummonDB.Rules.Graph.BoundedReuse

/-! ## Anchor Constant Extraction & 1-Hop Edge Specialization (`graph.anchor`, `graph.id-seek`) -/

private def seedColConsts (w : Nat) (pSeed : Pred) : List (Nat × Cell) :=
  pSeed.conjuncts.filterMap fun c =>
    match c with
    | .eq (.col k) (.lit v) | .eq (.lit v) (.col k) =>
      if k < w && v != .null then some (k, v) else none
    | _ => none

private theorem seedColConsts_sound (w : Nat) (pSeed : Pred) (a : Row)
    (hseed : test pSeed a = true) :
    ∀ kv ∈ seedColConsts w pSeed, kv.1 < w ∧ kv.2 ≠ .null ∧ Row.atCol a kv.1 = kv.2 := by
  intro kv hkv
  simp only [seedColConsts, List.mem_filterMap] at hkv
  rcases hkv with ⟨c, hc, hsome⟩
  have hct : test c a = true := by
    have hall : pSeed.conjuncts.all (fun x => test x a) = true := by
      have : ∀ p : Pred, p.conjuncts.all (fun x => test x a) = test p a := by
        intro p; induction p with
        | and x y ihx ihy => simp [Pred.conjuncts, ihx, ihy, test_and]
        | _ => simp [Pred.conjuncts]
      rw [this]; exact hseed
    exact List.all_eq_true.mp hall c hc
  cases c with
  | eq e1 e2 =>
    have heq := (Pred.eq_spec a e1 e2).mp ((testTrue_iff _ a).mp hct)
    cases e1 with
    | col k =>
      cases e2 with
      | lit v =>
        dsimp only at hsome
        split at hsome
        · next hcond =>
          simp only [Option.some.injEq] at hsome
          subst hsome
          simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hcond
          exact ⟨hcond.1, hcond.2, heq.2⟩
        · cases hsome
      | _ => simp at hsome
    | lit v =>
      cases e2 with
      | col k =>
        dsimp only at hsome
        split at hsome
        · next hcond =>
          simp only [Option.some.injEq] at hsome
          subst hsome
          simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hcond
          exact ⟨hcond.1, hcond.2, heq.2.symm⟩
        · cases hsome
      | _ => simp at hsome
    | _ => simp at hsome
  | _ => simp at hsome

private def andList : List Pred → Pred
  | [] => .const true
  | [p] => p
  | p :: ps => .and p (andList ps)

private theorem test_andList (r : Row) :
    ∀ ps : List Pred, test (andList ps) r = ps.all (fun p => test p r)
  | [] => rfl
  | [p] => by simp [andList]
  | p :: q :: ps => by
    simp only [andList, test_and, List.all_cons]
    exact congrArg (test p r && ·) (test_andList r (q :: ps))

private def deriveAnchorEdgeList (w : Nat) (pSeed cond : Pred) : List Pred :=
  let consts := seedColConsts w pSeed
  cond.conjuncts.filterMap fun c =>
    match c with
    | .eq (.col i) (.col j) =>
      if i < w && w ≤ j then
        (consts.find? (fun kv => kv.1 == i)).map fun kv => .eq (.col (j - w)) (.lit kv.2)
      else if j < w && w ≤ i then
        (consts.find? (fun kv => kv.1 == j)).map fun kv => .eq (.col (i - w)) (.lit kv.2)
      else none
    | _ => none

/-- Derive edge-side equality filters from seed constant bindings and cross-column equalities
in `cond` relative to seed width `w`. -/
def deriveAnchorEdgePred (w : Nat) (pSeed cond : Pred) : Option Pred :=
  match deriveAnchorEdgeList w pSeed cond with
  | [] => none
  | ps => some (andList ps)

theorem deriveAnchorEdgePred_sound (w : Nat) (pSeed cond pAnchor : Pred)
    (hder : deriveAnchorEdgePred w pSeed cond = some pAnchor)
    (a b : Row) (ha : a.length = w) (hseed : test pSeed a = true)
    (hcond : test cond (a ++ b) = true) :
    test pAnchor b = true := by
  unfold deriveAnchorEdgePred at hder
  cases hlist : deriveAnchorEdgeList w pSeed cond with
  | nil => simp [hlist] at hder
  | cons hd tl =>
    simp only [hlist, Option.some.injEq] at hder
    subst hder
    rw [test_andList, List.all_eq_true]
    intro p hp
    rw [← hlist] at hp
    unfold deriveAnchorEdgeList at hp
    set consts := seedColConsts w pSeed
    rcases List.mem_filterMap.mp hp with ⟨c, hc, hsome⟩
    have hct : test c (a ++ b) = true := by
      have hall : cond.conjuncts.all (fun x => test x (a ++ b)) = true := by
        have : ∀ q : Pred, q.conjuncts.all (fun x => test x (a ++ b)) = test q (a ++ b) := by
          intro q; induction q with
          | and x y ihx ihy => simp [Pred.conjuncts, ihx, ihy, test_and]
          | _ => simp [Pred.conjuncts]
        rw [this]; exact hcond
      exact List.all_eq_true.mp hall c hc
    cases c with
    | eq e1 e2 =>
      cases e1 with
      | col i =>
        cases e2 with
        | col j =>
          have heq := (Pred.eq_spec (a ++ b) (.col i) (.col j)).mp ((testTrue_iff _ _).mp hct)
          dsimp only at hsome
          by_cases h1 : (decide (i < w) && decide (w ≤ j)) = true
          · rw [if_pos h1] at hsome
            simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
            cases hfind : consts.find? (fun kv => kv.1 == i) with
            | none => simp [hfind] at hsome
            | some kv =>
              simp only [hfind, Option.map_some', Option.some.injEq] at hsome
              subst hsome
              have hmem := List.mem_of_find?_eq_some hfind
              have hkvi : kv.1 = i := eq_of_beq (by simpa using List.find?_some hfind)
              obtain ⟨_, hnn, hval⟩ := seedColConsts_sound w pSeed a hseed kv hmem
              rw [hkvi] at hval
              have hleft : Row.atCol (a ++ b) i = kv.2 := by
                simp only [Row.atCol, List.getElem?_append_left (ha ▸ h1.1)]
                exact hval
              have hright : Row.atCol (a ++ b) j = Row.atCol b (j - w) := by
                simp only [Row.atCol, List.getElem?_append_right (ha ▸ h1.2), ha]
              have hbj : Row.atCol b (j - w) = kv.2 := by
                have h2 : Row.atCol (a ++ b) i = Row.atCol (a ++ b) j := heq.2
                rw [← hright, ← h2, hleft]
              simp [test, Pred.eval, Expr.eval, Cell.sqlEq, hbj, hnn, Truth.accept]
          · rw [if_neg h1] at hsome
            by_cases h2 : (decide (j < w) && decide (w ≤ i)) = true
            · rw [if_pos h2] at hsome
              simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
              cases hfind : consts.find? (fun kv => kv.1 == j) with
              | none => simp [hfind] at hsome
              | some kv =>
                simp only [hfind, Option.map_some', Option.some.injEq] at hsome
                subst hsome
                have hmem := List.mem_of_find?_eq_some hfind
                have hkvj : kv.1 = j := eq_of_beq (by simpa using List.find?_some hfind)
                obtain ⟨_, hnn, hval⟩ := seedColConsts_sound w pSeed a hseed kv hmem
                rw [hkvj] at hval
                have hright : Row.atCol (a ++ b) j = kv.2 := by
                  simp only [Row.atCol, List.getElem?_append_left (ha ▸ h2.1)]
                  exact hval
                have hleft : Row.atCol (a ++ b) i = Row.atCol b (i - w) := by
                  simp only [Row.atCol, List.getElem?_append_right (ha ▸ h2.2), ha]
                have hbi : Row.atCol b (i - w) = kv.2 := by
                  have h3 : Row.atCol (a ++ b) i = Row.atCol (a ++ b) j := heq.2
                  rw [← hleft, h3, hright]
                simp [test, Pred.eval, Expr.eval, Cell.sqlEq, hbi, hnn, Truth.accept]
            · rw [if_neg h2] at hsome; cases hsome
        | _ => simp at hsome
      | _ => simp at hsome
    | _ => simp at hsome

private theorem joinRows_inner_anchor_filter (cond pAnchor : Pred) (seed links : Table)
    (himp : ∀ a ∈ seed, ∀ b ∈ links, test cond (a ++ b) = true → test pAnchor b = true) :
    joinRows .inner cond seed (links.filter (test pAnchor)) =
      joinRows .inner cond seed links := by
  simp only [joinRows]
  induction seed with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.flatMap_cons, List.filter_append]
    rw [ih (fun x hx => himp x (List.mem_cons_of_mem a hx))]
    congr 1
    have ha := himp a (List.mem_cons_self ..)
    clear ih himp
    induction links with
    | nil => rfl
    | cons b bs ihb =>
      simp only [List.filter_cons, List.map_cons]
      have hab := ha b (List.mem_cons_self ..)
      have hbs := ihb (fun x hx => ha x (List.mem_cons_of_mem b hx))
      cases hp : test pAnchor b with
      | true =>
        simp only [↓reduceIte, List.map_cons, List.filter_cons, hbs]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hcf : test cond (a ++ b) = false := by
          cases hc : test cond (a ++ b) with
          | false => rfl
          | true =>
            have := hab hc
            rw [hp] at this
            cases this
        simp [hcf, hbs]

/-- 1-hop anchor edge specialization (`graph.anchor` / `graph.id-seek`):
when `spec.limit = 1` and the seed producer has a guaranteed constant anchor predicate
(from `rowPredProperty`), derive the implied edge-side equality filter and push it onto
the edge producer `j` without mutating any shared consumer of `j`. -/
def anchorEdgeSpecializeRule : Expansion where
  apply g n := match n with
    | .repeatUnion spec i j =>
      if spec.limit != 1 then .keep n
      else
        let facts := rowWidthProperty.prod rowPredProperty
        let cache := tabulate facts.derive g
        let seedInfo := DAG.read cache i
        match seedInfo.1, seedInfo.2 with
        | some w, some pSeed =>
          match deriveAnchorEdgePred w pSeed spec.condition with
          | some pAnchor =>
            let alreadyFiltered := match g[j]? with
              | some (.filter p' _) => p' == pAnchor
              | _ => false
            if alreadyFiltered then .keep n
            else ⟨[.repeatUnion spec (i + 1) 0, .filter pAnchor j], 0⟩
          | none => .keep n
        | _, _ => .keep n
    | _ => .keep n
  sound := by
    intro db g n
    cases n with
    | repeatUnion spec i j =>
      dsimp only
      split
      · rfl
      · next h1 =>
        have hlim : spec.limit = 1 := by simpa [bne_iff_ne] using h1
        simp only [Property.read_prod]
        cases hw : DAG.read (tabulate rowWidthProperty.derive g) i with
        | none => rfl
        | some w =>
          cases hp : DAG.read (tabulate rowPredProperty.derive g) i with
          | none => rfl
          | some pSeed =>
            dsimp only
            cases hder : deriveAnchorEdgePred w pSeed spec.condition with
            | none => rfl
            | some pAnchor =>
              dsimp only
              by_cases halready : (match g[j]? with
                  | some (.filter p' _) => p' == pAnchor
                  | _ => false) = true
              · rw [if_pos halready]; rfl
              · rw [if_neg halready]
                simp only [Replacement.result, List.cons_append, List.nil_append,
                  tables_cons, read_cons, Node.exec]
                change spec.run (DAG.read (tables db g) i)
                    ((DAG.read (tables db g) j).filter (test pAnchor)) =
                  spec.run (DAG.read (tables db g) i) (DAG.read (tables db g) j)
                rw [Recursion.Iteration.run_one spec hlim, Recursion.Iteration.run_one spec hlim]
                congr 2
                congr 1
                exact joinRows_inner_anchor_filter spec.condition pAnchor
                  (DAG.read (tables db g) i) (DAG.read (tables db g) j)
                  (fun a ha b _ hcond =>
                    deriveAnchorEdgePred_sound w pSeed spec.condition pAnchor hder a b
                      (Property.correct rowWidthProperty db trivial g i w hw a ha)
                      (Property.correct rowPredProperty db (show rowPredProperty.requires db from trivial)
                        g i pSeed hp a ha)
                      hcond)
    | _ => rfl

def anchorEdgeSpecialize : Pass := anchorEdgeSpecializeRule.toPass "graph.anchor-edge-specialize"

/-- Counterexample: anchor edge specialization is UNSOUND for `spec.limit ≥ 2` because
step 2 expands from newly reached frontier nodes (here `[2]`), not the original anchor `[1]`. -/
theorem anchor_edge_specialize_depth2_counterexample :
    let spec : Iteration :=
      { condition := .eq (.col 0) (.col 1), project := [.col 2], all := false, limit := 2 }
    let pAnchor : Pred := .eq (.col 0) (.lit 1)
    let seed : Table := [[1]]
    let edges : Table := [[1, 2], [2, 3]]
    spec.run seed edges = [[1], [2], [3]] ∧
    spec.run seed (edges.filter (test pAnchor)) = [[1], [2]] := by
  decide

/-! ## Redundant Label Check Elimination (`graph.redundant-label-check`) -/

/-- Eliminate `.filter p i` when the producer `i`'s guaranteed `rowPredProperty` already
entails `p` under 3VL-exact conjunct containment. -/
def redundantLabelCheckRule : Expansion where
  apply g n := match n with
    | .filter p i =>
      let preds := tabulate rowPredProperty.derive g
      match DAG.read preds i with
      | some pKnown =>
        if conjunctsEntail pKnown p then .bypass i else .keep n
      | none => .keep n
    | _ => .keep n
  sound := by
    intro db g n
    cases n with
    | filter p i =>
      dsimp only
      cases hp : DAG.read (tabulate rowPredProperty.derive g) i with
      | none => rfl
      | some pKnown =>
        dsimp only
        split
        · next hent =>
          simp only [Replacement.result, Replacement.bypass, List.nil_append, Node.exec]
          symm
          exact List.filter_eq_self.mpr fun r hr =>
            conjunctsEntail_sound pKnown p hent r
              (Property.correct rowPredProperty db (show rowPredProperty.requires db from trivial)
                g i pKnown hp r hr)
        · rfl
    | _ => rfl

def redundantLabelCheck : Pass := redundantLabelCheckRule.toPass "graph.redundant-label-check"

/-! ## Direct Canonical Cached `Analysis` Consumer Example -/

/-- Check whether node `idx` in a `CertifiedPlan` is a redundant filter using ONLY the
canonical cached `Analysis.lookup` (zero re-tabulation). -/
def isRedundantFilterCached {s : Schemas} (p : CertifiedPlan s) (idx : Nat) : Bool :=
  match p.dag.graph[idx]? with
  | some (.filter q i) =>
    match (p.analysis.lookup (idx + 1 + i)).2.2.2.1 with
    | some pKnown => conjunctsEntail pKnown q
    | none => false
  | _ => false

theorem isRedundantFilterCached_sound {s : Schemas} (p : CertifiedPlan s) (db : DB) (idx : Nat)
    (h : isRedundantFilterCached p idx = true) :
    ∃ q i, p.dag.graph[idx]? = some (.filter q i) ∧
      DAG.read (tables db p.dag.graph) idx = DAG.read (tables db p.dag.graph) (idx + 1 + i) := by
  unfold isRedundantFilterCached at h
  cases hnode : p.dag.graph[idx]? with
  | none => simp [hnode] at h
  | some node =>
    cases node with
    | filter q i =>
      simp only [hnode] at h
      cases hk : (p.analysis.lookup (idx + 1 + i)).2.2.2.1 with
      | none => simp [hk] at h
      | some pKnown =>
        simp only [hk] at h
        refine ⟨q, i, rfl, ?_⟩
        rw [read_tables_at db p.dag.graph idx (.filter q i) hnode]
        simp only [Node.exec]
        have hsound := p.analysis.lookup_sound db (idx + 1 + i)
        have hpred : ∀ r ∈ DAG.read (tables db p.dag.graph) (idx + 1 + i), test pKnown r = true :=
          hsound.2.2.1 pKnown hk
        exact List.filter_eq_self.mpr fun r hr =>
          conjunctsEntail_sound pKnown q h r (hpred r hr)
    | _ => simp [hnode] at h

end SummonDB.Rules.Graph.Anchor
