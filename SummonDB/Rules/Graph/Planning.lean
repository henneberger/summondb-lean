import SummonDB.Rules.Graph.Anchor
import SummonDB.Rules.JoinOrder.Algebra
import SummonDB.Rules.Decorrelation.Strategies

namespace SummonDB.Rules.Graph.Planning
open SummonDB.DAG Anchor

private def newTag (g : Graph) (j : Nat) (q : Pred) : Bool :=
  match prior g j with
  | .filter p _ => !Pruning.conjunctsEntail p q
  | _ => true

/-! ### Symmetric label inference: proven right-side constants tighten the left input.

`deriveAnchorEdgePred` only fires when the left producer carries a proven constant.
The same endpoint equality also transfers a constant proven on the *right* producer
back onto the left end of the pattern, which is the mirror image of the catalog rule.
-/

/-- Constants proved by a row-predicate fact, keyed by relative column, without
requiring the producing row width. Null constants are skipped: SQL `=` never matches
`NULL`, so a null constant cannot justify a filter. -/
private def labelConsts (p : Pred) : List (Nat × Cell) :=
  p.conjuncts.filterMap fun c =>
    match c with
    | .eq (.col k) (.lit v) | .eq (.lit v) (.col k) =>
      if v != .null then some (k, v) else none
    | _ => none

private theorem labelConsts_sound (p : Pred) (b : Row) (h : test p b = true) :
    ∀ kv ∈ labelConsts p, kv.2 ≠ .null ∧ Row.atCol b kv.1 = kv.2 := by
  intro kv hkv
  simp only [labelConsts, List.mem_filterMap] at hkv
  rcases hkv with ⟨c, hc, hsome⟩
  have hct : test c b = true := by
    have hall : p.conjuncts.all (fun x => test x b) = true := by
      have : ∀ q : Pred, q.conjuncts.all (fun x => test x b) = test q b := by
        intro q; induction q with
        | and x y ihx ihy => simp [Pred.conjuncts, ihx, ihy, test_and]
        | _ => simp [Pred.conjuncts]
      rw [this]; exact h
    exact List.all_eq_true.mp hall c hc
  cases c with
  | eq e1 e2 =>
    have heq := (Pred.eq_spec b e1 e2).mp ((testTrue_iff _ _).mp hct)
    cases e1 with
    | col k =>
      cases e2 with
      | lit v =>
        dsimp only at hsome
        split at hsome
        · next hcond =>
          simp only [Option.some.injEq] at hsome
          subst hsome
          simp only [bne_iff_ne] at hcond
          exact ⟨hcond, heq.2⟩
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
          simp only [bne_iff_ne] at hcond
          exact ⟨hcond, heq.2.symm⟩
        · cases hsome
      | _ => simp at hsome
    | _ => simp at hsome
  | _ => simp at hsome

private def andPredsL : List Pred → Pred
  | [] => .const true
  | [p] => p
  | p :: ps => .and p (andPredsL ps)

private theorem test_andPredsL (r : Row) :
    ∀ ps : List Pred, test (andPredsL ps) r = ps.all (fun p => test p r)
  | [] => rfl
  | [p] => by simp [andPredsL]
  | p :: q :: ps => by
    simp only [andPredsL, test_and, List.all_cons]
    exact congrArg (test p r && ·) (test_andPredsL r (q :: ps))

private def deriveLeftList (w : Nat) (factR cond : Pred) : List Pred :=
  let consts := labelConsts factR
  cond.conjuncts.filterMap fun c =>
    match c with
    | .eq (.col i) (.col j) =>
      if i < w && w ≤ j then
        (consts.find? (fun kv => kv.1 == (j - w))).map fun kv => .eq (.col i) (.lit kv.2)
      else if j < w && w ≤ i then
        (consts.find? (fun kv => kv.1 == (i - w))).map fun kv => .eq (.col j) (.lit kv.2)
      else none
    | _ => none

/-- Derive left-side label equalities from right-side constants and the join
condition's endpoint equalities. -/
def deriveLeftLabelPred (w : Nat) (factR cond : Pred) : Option Pred :=
  match deriveLeftList w factR cond with
  | [] => none
  | ps => some (andPredsL ps)

theorem deriveLeftLabelPred_sound (w : Nat) (factR cond pAnchor : Pred)
    (hder : deriveLeftLabelPred w factR cond = some pAnchor)
    (a b : Row) (ha : a.length = w) (hfact : test factR b = true)
    (hcond : test cond (a ++ b) = true) :
    test pAnchor a = true := by
  unfold deriveLeftLabelPred at hder
  cases hlist : deriveLeftList w factR cond with
  | nil => simp [hlist] at hder
  | cons hd tl =>
    simp only [hlist, Option.some.injEq] at hder
    subst hder
    rw [test_andPredsL, List.all_eq_true]
    intro p hp
    rw [← hlist] at hp
    unfold deriveLeftList at hp
    set consts := labelConsts factR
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
          have heq := (Pred.eq_spec (a ++ b) (.col i) (.col j)).mp
            ((testTrue_iff _ _).mp hct)
          dsimp only at hsome
          by_cases h1 : (decide (i < w) && decide (w ≤ j)) = true
          · rw [if_pos h1] at hsome
            simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
            cases hfind : consts.find? (fun kv => kv.1 == (j - w)) with
            | none => simp [hfind] at hsome
            | some kv =>
              simp only [hfind, Option.map_some', Option.some.injEq] at hsome
              subst hsome
              have hmem := List.mem_of_find?_eq_some hfind
              have hkvj : kv.1 = j - w := eq_of_beq (by simpa using List.find?_some hfind)
              obtain ⟨hnn, hval⟩ := labelConsts_sound factR b hfact kv hmem
              have hleft : Row.atCol (a ++ b) i = Row.atCol a i :=
                by simp only [Row.atCol, List.getElem?_append_left (ha ▸ h1.1)]
              have hright : Row.atCol (a ++ b) j = Row.atCol b (j - w) :=
                by simp only [Row.atCol, List.getElem?_append_right (ha ▸ h1.2), ha]
              have hadj : Row.atCol a i = kv.2 := by
                have h2 : Row.atCol a i = Row.atCol b (j - w) := by
                  rw [hleft, hright] at heq
                  exact heq.2
                rw [← hkvj] at hval
                exact h2.trans hval
              simp [test, Pred.eval, Expr.eval, Cell.sqlEq, hadj, hnn, Truth.accept]
          · rw [if_neg h1] at hsome
            by_cases h2 : (decide (j < w) && decide (w ≤ i)) = true
            · rw [if_pos h2] at hsome
              simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
              cases hfind : consts.find? (fun kv => kv.1 == (i - w)) with
              | none => simp [hfind] at hsome
              | some kv =>
                simp only [hfind, Option.map_some', Option.some.injEq] at hsome
                subst hsome
                have hmem := List.mem_of_find?_eq_some hfind
                have hkvi : kv.1 = i - w := eq_of_beq (by simpa using List.find?_some hfind)
                obtain ⟨hnn, hval⟩ := labelConsts_sound factR b hfact kv hmem
                have hright : Row.atCol (a ++ b) j = Row.atCol a j :=
                  by simp only [Row.atCol, List.getElem?_append_left (ha ▸ h2.1)]
                have hleft : Row.atCol (a ++ b) i = Row.atCol b (i - w) :=
                  by simp only [Row.atCol, List.getElem?_append_right (ha ▸ h2.2), ha]
                have hadj : Row.atCol a j = kv.2 := by
                  have h3 : Row.atCol b (i - w) = Row.atCol a j := by
                    rw [hleft, hright] at heq
                    exact heq.2
                  rw [← hkvi] at hval
                  exact h3.symm.trans hval
                simp [test, Pred.eval, Expr.eval, Cell.sqlEq, hadj, hnn, Truth.accept]
            · rw [if_neg h2] at hsome; cases hsome
        | _ => simp at hsome
      | _ => simp at hsome
    | _ => simp at hsome

/-- Filtering the left input of an inner join by a predicate implied on surviving
pairs leaves the join result unchanged. -/
private theorem joinRows_inner_left_filter (cond qL : Pred) (l r : Table)
    (himp : ∀ a ∈ l, ∀ b ∈ r, test cond (a ++ b) = true → test qL a = true) :
    joinRows .inner cond (l.filter (test qL)) r = joinRows .inner cond l r := by
  simp only [joinRows]
  induction l with
  | nil => rfl
  | cons a tl ih =>
    have hrest : ∀ x ∈ tl, ∀ b ∈ r, test cond (x ++ b) = true → test qL x = true :=
      fun x hx => himp x (List.mem_cons_of_mem a hx)
    have hblock : test qL a = false → (r.map (a ++ ·)).filter (test cond) = [] := by
      intro hqa
      rw [List.filter_eq_nil_iff]
      intro x hx
      rcases List.mem_map.mp hx with ⟨b, hb, rfl⟩
      cases hc : test cond (a ++ b) with
      | false => rfl
      | true =>
        have hq := himp a (List.mem_cons_self ..) b hb hc
        rw [hqa] at hq
        cases hq
    simp only [List.filter_cons]
    cases hq : test qL a with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, List.flatMap_cons, List.filter_append,
        hblock hq, List.nil_append]
      exact ih hrest
    | true =>
      simp only [↓reduceIte, List.flatMap_cons, List.filter_append]
      rw [ih hrest]

set_option maxHeartbeats 2000000 in
/-- Infer a side's tag restriction from the other side's enforced constant and
the pattern's endpoint equality. Retain the original join predicate.

1. when the left producer proves a constant, push the implied equality onto the right
   input (the original direction);
2. otherwise, when the right producer proves a constant, push the implied equality
   onto the left input (the mirror direction). -/
def labelInfer : Expansion where
  apply g n := match n with
    | .join .inner p i j =>
      match read (tabulate rowWidthProperty.derive g) i with
      | some w =>
        match read (tabulate rowPredProperty.derive g) i with
        | some fact =>
          match deriveAnchorEdgePred w fact p with
          | some q =>
            if newTag g j q then ⟨[.join .inner p (i+1) 0, .filter q j], 0⟩
            else .keep n
          | none =>
            match read (tabulate rowPredProperty.derive g) j with
            | some factR =>
              match deriveLeftLabelPred w factR p with
              | some qL =>
                if newTag g i qL then ⟨[.join .inner p 0 (j+1), .filter qL i], 0⟩
                else .keep n
              | none => .keep n
            | none => .keep n
        | none =>
          match read (tabulate rowPredProperty.derive g) j with
          | some factR =>
            match deriveLeftLabelPred w factR p with
            | some qL =>
              if newTag g i qL then ⟨[.join .inner p 0 (j+1), .filter qL i], 0⟩
              else .keep n
            | none => .keep n
          | none => .keep n
      | none => .keep n
    | _ => .keep n
  sound := by
    intro db g n
    split
    · next p i j =>
      split
      · next w hw =>
        split
        · next fact hf =>
          split
          · next q hq =>
            split
            · exact joinRows_inner_anchor_filter p q (read (tables db g) i) (read (tables db g) j)
                (fun a ha b _ h => deriveAnchorEdgePred_sound w fact p q hq a b
                  (rowWidthProperty.correct db trivial g i w hw a ha)
                  (rowPredProperty.correct db trivial g i fact hf a ha) h)
            · rfl
          · split
            · next factR hfR =>
              split
              · next qL hqL =>
                split
                · exact joinRows_inner_left_filter p qL (read (tables db g) i) (read (tables db g) j)
                    (fun a ha b hb h => deriveLeftLabelPred_sound w factR p qL hqL a b
                      (rowWidthProperty.correct db trivial g i w hw a ha)
                      (rowPredProperty.correct db trivial g j factR hfR b hb) h)
                · rfl
              · rfl
            · rfl
        · split
          · next factR hfR =>
            split
            · next qL hqL =>
              split
              · exact joinRows_inner_left_filter p qL (read (tables db g) i) (read (tables db g) j)
                  (fun a ha b hb h => deriveLeftLabelPred_sound w factR p qL hqL a b
                    (rowWidthProperty.correct db trivial g i w hw a ha)
                    (rowPredProperty.correct db trivial g j factR hfR b hb) h)
              · rfl
            · rfl
          · rfl
      · rfl
    · rfl

private theorem labelProbe (p q : Pred) (w : Nat) (l r : Table)
    (hw : ∀ a ∈ l, a.length = w) :
    joinRows .semi p l (r.filter (test q)) =
      joinRows .semi (.and p (predShiftCols w q)) l r (some 1) := by
  rw [Decorrelation.joinRows_semi_some_succ _ _ _ 0,
    Decorrelation.pullupFilter p q l r w hw 0, Decorrelation.joinRows_semi_some_succ _ _ _ 0]

/-- Convert a first-match correlated label check into an equi-semijoin on
a label scan, enabling hash selection even for duplicate node labels. -/
def labelScan : Expansion where
  apply g n := match n with
    | .correlate .semi (.and (.eq (.col c) (.col w)) (.eq (.col k) (.lit v))) (some 1) i j =>
      if c < w ∧ k = w + 1 ∧ read (tabulate rowWidthProperty.derive g) i = some w then
        ⟨[.join .semi (.eq (.col c) (.col w)) (i+1) 0, .filter (.eq (.col 1) (.lit v)) j], 0⟩
      else .keep n
    | _ => .keep n
  sound := by
    intro db g n
    split
    · next c w k v i j =>
      split
      · next h =>
        obtain ⟨_, rfl, hw⟩ := h
        exact labelProbe (.eq (.col c) (.col w)) (.eq (.col 1) (.lit v)) w
          (read (tables db g) i) (read (tables db g) j)
          (rowWidthProperty.correct db trivial g i w hw)
      · rfl
    · rfl

private def anchored (g : Graph) (k : Nat) : Bool :=
  match prior g k with
  | .repeatUnion s i _ =>
    s.limit > 1 && match prior g i with
      | .values _ [_] | .filter (.eq (.col _) (.lit _)) _ => true
      | _ => false
  | _ => false

/-- Prefer an anchored multi-step existential traversal as the first probe
of a component. The input rows, their order and their multiplicity stay fixed. -/
def promote : Expansion where
  apply g n := match n with
    | .join .semi q l c =>
      match prior g l with
      | .join .semi p a b =>
        if anchored g c && !anchored g b then
          ⟨[.join .semi p 0 (b+1), .join .semi q a c], 0⟩
        else .keep n
      | _ => .keep n
    | _ => .keep n
  sound := by
    intro db g n
    split
    · next q l c =>
      split
      · next p a b hl =>
        split
        · simp only [Replacement.result, List.cons_append, List.nil_append,
            tables_cons, read_cons, Node.exec]
          rw [← prior_exec db g l, hl, Node.exec]
          exact (joinRows_semi_comm p q _ _ _).symm
        · rfl
      · rfl
    · rfl

/-- Read-set analysis for a write barrier. Unknown operators conservatively
retain the spool. No statement here assumes that arbitrary mutations commute. -/
private def separate (g : Graph) (name : String) : Nat → Nat → Bool
  | 0, _ => false
  | fuel+1, i =>
    match prior g i with
    | .values .. => true
    | .scan table => table != name
    | .filter _ j | .project _ j | .calc _ _ j | .tableSpool j =>
      separate g name fuel j
    | .join _ _ a b | .union _ a b | .repeatUnion _ a b =>
      separate g name fuel a && separate g name fuel b
    | _ => false

def skipBarrier : Expansion where
  apply g n := match n with
    | .tableModify name op i =>
      match prior g i with
      | .tableSpool k =>
        if separate g name 8 k then .keep (.tableModify name op k)
        else .keep n
      | _ => .keep n
    | _ => .keep n
  sound := by
    intro db g n
    split
    · next name op i =>
      split
      · next k hi =>
        split
        · change op.run (db name) (read (tables db g) k) = op.run (db name) (read (tables db g) i)
          rw [← prior_exec db g i, hi]
          rfl
        · rfl
      · rfl
    · rfl

private def probesTarget (g : Graph) (name : String) (j : Nat) : Bool :=
  match prior g j with
  | .scan target => name == target
  | _ => false

def mergeOne : Expansion where
  apply g n := match n with
    | .tableModify name .insert k =>
      match prior g k with
      | .join .anti (.eq (.col 0) (.col w)) i j =>
        if probesTarget g name j then
          ⟨[.tableModify name .insert 0, .correlate .anti (.eq (.col 0) (.col w)) (some 1) i j], 0⟩
        else .keep n
      | _ => .keep n
    | _ => .keep n
  sound := by
    intro db g n
    split
    · next name k =>
      split
      · next w i j hk =>
        split
        · simp only [Replacement.result, List.cons_append, List.nil_append,
            tables_cons, read_cons, Node.exec]
          rw [← prior_exec db g k, hk, Node.exec]
          exact congrArg (fun t => Modification.insert.run (db name) t)
            (Decorrelation.joinRows_anti_some_succ (.eq (.col 0) (.col w))
              (read (tables db g) i) (read (tables db g) j) 0)
        · rfl
      · rfl
    · rfl

/-- Combine two ordered append batches into a single INSERT when neither
input reads its target. This is a snapshot rule, with no reordering across
external commits or changes to the order of the inserted rows. -/
def batchInsert : Expansion where
  apply g n := match n with
    | .union true k j =>
      match prior g k with
      | .tableModify name .insert i =>
        if separate g name 8 i && separate g name 8 j then
          ⟨[.tableModify name .insert 0, .union true i j], 0⟩
        else .keep n
      | _ => .keep n
    | _ => .keep n
  sound := by
    intro db g n
    split
    · next k j =>
      split
      · next name i hk =>
        split
        · simp only [Replacement.result, List.cons_append, List.nil_append,
            tables_cons, read_cons, Node.exec]
          rw [← prior_exec db g k, hk, Node.exec]
          exact (List.append_assoc (db name) (read (tables db g) i) (read (tables db g) j)).symm
        · rfl
      · rfl
    · rfl

end SummonDB.Rules.Graph.Planning
