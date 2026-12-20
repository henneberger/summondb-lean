import SummonDB.Rules.Graph.Anchor
import SummonDB.Rules.JoinOrder.Algebra
import SummonDB.Rules.Decorrelation.Strategies

namespace SummonDB.Rules.Graph.Planning
open SummonDB.DAG Anchor

private def newTag (g : Graph) (j : Nat) (q : Pred) : Bool :=
  match prior g j with
  | .filter p _ => !Pruning.conjunctsEntail p q
  | _ => true

/-- Infer a right-side tag restriction from an enforced left-side constant
and the pattern's endpoint equality. Retain the original join predicate. -/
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

/-- A singleton MERGE lowered as INSERT of an anti-probe against the target
needs at most one witness of the bound identity. -/
private def singletonMerge (g : Graph) (name : String) (i j w : Nat) : Bool :=
  match prior g i, prior g j with
  | .values _ [row], .scan target => name == target && row.length == w && row.atCol 0 != .null
  | _, _ => false

def mergeOne : Expansion where
  apply g n := match n with
    | .tableModify name .insert k =>
      match prior g k with
      | .join .anti (.eq (.col 0) (.col w)) i j =>
        if singletonMerge g name i j w then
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
