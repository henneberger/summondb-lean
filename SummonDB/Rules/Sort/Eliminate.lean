import SummonDB.Semantics.NullLaws
import SummonDB.Rewrite.Expansion
import SummonDB.DAG.Inputs

namespace SummonDB.DAG

private def taggedOrder : List SortKey → Cell → Cell → Bool
  | [k], x, y => k.col == 0 && k.compareRows [x] [y] != .gt
  | _, _, _ => false

private theorem orderedTags (keys : List SortKey) (x y : Cell)
    (es fs : List Expr) (l r : Table) (h : taggedOrder keys x y = true) :
    let t := l.map (project (.lit x :: es)) ++ r.map (project (.lit y :: fs))
    orderRows keys t = t := by
  unfold taggedOrder at h
  split at h
  · next k =>
    have hc : k.col = 0 := eq_of_beq ((Bool.and_eq_true _ _).mp h).1
    have hxy := ((Bool.and_eq_true _ _).mp h).2
    let leRows := fun a b : Row => compareRows a b [k] != .gt
    let rows := l.map (project (.lit x :: es)) ++ r.map (project (.lit y :: fs))
    change rows.mergeSort leRows = rows
    unfold rows
    apply List.mergeSort_of_sorted (le := leRows)
    rw [List.pairwise_append]
    have same (v : Cell) (ps : List Expr) (rows : Table) :
        (rows.map (project (.lit v :: ps))).Pairwise (fun a b => leRows a b = true) := by
      apply List.pairwise_of_forall_mem_list
      intro a ha b hb
      obtain ⟨p,_,rfl⟩ := List.mem_map.mp ha
      obtain ⟨q,_,rfl⟩ := List.mem_map.mp hb
      simp [leRows,compareRows,SortKey.compareRows,hc,project,Expr.eval,Row.atCol]
    refine ⟨same x es l,same y fs r,?_⟩
    intro a ha b hb
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp hb
    have he : k.compareRows (project (.lit x :: es) p) (project (.lit y :: fs) q) =
        k.compareRows [x] [y] := by simp [SortKey.compareRows,hc,project,Expr.eval,Row.atCol]
    unfold leRows
    rw [compareRows,he]
    cases hv : k.compareRows [x] [y] <;> simp [hv,compareRows] at hxy ⊢
  · contradiction

/-- A table is already in the requested order. In particular, a nonempty sort
with an offset or a fetch bound is retained when its input is ordered: the sort
is redundant while the requested offset/fetch still executes. -/
private inductive OrderedBranch
  | vals (s : Schema) (rows : Table)
  | tagged (x : Cell) (es : List Expr) (src : Nat)
  | other

private def classifyBranch : Node → OrderedBranch
  | .values s rows => .vals s rows
  | .project (.lit x :: es) src => .tagged x es src
  | _ => .other

private theorem classifyBranch_vals {n : Node} {s : Schema} {rows : Table}
    (h : classifyBranch n = .vals s rows) : n = .values s rows := by
  cases n with
  | values s' rows' => cases h; rfl
  | project es _ =>
    cases es with
    | nil => cases h
    | cons e _ => cases e <;> cases h
  | _ => cases h

private theorem classifyBranch_tagged {n : Node} {x : Cell} {es : List Expr} {src : Nat}
    (h : classifyBranch n = .tagged x es src) : n = .project (.lit x :: es) src := by
  cases n with
  | project es' src' =>
    cases es' with
    | nil => cases h
    | cons e rest =>
      cases e with
      | lit x' => cases h; rfl
      | _ => cases h
  | _ => cases h

private def orderedInput (g : Graph) (i : Nat) (keys : List SortKey) : Bool :=
  match prior g i with
  | .values _ rows => orderRows keys rows == rows
  | .union true a b =>
    match classifyBranch (prior g a), classifyBranch (prior g b) with
    | .vals _ xs, .vals _ ys => orderRows keys (xs ++ ys) == xs ++ ys
    | .tagged x _ _, .tagged y _ _ => taggedOrder keys x y
    | _, _ => false
  | _ => false

private theorem orderedInput_sound (db : DB) (g : Graph) (i : Nat) (keys : List SortKey)
    (h : orderedInput g i keys = true) :
    orderRows keys (read (tables db g) i) = read (tables db g) i := by
  unfold orderedInput at h
  rw [← prior_exec db g i]
  split at h
  · next _ _ hi => rw [hi]; exact eq_of_beq h
  · next a b hi =>
    rw [hi]
    change orderRows keys (read (tables db g) a ++ read (tables db g) b) =
      read (tables db g) a ++ read (tables db g) b
    split at h
    · next _ _ _ _ ha hb =>
      rw [← prior_exec db g a, ← prior_exec db g b,
        classifyBranch_vals ha, classifyBranch_vals hb]
      exact eq_of_beq h
    · next x es src y fs dst ha hb =>
      rw [← prior_exec db g a, ← prior_exec db g b,
        classifyBranch_tagged ha, classifyBranch_tagged hb]
      exact orderedTags keys x y es fs (read (tables db g) src) (read (tables db g) dst) h
    · contradiction
  · contradiction

def sortElimRule : Expansion where
  apply g n := match n with
    | .sort keys o f i =>
      if orderedInput g i keys then
        if o = 0 ∧ f = none then .bypass i
        else .keep (.sort [] o f i)
      else .keep n
    | _ => .keep n
  sound db g n := by
    cases n with
    | sort keys o f i =>
      dsimp only
      split
      · next h =>
        simp only [Node.exec, orderedInput_sound db g i keys h]
        split
        · next hf => obtain ⟨rfl, rfl⟩ := hf; rfl
        · rfl
      · rfl
    | _ => rfl

private def locksKey : List SortKey → Pred → Bool
  | [k], .notDistinct (.col c) (.lit _) => k.col == c
  | _, _ => false

private theorem locked (ks : List SortKey) (p : Pred) (rows : Table)
    (h : locksKey ks p = true) :
    (rows.filter (test p)).Pairwise (fun a b => (compareRows a b ks != .gt) = true) := by
  unfold locksKey at h
  split at h
  · next k c v =>
    have hc : k.col = c := eq_of_beq h
    apply List.pairwise_of_forall_mem_list
    intro a ha b hb
    have h₁ : Row.atCol a c = v :=
      (Pred.test_notDistinct_eq_true_iff _ _ _).mp (List.mem_filter.mp ha).2
    have h₂ : Row.atCol b c = v :=
      (Pred.test_notDistinct_eq_true_iff _ _ _).mp (List.mem_filter.mp hb).2
    simp [compareRows,SortKey.compareRows,hc,h₁,h₂]
  · contradiction

/-- Two states per requested order. Filters and spools preserve a known
    order, while unsupported transitions forget it. -/
private def followsOrder (ks : List SortKey) (g : Graph) : Nat → Nat → Bool
  | 0, _ => false
  | fuel+1, i => match prior g i with
    | .filter p j => locksKey ks p || followsOrder ks g fuel j
    | .tableSpool j => followsOrder ks g fuel j
    | .sort _ _ (some 1) _ => true
    | _ => false

private theorem followsOrder_eq (ks : List SortKey) (db : DB) (g : Graph) (fuel i : Nat)
    (h : followsOrder ks g fuel i = true) :
    (read (tables db g) i).Pairwise (fun a b => (compareRows a b ks != .gt) = true) := by
  induction fuel generalizing i with
  | zero => cases h
  | succ fuel ih =>
    rw [← prior_exec db g i]
    simp only [followsOrder] at h
    split at h
    · next p j hf =>
      rw [hf]
      rcases (Bool.or_eq_true _ _).mp h with hlock | hprev
      · exact locked ks p _ hlock
      · exact List.Pairwise.filter (test p) (ih j hprev)
    · next j hs => rw [hs]; exact ih j h
    · next keys off j hs =>
      rw [hs,Node.exec,limitRows]
      cases (orderRows keys (read (tables db g) j)).drop off <;> simp
    · contradiction

def interestingOrder : Expansion where
  apply g n := match n with
    | .sort (k :: ks) o f i =>
      if followsOrder (k :: ks) g g.length i then .keep (.sort [] o f i)
      else .keep n
    | _ => .keep n
  sound db g n := by
    split
    · next k ks o f i =>
      split
      · next h =>
        have ho : orderRows (k :: ks) (read (tables db g) i) = read (tables db g) i :=
          List.mergeSort_of_sorted (followsOrder_eq _ db g _ _ h)
        simp only [Node.exec, ho]
        rfl
      · rfl
    · rfl

end SummonDB.DAG
