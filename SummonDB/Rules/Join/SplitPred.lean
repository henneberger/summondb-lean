import SummonDB.Rules.Predicate.OrFactor
import SummonDB.Rules.Predicate.Implication
import SummonDB.Rules.Join.Existence
import SummonDB.Rules.Join.LeftToInner
import SummonDB.Metadata.Lineage.Projection
import SummonDB.Metadata.Properties.MatchBounds
import SummonDB.Metadata.Schema.Soundness
import SummonDB.Rewrite.Expansion
import SummonDB.Rewrite.BagReplacement

namespace SummonDB.DAG

/-! ## Inner-join conjunct splitting and one-sided pushdown

Splits single-side conjuncts out of `.join .inner q a b` and out of `.filter p (.join .inner q a b)`
whenever the left input `a` has a certified uniform row width (`rowWidthProperty`).
Left-only conjuncts (`predColsBelow wl`) are pushed to a `.filter` over `a`, right-only conjuncts
(`existPredColsFrom wl`) are shifted down by `wl` and pushed to a `.filter` over `b`, and remaining
cross-side conjuncts stay on the inner join.
-/

private theorem test_conjoinPreds (cs : List Pred) (r : Row) :
    test (conjoinPreds cs) r = cs.all (fun c => test c r) := by
  induction cs with
  | nil => rfl
  | cons p ps ih =>
    cases ps with
    | nil => simp [conjoinPreds]
    | cons q qs =>
      simp only [conjoinPreds, test_and, List.all_cons] at ih ⊢
      rw [ih]

private theorem test_splitConjuncts (p : Pred) (r : Row) :
    (splitConjuncts p).all (fun c => test c r) = test p r := by
  induction p with
  | and a b iha ihb =>
    simp only [splitConjuncts, List.all_append, test_and, iha, ihb]
  | _ =>
    simp [splitConjuncts]

private theorem predColsBelow_conjoinPreds' (wl : Nat) (cs : List Pred)
    (h : ∀ c ∈ cs, predColsBelow wl c = true) :
    predColsBelow wl (conjoinPreds cs) = true := by
  induction cs with
  | nil => rfl
  | cons p ps ih =>
    cases ps with
    | nil =>
      exact h p (List.mem_cons_self ..)
    | cons q qs =>
      simp only [conjoinPreds, predColsBelow, Bool.and_eq_true]
      exact ⟨h p (List.mem_cons_self ..),
        ih (fun c hc => h c (List.mem_cons_of_mem p hc))⟩

private theorem existPredColsFrom_conjoinPreds (wl : Nat) (cs : List Pred)
    (h : ∀ c ∈ cs, existPredColsFrom wl c = true) :
    existPredColsFrom wl (conjoinPreds cs) = true := by
  induction cs with
  | nil => rfl
  | cons p ps ih =>
    cases ps with
    | nil =>
      exact h p (List.mem_cons_self ..)
    | cons q qs =>
      simp only [conjoinPreds, existPredColsFrom, Bool.and_eq_true]
      exact ⟨h p (List.mem_cons_self ..),
        ih (fun c hc => h c (List.mem_cons_of_mem p hc))⟩

private theorem conjoinPreds_map_shiftDown (wl : Nat) (cs : List Pred) :
    conjoinPreds (cs.map (existPredShiftDown wl)) = existPredShiftDown wl (conjoinPreds cs) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    cases cs with
    | nil => rfl
    | cons c2 cs2 =>
      simp only [List.map_cons, conjoinPreds, existPredShiftDown, Pred.mapExpr] at ih ⊢
      congr 1

private def partitionConjuncts (wl : Nat) : List Pred → List Pred × List Pred × List Pred
  | [] => ([], [], [])
  | c :: cs =>
    let (ls, rs, bs) := partitionConjuncts wl cs
    if c == .const true then
      (ls, rs, bs)
    else if predColsBelow wl c then
      (c :: ls, rs, bs)
    else if existPredColsFrom wl c then
      (ls, c :: rs, bs)
    else
      (ls, rs, c :: bs)

private theorem partitionConjuncts_left (wl : Nat) (cs : List Pred) :
    ∀ c ∈ (partitionConjuncts wl cs).1, predColsBelow wl c = true := by
  induction cs with
  | nil =>
    intro c hc; cases hc
  | cons x xs ih =>
    simp only [partitionConjuncts]
    split
    · exact ih
    · split
      · next hx =>
        intro c hc
        rcases List.mem_cons.mp hc with rfl | hmem
        · exact hx
        · exact ih c hmem
      · split
        · exact ih
        · exact ih

private theorem partitionConjuncts_right (wl : Nat) (cs : List Pred) :
    ∀ c ∈ (partitionConjuncts wl cs).2.1, existPredColsFrom wl c = true := by
  induction cs with
  | nil =>
    intro c hc; cases hc
  | cons x xs ih =>
    simp only [partitionConjuncts]
    split
    · exact ih
    · split
      · exact ih
      · split
        · next hx =>
          intro c hc
          rcases List.mem_cons.mp hc with rfl | hmem
          · exact hx
          · exact ih c hmem
        · exact ih

private theorem partitionConjuncts_all (wl : Nat) (cs : List Pred) (r : Row) :
    let p := partitionConjuncts wl cs
    (p.1.all (fun c => test c r) && p.2.1.all (fun c => test c r) &&
      p.2.2.all (fun c => test c r)) =
      cs.all (fun c => test c r) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [partitionConjuncts]
    split
    · next hc =>
      have hc' : c = .const true := beq_iff_eq.mp hc
      subst hc'
      simp only [List.all_cons]
      have ht : test (.const true) r = true := rfl
      rw [ht, Bool.true_and]
      exact ih
    · split
      · simp only [List.all_cons]
        rw [← ih]
        cases test c r <;> simp
      · split
        · simp only [List.all_cons]
          rw [← ih]
          cases test c r <;> cases (partitionConjuncts wl cs).1.all (fun c => test c r) <;> simp
        · simp only [List.all_cons]
          rw [← ih]
          cases test c r <;> cases (partitionConjuncts wl cs).1.all (fun c => test c r) <;>
            cases (partitionConjuncts wl cs).2.1.all (fun c => test c r) <;> simp

private theorem joinRows_inner_congr_pred {q1 q2 : Pred} {l r : Table}
    (h : ∀ x, test q1 x = test q2 x) :
    joinRows .inner q1 l r none = joinRows .inner q2 l r none := by
  simp only [joinRows]
  apply List.filter_congr
  intro x _
  exact h x

private theorem joinRows_inner_and (p q : Pred) (l r : Table) :
    (joinRows .inner q l r none).filter (test p) =
      joinRows .inner (.and p q) l r none := by
  simp only [joinRows, List.filter_filter]
  apply List.filter_congr
  intro x _
  simp only [test_and, Bool.and_comm]

private theorem widthAt_of_read' {g : Graph} {a w : Nat}
    (h : read (tabulate rowWidthProperty.derive g) a = some w) (db : DB) :
    ∀ r ∈ read (tables db g) a, r.length = w :=
  fun r hr => (rowWidthProperty.correct db trivial g a) w h r hr

private def splitInnerJoin (g : Graph) (n : Node) (pred : Pred) (a b : Nat) : Replacement :=
  match read (tabulate rowWidthProperty.derive g) a with
  | some wl =>
    let (leftCs, rightCs, bothCs) := partitionConjuncts wl (splitConjuncts pred)
    if leftCs.isEmpty && rightCs.isEmpty then
      .keep n
    else
      let q' := conjoinPreds bothCs
      if !leftCs.isEmpty && !rightCs.isEmpty then
        ⟨[.join .inner q' 0 1,
          .filter (conjoinPreds leftCs) (a + 1),
          .filter (conjoinPreds (rightCs.map (existPredShiftDown wl))) b], 0⟩
      else if !leftCs.isEmpty then
        ⟨[.join .inner q' 0 (b + 1),
          .filter (conjoinPreds leftCs) a], 0⟩
      else
        ⟨[.join .inner q' (a + 1) 0,
          .filter (conjoinPreds (rightCs.map (existPredShiftDown wl))) b], 0⟩
  | none => .keep n

private theorem splitInnerJoin_sound (db : DB) (g : Graph) (n : Node) (pred : Pred) (a b : Nat)
    (hkeep : n.exec db (read (tables db g)) =
      joinRows .inner pred (read (tables db g) a) (read (tables db g) b) none) :
    (splitInnerJoin g n pred a b).result db g = n.exec db (read (tables db g)) := by
  unfold splitInnerJoin
  split
  · next wl hw =>
    dsimp only
    set p := partitionConjuncts wl (splitConjuncts pred) with hp_def
    have hL : predColsBelow wl (conjoinPreds p.1) = true :=
      predColsBelow_conjoinPreds' wl p.1 (partitionConjuncts_left wl (splitConjuncts pred))
    have hR : existPredColsFrom wl (conjoinPreds p.2.1) = true :=
      existPredColsFrom_conjoinPreds wl p.2.1 (partitionConjuncts_right wl (splitConjuncts pred))
    have htest : ∀ x : Row,
        test pred x =
          (test (conjoinPreds p.1) x && test (conjoinPreds p.2.1) x &&
            test (conjoinPreds p.2.2) x) := by
      intro x
      rw [test_conjoinPreds, test_conjoinPreds, test_conjoinPreds,
        partitionConjuncts_all wl (splitConjuncts pred) x, test_splitConjuncts]
    have hwidth := widthAt_of_read' hw db
    split
    · rfl
    · split
      · -- Both leftCs and rightCs non-empty
        rw [hkeep]
        change joinRows .inner (conjoinPreds p.2.2)
          ((read (tables db g) a).filter (test (conjoinPreds p.1)))
          ((read (tables db g) b).filter
            (test (conjoinPreds (p.2.1.map (existPredShiftDown wl))))) none =
          joinRows .inner pred (read (tables db g) a) (read (tables db g) b) none
        rw [conjoinPreds_map_shiftDown]
        rw [← joinRows_inner_filter_left (conjoinPreds p.2.2) (conjoinPreds p.1) _ _ wl hwidth hL]
        rw [← joinRows_inner_filter_right (conjoinPreds p.2.2) (conjoinPreds p.2.1) _ _ wl hwidth hR]
        rw [joinRows_inner_and, joinRows_inner_and]
        exact joinRows_inner_congr_pred (fun x => by
          rw [htest x, test_and, test_and, Bool.and_assoc])
      · split
        · -- Only leftCs non-empty (rightCs is empty)
          next hboth hleft =>
          have hright_empty : p.2.1 = [] := by
            cases hr : p.2.1 with
            | nil => rfl
            | cons _ _ =>
              simp [hleft, hr] at hboth
          rw [hkeep]
          change joinRows .inner (conjoinPreds p.2.2)
            ((read (tables db g) a).filter (test (conjoinPreds p.1)))
            (read (tables db g) b) none =
            joinRows .inner pred (read (tables db g) a) (read (tables db g) b) none
          rw [← joinRows_inner_filter_left (conjoinPreds p.2.2) (conjoinPreds p.1) _ _ wl hwidth hL]
          rw [joinRows_inner_and]
          exact joinRows_inner_congr_pred (fun x => by
            rw [htest x, hright_empty, test_and]
            change (test (conjoinPreds p.1) x && test (conjoinPreds p.2.2) x) =
              (test (conjoinPreds p.1) x && true && test (conjoinPreds p.2.2) x)
            simp)
        · -- Only rightCs non-empty (leftCs is empty)
          next hne hboth hleft =>
          have hleft_empty : p.1 = [] := by
            cases hl : p.1 with
            | nil => rfl
            | cons _ _ => simp [hl] at hleft
          rw [hkeep]
          change joinRows .inner (conjoinPreds p.2.2)
            (read (tables db g) a)
            ((read (tables db g) b).filter
              (test (conjoinPreds (p.2.1.map (existPredShiftDown wl))))) none =
            joinRows .inner pred (read (tables db g) a) (read (tables db g) b) none
          rw [conjoinPreds_map_shiftDown]
          rw [← joinRows_inner_filter_right (conjoinPreds p.2.2) (conjoinPreds p.2.1) _ _ wl hwidth hR]
          rw [joinRows_inner_and]
          exact joinRows_inner_congr_pred (fun x => by
            rw [htest x, hleft_empty, test_and]
            change (test (conjoinPreds p.2.1) x && test (conjoinPreds p.2.2) x) =
              (true && test (conjoinPreds p.2.1) x && test (conjoinPreds p.2.2) x)
            simp)
  · rfl

/-- Split single-side conjuncts out of inner joins and filters directly above inner joins,
pushing left-only conjuncts to the left input and right-only conjuncts (shifted down) to
the right input whenever the left input has a certified uniform row width. -/
def splitInnerJoinPred : Expansion where
  apply g n := match n with
    | .join .inner q a b => splitInnerJoin g n q a b
    | .filter p i =>
      match prior g i with
      | .join .inner q a b => splitInnerJoin g n (.and p q) a b
      | _ => .keep n
    | _ => .keep n
  sound := by
    intro db g n
    cases n with
    | join kind q a b =>
      cases kind with
      | inner =>
        exact splitInnerJoin_sound db g (.join .inner q a b) q a b rfl
      | _ => rfl
    | filter p i =>
      dsimp only
      cases hi : prior g i with
      | join kind q a b =>
        cases kind with
        | inner =>
          apply splitInnerJoin_sound db g (.filter p i) (.and p q) a b
          have hnode := (prior_exec db g i).symm
          rw [hi] at hnode
          change (read (tables db g) i).filter (test p) =
            joinRows .inner (.and p q) (read (tables db g) a) (read (tables db g) b) none
          rw [hnode]
          exact joinRows_inner_and p q (read (tables db g) a) (read (tables db g) b)
        | _ => rfl
      | _ => rfl
    | _ => rfl

/-! ## Multi-level schema-typed filter pushdown and join-predicate splitting

Iteratively pushes `.filter` (and `.calc` over joins/projections/filters) through
`.project`, `.filter`, `.join` (`.inner`, `.left`, `.right`, `.semi`, `.anti`), and
`.correlate` (`.semi`, `.anti`), converting right-NULL-rejecting `LEFT JOIN`s to
`INNER JOIN`s and splitting inner-join conjuncts recursively across nested join trees.
Uses `Node.schema sources` for certified row widths so bare `.scan` leaves are handled
without requiring wrapper projections.
-/

private def schemaWidth (sources : Schemas) (g : Graph) (a : Nat) : Option Nat :=
  (read (tabulate (Node.schema sources) g) a).map List.length

private theorem widthAt_of_schema {sources : Schemas} {g : Graph} {a w : Nat}
    (h : schemaWidth sources g a = some w) {db : DB} (hdb : db.Conforms sources) :
    ∀ r ∈ read (tables db g) a, r.length = w := by
  unfold schemaWidth at h
  cases hs : read (tabulate (Node.schema sources) g) a with
  | none => simp [hs] at h
  | some s =>
    rw [hs] at h
    simp only [Option.map_some', Option.some.injEq] at h
    subst h
    intro r hr
    exact Schema.accepts_length ((List.all_eq_true.mp (schemaProperty_correct hdb g a hs)) r hr)

def splitInnerJoinCore (wl : Nat) (n : Node) (pred : Pred) (a b : Nat)
    (absorb : Bool) : Replacement :=
  let (leftCs, rightCs, bothCs) := partitionConjuncts wl (splitConjuncts pred.addTransitiveBounds)
  if leftCs.isEmpty && rightCs.isEmpty then
    if absorb then ⟨[.join .inner (conjoinPreds bothCs) a b], 0⟩ else .keep n
  else
    let q' := conjoinPreds bothCs
    if !leftCs.isEmpty && !rightCs.isEmpty then
      ⟨[.join .inner q' 0 1,
        .filter (conjoinPreds leftCs) (a + 1),
        .filter (conjoinPreds (rightCs.map (existPredShiftDown wl))) b], 0⟩
    else if !leftCs.isEmpty then
      ⟨[.join .inner q' 0 (b + 1),
        .filter (conjoinPreds leftCs) a], 0⟩
    else
      ⟨[.join .inner q' (a + 1) 0,
        .filter (conjoinPreds (rightCs.map (existPredShiftDown wl))) b], 0⟩

theorem splitInnerJoinCore_sound (db : DB) (g : Graph) (wl : Nat) (n : Node)
    (pred : Pred) (a b : Nat) (absorb : Bool)
    (hwidth : ∀ r ∈ read (tables db g) a, r.length = wl)
    (hkeep : n.exec db (read (tables db g)) =
      joinRows .inner pred (read (tables db g) a) (read (tables db g) b) none) :
    (splitInnerJoinCore wl n pred a b absorb).result db g = n.exec db (read (tables db g)) := by
  unfold splitInnerJoinCore
  dsimp only
  set p := partitionConjuncts wl (splitConjuncts pred.addTransitiveBounds) with hp_def
  have hL : predColsBelow wl (conjoinPreds p.1) = true :=
    predColsBelow_conjoinPreds' wl p.1 (partitionConjuncts_left wl (splitConjuncts pred.addTransitiveBounds))
  have hR : existPredColsFrom wl (conjoinPreds p.2.1) = true :=
    existPredColsFrom_conjoinPreds wl p.2.1 (partitionConjuncts_right wl (splitConjuncts pred.addTransitiveBounds))
  have htest : ∀ x : Row,
      test pred x =
        (test (conjoinPreds p.1) x && test (conjoinPreds p.2.1) x &&
          test (conjoinPreds p.2.2) x) := by
    intro x
    rw [test_conjoinPreds, test_conjoinPreds, test_conjoinPreds,
      partitionConjuncts_all wl (splitConjuncts pred.addTransitiveBounds) x, test_splitConjuncts, Pred.addTransitiveBounds_test]
  split
  · next hempty =>
    cases absorb with
    | false => rfl
    | true =>
      simp only [Bool.and_eq_true, List.isEmpty_iff] at hempty
      rw [hkeep]
      change joinRows .inner (conjoinPreds p.2.2) (read (tables db g) a) (read (tables db g) b) none =
        joinRows .inner pred (read (tables db g) a) (read (tables db g) b) none
      exact joinRows_inner_congr_pred (fun x => by
        rw [htest x, hempty.1, hempty.2]
        change test (conjoinPreds p.2.2) x = (true && true && test (conjoinPreds p.2.2) x)
        simp)
  · split
    · rw [hkeep]
      change joinRows .inner (conjoinPreds p.2.2)
        ((read (tables db g) a).filter (test (conjoinPreds p.1)))
        ((read (tables db g) b).filter
          (test (conjoinPreds (p.2.1.map (existPredShiftDown wl))))) none =
        joinRows .inner pred (read (tables db g) a) (read (tables db g) b) none
      rw [conjoinPreds_map_shiftDown]
      rw [← joinRows_inner_filter_left (conjoinPreds p.2.2) (conjoinPreds p.1) _ _ wl hwidth hL]
      rw [← joinRows_inner_filter_right (conjoinPreds p.2.2) (conjoinPreds p.2.1) _ _ wl hwidth hR]
      rw [joinRows_inner_and, joinRows_inner_and]
      exact joinRows_inner_congr_pred (fun x => by
        rw [htest x, test_and, test_and, Bool.and_assoc])
    · split
      · next hboth hleft =>
        have hright_empty : p.2.1 = [] := by
          cases hr : p.2.1 with
          | nil => rfl
          | cons _ _ => simp [hleft, hr] at hboth
        rw [hkeep]
        change joinRows .inner (conjoinPreds p.2.2)
          ((read (tables db g) a).filter (test (conjoinPreds p.1)))
          (read (tables db g) b) none =
          joinRows .inner pred (read (tables db g) a) (read (tables db g) b) none
        rw [← joinRows_inner_filter_left (conjoinPreds p.2.2) (conjoinPreds p.1) _ _ wl hwidth hL]
        rw [joinRows_inner_and]
        exact joinRows_inner_congr_pred (fun x => by
          rw [htest x, hright_empty, test_and]
          change (test (conjoinPreds p.1) x && test (conjoinPreds p.2.2) x) =
            (test (conjoinPreds p.1) x && true && test (conjoinPreds p.2.2) x)
          simp)
      · next hne hboth hleft =>
        have hleft_empty : p.1 = [] := by
          cases hl : p.1 with
          | nil => rfl
          | cons _ _ => simp [hl] at hleft
        rw [hkeep]
        change joinRows .inner (conjoinPreds p.2.2)
          (read (tables db g) a)
          ((read (tables db g) b).filter
            (test (conjoinPreds (p.2.1.map (existPredShiftDown wl))))) none =
          joinRows .inner pred (read (tables db g) a) (read (tables db g) b) none
        rw [conjoinPreds_map_shiftDown]
        rw [← joinRows_inner_filter_right (conjoinPreds p.2.2) (conjoinPreds p.2.1) _ _ wl hwidth hR]
        rw [joinRows_inner_and]
        exact joinRows_inner_congr_pred (fun x => by
          rw [htest x, hleft_empty, test_and]
          change (test (conjoinPreds p.2.1) x && test (conjoinPreds p.2.2) x) =
            (true && test (conjoinPreds p.2.1) x && test (conjoinPreds p.2.2) x)
          simp)

/-- Keep correlated branches together on each side of a mixed OR. The
    single-column factors and bounds are handled by pred.or-factor. -/
private def branchConditions (keep : Pred → Bool) (d : Pred) : List Pred :=
  let factored := (d.localCondition keep).factorFilter
  (splitConjuncts factored).filter fun q => match q with
    | .or .. => keep q && (singleColOfPred q).isNone
    | _ => false

private theorem branchConditions_sound {keep : Pred → Bool} {d q : Pred} {r : Row}
    (hd : test d r = true) (hq : q ∈ branchConditions keep d) : test q r = true := by
  have h := Pred.localCondition_sound keep r d hd
  rw [← Pred.factorFilter_sound] at h
  exact test_of_mem_splitConjuncts h (List.mem_filter.mp hq).1

private def addBranchConditions (wl : Nat) (p : Pred) : Pred :=
  let cs := (splitConjuncts p).filter fun d => match d with
    | .or .. => !predColsBelow wl d && !existPredColsFrom wl d
    | _ => false
  let qs := cs.flatMap fun d =>
    branchConditions (predColsBelow wl) d ++ branchConditions (existPredColsFrom wl) d
  if qs.isEmpty then p else .and p (conjoinPreds qs)

private theorem addBranchConditions_test (wl : Nat) (p : Pred) (r : Row) :
    test (addBranchConditions wl p) r = test p r := by
  unfold addBranchConditions
  dsimp only
  split
  · rfl
  rw [test_and, test_conjoinPreds]
  cases hp : test p r
  · rfl
  rw [Bool.true_and, List.all_eq_true]
  intro q hq
  obtain ⟨d, hd, h⟩ := List.mem_flatMap.mp hq
  have htest := test_of_mem_splitConjuncts hp (List.mem_filter.mp hd).1
  rcases List.mem_append.mp h with h | h
  · exact branchConditions_sound htest h
  · exact branchConditions_sound htest h

/-- Apply redundant branch filters once, after join order is fixed. The
    iterative logical pass uses only the core split so the unchanged mixed
    residual does not create another copy of the filters on each iteration. -/
def splitInnerJoinWithWidth (wl : Nat) (n : Node) (pred : Pred) (a b : Nat)
    (absorb : Bool) : Replacement :=
  splitInnerJoinCore wl n (addBranchConditions wl pred) a b absorb

theorem splitInnerJoinWithWidth_sound (db : DB) (g : Graph) (wl : Nat) (n : Node)
    (pred : Pred) (a b : Nat) (absorb : Bool)
    (hwidth : ∀ r ∈ read (tables db g) a, r.length = wl)
    (hkeep : n.exec db (read (tables db g)) =
      joinRows .inner pred (read (tables db g) a) (read (tables db g) b) none) :
    (splitInnerJoinWithWidth wl n pred a b absorb).result db g = n.exec db (read (tables db g)) := by
  apply splitInnerJoinCore_sound _ _ _ _ _ _ _ _ hwidth
  rw [hkeep]
  exact joinRows_inner_congr_pred fun x => (addBranchConditions_test wl pred x).symm

private structure TypedExpansion (sources : Schemas) where
  apply : Graph → Node → Replacement
  sound : ∀ db, db.Conforms sources → ∀ g n,
    (apply g n).result db g = n.exec db (read (tables db g))

private def TypedExpansion.rebuildGraph {sources : Schemas} (r : TypedExpansion sources) :
    Graph → Rebuild
  | [] => ⟨[], id⟩
  | n :: g =>
    let b := TypedExpansion.rebuildGraph r g
    let node := n.mapRefs b.translate
    b.prepend (r.apply b.graph node)

private theorem TypedExpansion.correct {sources : Schemas} (r : TypedExpansion sources)
    {db : DB} (hdb : db.Conforms sources) (g : Graph) (i : Nat) :
    let b := TypedExpansion.rebuildGraph r g
    read (tables db b.graph) (b.translate i) = read (tables db g) i := by
  induction g generalizing i with
  | nil => rfl
  | cons n g ih =>
    let b := TypedExpansion.rebuildGraph r g
    let node := n.mapRefs b.translate
    let a := r.apply b.graph node
    cases i with
    | succ i =>
      exact (read_append db a.nodes b.graph (b.translate i)).trans (ih i)
    | zero =>
      change a.result db b.graph = n.exec db (read (tables db g))
      rw [r.sound db hdb b.graph node]
      unfold node
      rw [mapRefs_exec]
      exact exec_congr _ _ _ _ (fun i _ => ih i)

private def TypedExpansion.stepMultiRoot {sources : Schemas} (r : TypedExpansion sources)
    (m : MultiRoot) : MultiRoot :=
  let b := TypedExpansion.rebuildGraph r m.graph
  let next : MultiRoot := ⟨b.graph, m.roots.map b.translate⟩
  let out := next.trim.prune
  if out.valid then out else m

private theorem TypedExpansion.stepMultiRoot_eval {sources : Schemas} (r : TypedExpansion sources)
    (m : MultiRoot) {db : DB} (hdb : db.Conforms sources) :
    (TypedExpansion.stepMultiRoot r m).eval db = m.eval db := by
  unfold stepMultiRoot
  dsimp only
  split
  · next hvalid =>
    rw [MultiRoot.prune_correct db _, MultiRoot.trim_correct db _]
    simp only [MultiRoot.eval, evalRoots, List.map_map]
    apply List.map_congr_left
    intro i _
    exact TypedExpansion.correct r hdb m.graph i
  · rfl

private theorem TypedExpansion.stepMultiRoot_roots_length {sources : Schemas}
    (r : TypedExpansion sources) (m : MultiRoot) :
    (TypedExpansion.stepMultiRoot r m).roots.length = m.roots.length := by
  unfold stepMultiRoot
  dsimp only
  split
  · simp only [MultiRoot.prune, MultiRoot.trim]
    cases hm : m.roots.map (TypedExpansion.rebuildGraph r m.graph).translate with
    | nil =>
      have : m.roots.length = 0 := by simpa using congrArg List.length hm
      simp [this]
    | cons x xs =>
      cases xs with
      | nil =>
        have : m.roots.length = 1 := by simpa using congrArg List.length hm
        simp [MultiRoot.single, this]
      | cons y ys =>
        have : m.roots.length = ys.length + 2 := by simpa using congrArg List.length hm
        simp [this]
  · rfl

private def TypedExpansion.iterate {sources : Schemas} (r : TypedExpansion sources) :
    Nat → MultiRoot → MultiRoot
  | 0, m => m
  | k + 1, m =>
    let next := TypedExpansion.stepMultiRoot r m
    if next == m then m else TypedExpansion.iterate r k next

private theorem TypedExpansion.iterate_eval {sources : Schemas} (r : TypedExpansion sources)
    (k : Nat) (m : MultiRoot) {db : DB} (hdb : db.Conforms sources) :
    (TypedExpansion.iterate r k m).eval db = m.eval db := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih =>
    unfold iterate
    dsimp only
    split
    · rfl
    · exact (ih (TypedExpansion.stepMultiRoot r m)).trans (TypedExpansion.stepMultiRoot_eval r m hdb)

private theorem TypedExpansion.iterate_roots_length {sources : Schemas} (r : TypedExpansion sources)
    (k : Nat) (m : MultiRoot) :
    (TypedExpansion.iterate r k m).roots.length = m.roots.length := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih =>
    unfold iterate
    dsimp only
    split
    · rfl
    · exact (ih (TypedExpansion.stepMultiRoot r m)).trans
        (TypedExpansion.stepMultiRoot_roots_length r m)

private theorem test_partition_conjoin (f : Pred → Bool) (p : Pred) (row : Row) :
    (test (conjoinPreds ((splitConjuncts p).partition f).1) row &&
      test (conjoinPreds ((splitConjuncts p).partition f).2) row) = test p row := by
  rw [test_conjoinPreds, test_conjoinPreds, List.partition_eq_filter_filter]
  dsimp only
  rw [← test_splitConjuncts p row]
  induction splitConjuncts p with
  | nil => rfl
  | cons c cs ih =>
    cases hfc : f c with
    | true =>
      simp only [List.filter_cons, Function.comp_apply, hfc, ↓reduceIte, Bool.not_true,
        Bool.false_eq_true, List.all_cons, Bool.and_assoc, ih]
    | false =>
      simp only [List.filter_cons, Function.comp_apply, hfc, Bool.false_eq_true, ↓reduceIte,
        Bool.not_false, List.all_cons]
      rw [Bool.and_left_comm, ih]

private def shouldSplitCalcChild : Node → Bool
  | .join .. | .correlate .. | .project .. | .filter .. | .calc .. => true
  | _ => false

private def deepFilterPushExpansion (sources : Schemas) : TypedExpansion sources where
  apply g n := match n with
    | .join .inner q a b =>
      match schemaWidth sources g a with
      | some wl => splitInnerJoinCore wl n q a b false
      | none => .keep n
    | .calc p es i =>
      if p != .const true && shouldSplitCalcChild (prior g i) then
        ⟨[.project es 0, .filter p i], 0⟩
      else .keep n
    | .filter p i =>
      if p == .const true then .keep n
      else
        match prior g i with
        | .project es j =>
          ⟨[.project es 0, .filter ((Lineage.projection es).predicate p) j], 0⟩
        | .calc q es j =>
          ⟨[.project es 0, .filter (.and q ((Lineage.projection es).predicate p)) j], 0⟩
        | .filter q j =>
          ⟨[.filter (.and p q) j], 0⟩
        | .join .semi q a b =>
          ⟨[.join .semi q 0 (b + 1), .filter p a], 0⟩
        | .join .anti q a b =>
          ⟨[.join .anti q 0 (b + 1), .filter p a], 0⟩
        | .correlate .semi q f a b =>
          ⟨[.correlate .semi q f 0 (b + 1), .filter p a], 0⟩
        | .correlate .anti q f a b =>
          ⟨[.correlate .anti q f 0 (b + 1), .filter p a], 0⟩
        | .join .inner q a b =>
          match schemaWidth sources g a with
          | some wl => splitInnerJoinCore wl n (.and p q) a b true
          | none => .keep n
        | .join (.left rw) q a b =>
          match schemaWidth sources g a with
          | some wl =>
            if predNullRejectsRight wl p then
              splitInnerJoinCore wl n (.and p q) a b true
            else
              let (leftOnly, rest) := (splitConjuncts p).partition (predColsBelow wl)
              if leftOnly.isEmpty then .keep n
              else if rest.isEmpty then
                ⟨[.join (.left rw) q 0 (b + 1), .filter (conjoinPreds leftOnly) a], 0⟩
              else
                ⟨[.filter (conjoinPreds rest) 0, .join (.left rw) q 0 (b + 1),
                  .filter (conjoinPreds leftOnly) a], 0⟩
          | none => .keep n
        | .join (.right lw) q a b =>
          if schemaWidth sources g a == some lw then
            let (rightOnly, rest) := (splitConjuncts p).partition (existPredColsFrom lw)
            if rightOnly.isEmpty then .keep n
            else if rest.isEmpty then
              ⟨[.join (.right lw) q (a + 1) 0,
                .filter (conjoinPreds (rightOnly.map (existPredShiftDown lw))) b], 0⟩
            else
              ⟨[.filter (conjoinPreds rest) 0, .join (.right lw) q (a + 1) 0,
                .filter (conjoinPreds (rightOnly.map (existPredShiftDown lw))) b], 0⟩
          else .keep n
        | _ => .keep n
    | _ => .keep n
  sound := by
    intro db hdb g n
    cases n with
    | join kind q a b =>
      cases kind with
      | inner =>
        dsimp only
        cases hw : schemaWidth sources g a with
        | none => rfl
        | some wl =>
          exact splitInnerJoinCore_sound db g wl (.join .inner q a b) q a b false
            (widthAt_of_schema hw hdb) rfl
      | _ => rfl
    | «calc» p es i =>
      dsimp only
      split
      · rfl
      · rfl
    | filter p i =>
      dsimp only
      split
      · rfl
      · have hnode := (prior_exec db g i).symm
        cases hi : prior g i with
        | project es j =>
          rw [hi] at hnode
          have hp : test ((Lineage.projection es).predicate p) = test p ∘ project es :=
            (Lineage.projection es).test_predicate p
          change ((read (tables db g) j).filter
              (test ((Lineage.projection es).predicate p))).map (project es) =
            (read (tables db g) i).filter (test p)
          rw [hnode]
          simp only [Node.exec, List.filter_map, hp]
        | «calc» q es j =>
          rw [hi] at hnode
          have hp : test ((Lineage.projection es).predicate p) = test p ∘ project es :=
            (Lineage.projection es).test_predicate p
          change ((read (tables db g) j).filter
              (test (.and q ((Lineage.projection es).predicate p)))).map (project es) =
            (read (tables db g) i).filter (test p)
          rw [hnode]
          simp only [Node.exec]
          rw [List.filter_map, ← hp, List.filter_filter]
          congr 1
          apply List.filter_congr
          intro r _
          simp [test_and, Bool.and_comm]
        | filter q j =>
          rw [hi] at hnode
          change (read (tables db g) j).filter (test (.and p q)) =
            (read (tables db g) i).filter (test p)
          rw [hnode]
          simp only [Node.exec, List.filter_filter]
          apply List.filter_congr
          intro r _
          simp [test_and, Bool.and_comm]
        | join kind q a b =>
          rw [hi] at hnode
          cases kind with
          | semi =>
            change joinRows .semi q ((read (tables db g) a).filter (test p)) (read (tables db g) b) =
              (read (tables db g) i).filter (test p)
            rw [hnode]
            simp only [Node.exec, joinRows, limitRows, List.filter_filter]
            exact List.filter_congr (fun _ _ => Bool.and_comm ..)
          | anti =>
            change joinRows .anti q ((read (tables db g) a).filter (test p)) (read (tables db g) b) =
              (read (tables db g) i).filter (test p)
            rw [hnode]
            simp only [Node.exec, joinRows, limitRows, List.filter_filter]
            exact List.filter_congr (fun _ _ => Bool.and_comm ..)
          | inner =>
            dsimp only
            cases hw : schemaWidth sources g a with
            | none => rfl
            | some wl =>
              apply splitInnerJoinCore_sound db g wl (.filter p i) (.and p q) a b true
                (widthAt_of_schema hw hdb)
              change (read (tables db g) i).filter (test p) =
                joinRows .inner (.and p q) (read (tables db g) a) (read (tables db g) b) none
              rw [hnode]
              exact joinRows_inner_and p q (read (tables db g) a) (read (tables db g) b)
          | left rw =>
            dsimp only
            cases hw : schemaWidth sources g a with
            | none => rfl
            | some wl =>
              dsimp only
              have hwidth := widthAt_of_schema hw hdb
              split
              · next hrej =>
                apply splitInnerJoinCore_sound db g wl (.filter p i) (.and p q) a b true hwidth
                change (read (tables db g) i).filter (test p) =
                  joinRows .inner (.and p q) (read (tables db g) a) (read (tables db g) b) none
                rw [hnode]
                simp only [Node.exec]
                rw [filter_leftJoin_eq_innerJoin p q _ _ hwidth hrej]
                exact joinRows_inner_and p q (read (tables db g) a) (read (tables db g) b)
              · set parts := (splitConjuncts p).partition (predColsBelow wl) with hparts
                have hleftBelow : predColsBelow wl (conjoinPreds parts.1) = true := by
                  apply predColsBelow_conjoinPreds'
                  intro c hc
                  rw [hparts, List.partition_eq_filter_filter] at hc
                  exact (List.mem_filter.mp hc).2
                have htestEq : ∀ row : Row,
                    (test (conjoinPreds parts.1) row && test (conjoinPreds parts.2) row) =
                      test p row := fun row => by
                  rw [hparts]
                  exact test_partition_conjoin (predColsBelow wl) p row
                split
                · rfl
                · split
                  · next hrest =>
                    have hrestNil : parts.2 = [] := List.isEmpty_iff.mp hrest
                    change joinRows (.left rw) q
                        ((read (tables db g) a).filter (test (conjoinPreds parts.1)))
                        (read (tables db g) b) none =
                      (read (tables db g) i).filter (test p)
                    rw [hnode]
                    simp only [Node.exec]
                    rw [← filter_leftJoin_push_left (conjoinPreds parts.1) q _ _ hwidth hleftBelow]
                    apply List.filter_congr
                    intro row _
                    have h := htestEq row
                    rw [hrestNil] at h
                    simpa [conjoinPreds, test, Pred.eval, Truth.accept] using h
                  · change (joinRows (.left rw) q
                        ((read (tables db g) a).filter (test (conjoinPreds parts.1)))
                        (read (tables db g) b) none).filter (test (conjoinPreds parts.2)) =
                      (read (tables db g) i).filter (test p)
                    rw [hnode]
                    simp only [Node.exec]
                    rw [← filter_leftJoin_push_left (conjoinPreds parts.1) q _ _ hwidth hleftBelow,
                      List.filter_filter]
                    apply List.filter_congr
                    intro row _
                    rw [Bool.and_comm]
                    exact htestEq row
          | right lw =>
            dsimp only
            split
            · next hw =>
              have hwidth := widthAt_of_schema (beq_iff_eq.mp hw) hdb
              set parts := (splitConjuncts p).partition (existPredColsFrom lw) with hparts
              have hrightFrom : existPredColsFrom lw (conjoinPreds parts.1) = true := by
                apply existPredColsFrom_conjoinPreds
                intro c hc
                rw [hparts, List.partition_eq_filter_filter] at hc
                exact (List.mem_filter.mp hc).2
              have htestEq : ∀ row : Row,
                  (test (conjoinPreds parts.1) row && test (conjoinPreds parts.2) row) =
                    test p row := fun row => by
                rw [hparts]
                exact test_partition_conjoin (existPredColsFrom lw) p row
              split
              · rfl
              · split
                · next hrest =>
                  have hrestNil : parts.2 = [] := List.isEmpty_iff.mp hrest
                  change joinRows (.right lw) q (read (tables db g) a)
                      ((read (tables db g) b).filter
                        (test (conjoinPreds (parts.1.map (existPredShiftDown lw))))) none =
                    (read (tables db g) i).filter (test p)
                  rw [hnode]
                  simp only [Node.exec]
                  rw [conjoinPreds_map_shiftDown]
                  rw [← joinRows_right_filter_right lw q (conjoinPreds parts.1) _ _ hwidth hrightFrom]
                  apply List.filter_congr
                  intro row _
                  have h := htestEq row
                  rw [hrestNil] at h
                  simpa [conjoinPreds, test, Pred.eval, Truth.accept] using h
                · change (joinRows (.right lw) q (read (tables db g) a)
                      ((read (tables db g) b).filter
                        (test (conjoinPreds (parts.1.map (existPredShiftDown lw))))) none).filter
                      (test (conjoinPreds parts.2)) =
                    (read (tables db g) i).filter (test p)
                  rw [hnode]
                  simp only [Node.exec]
                  rw [conjoinPreds_map_shiftDown]
                  rw [← joinRows_right_filter_right lw q (conjoinPreds parts.1) _ _ hwidth hrightFrom,
                    List.filter_filter]
                  apply List.filter_congr
                  intro row _
                  rw [Bool.and_comm]
                  exact htestEq row
            · rfl
          | full _ _ => rfl
        | correlate kind q f a b =>
          rw [hi] at hnode
          cases kind with
          | semi =>
            change joinRows .semi q ((read (tables db g) a).filter (test p))
                (read (tables db g) b) f =
              (read (tables db g) i).filter (test p)
            rw [hnode]
            simp only [Node.exec, joinRows, limitRows, List.filter_filter]
            exact List.filter_congr (fun _ _ => Bool.and_comm ..)
          | anti =>
            change joinRows .anti q ((read (tables db g) a).filter (test p))
                (read (tables db g) b) f =
              (read (tables db g) i).filter (test p)
            rw [hnode]
            simp only [Node.exec, joinRows, limitRows, List.filter_filter]
            exact List.filter_congr (fun _ _ => Bool.and_comm ..)
          | _ => rfl
        | _ => rfl
    | _ => rfl

/-- Multi-level schema-typed pass pushing filters through projections, outer/semi/anti joins,
and nested inner joins / cross-products to fixed point (bounded by 16 rounds). -/
def deepFilterPushPass (sources : Schemas) : TypedBagPass sources where
  name := "pred.split-inner-join"
  run := TypedExpansion.iterate (deepFilterPushExpansion sources) 16
  preserves m := by
    refine ⟨TypedExpansion.iterate_roots_length (deepFilterPushExpansion sources) 16 m,
      fun k hk db hdb => ?_⟩
    have hev := TypedExpansion.iterate_eval (deepFilterPushExpansion sources) 16 m hdb
    change BagEq (((TypedExpansion.iterate (deepFilterPushExpansion sources) 16 m).eval db)[k]?.getD [])
      ((m.eval db)[k]?.getD [])
    rw [hev]
    exact BagEq.refl _

end SummonDB.DAG
