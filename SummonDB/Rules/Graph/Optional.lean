import SummonDB.Rewrite.Registry.Core
import SummonDB.Metadata.Width
import SummonDB.Metadata.Cardinality
import SummonDB.Rules.Predicate.Remap
import SummonDB.Rules.Join.Elimination

namespace SummonDB.DAG

/-!
# Optional One-Step Traversal Fusion (`graph.optional-traverse-fuse`)

Certified exact-order fusion rules for optional one-step graph traversals:

1. **UNION ALL seed fusion**: fuses
   `.union true (optStep w p a e) (optStep w p b e)` (where each branch is `.join (.left w) p _ e`
   or unbounded `.correlate (.left w) p none _ e`) into `.join (.left w) p (.union true a b) e`.
2. **Inner-condition fusion into optional traversal**: fuses
   `.join (.left w) p a (.filter q e)` or `.correlate (.left w) p none a (.filter q e)` into
   `.join (.left w) (.and p (predShiftCols wl q)) a e` when `rowWidthProperty` certifies uniform
   left width `wl`, preserving one NULL-padded row per unmatched input even when edges match `p`
   but fail `q`.
3. **Inner + NULL-padded anti-connection fusion**: fuses
   `.union true (innerStep p a e) (paddedAnti w p a e)` (in either branch order, with either
   typed NULL-row cross-join padding or identity+NULL projection padding) into
   `.join (.left w) p a e` when `cardProperty` certifies `upper ≤ 1` on `a`, preserving exact
   row order and emitting one padded row per unmatched input.
-/

/-! ## Core Semantic Lemmas -/

private theorem flatMap_congr_eq {α β : Type} {xs : List α} {f g : α → List β}
    (h : ∀ x ∈ xs, f x = g x) : xs.flatMap f = xs.flatMap g := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    simp only [List.flatMap_cons]
    rw [h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

private theorem filter_congr_eq {α : Type} {xs : List α} {p q : α → Bool}
    (h : ∀ x ∈ xs, p x = q x) : xs.filter p = xs.filter q := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    simp only [List.filter_cons, h a (List.mem_cons_self ..),
      ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

private theorem filter_map_append_left (p : Pred) (a : Row) (r : Table) :
    (r.map (a ++ ·)).filter (test p) = (r.filter fun b => test p (a ++ b)).map (a ++ ·) := by
  induction r with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.map_cons, List.filter_cons]
    cases hp : test p (a ++ b) <;> simp [ih]

private theorem replicate_null_eq_of_all {pad : Row} (h : pad.all (· == .null) = true) :
    pad = List.replicate pad.length .null := by
  induction pad with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨rfl, hxs⟩
    simp only [List.length_cons, List.replicate_succ]
    exact congrArg (Cell.null :: ·) (ih hxs)

private theorem joinRows_inner_true_singleton (l : Table) (pad : Row) :
    joinRows .inner (.const true) l [pad] = l.map (· ++ pad) := by
  simp only [joinRows]
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, List.map_nil] at ih
    simp only [List.flatMap_cons, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      List.filter_cons, test, Pred.eval, Truth.accept, Option.getD_some, ↓reduceIte, ih]

/-- Distributivity of left-outer one-step traversal over `UNION ALL` seeds. -/
theorem joinRows_left_union_left (w : Nat) (p : Pred) (a b e : Table) :
    joinRows (.left w) p (a ++ b) e = joinRows (.left w) p a e ++ joinRows (.left w) p b e := by
  simp [joinRows, List.flatMap_append]

/-- Fusing an inner edge filter `q` into an optional one-step traversal preserves exact row
order, multiplicities, and one NULL-padded row per unmatched input. -/
theorem joinRows_left_filter_right (w wl : Nat) (p q : Pred) (l r : Table)
    (hl : ∀ a ∈ l, a.length = wl) :
    joinRows (.left w) p l (r.filter (test q)) =
      joinRows (.left w) (.and p (predShiftCols wl q)) l r := by
  simp only [joinRows, limitRows]
  apply flatMap_congr_eq
  intro a ha
  congr 1
  rw [List.filter_filter]
  apply filter_congr_eq
  intro b _
  have hlen : a.length = wl := hl a ha
  rw [test_and, ← hlen, pred_test_shiftCols_append, Bool.and_comm]

/-- Fusing a matched inner traversal and a NULL-padded anti-traversal into a single optional
one-step traversal preserves exact row order whenever the seed has at most one row. -/
theorem joinRows_inner_union_anti_pad (w : Nat) (p : Pred) (l r : Table)
    (hlen : l.length ≤ 1) :
    joinRows .inner p l r ++ (joinRows .anti p l r).map (· ++ List.replicate w .null) =
      joinRows (.left w) p l r := by
  cases l with
  | nil => simp [joinRows]
  | cons a tl =>
    cases tl with
    | cons _ _ => simp at hlen
    | nil =>
      simp only [joinRows, limitRows, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        filter_map_append_left, List.filter_cons, List.filter_nil]
      cases h : r.filter (fun b => test p (a ++ b)) with
      | nil => simp [extend]
      | cons b bs => simp [extend]

/-- Symmetric branch-order version of `joinRows_inner_union_anti_pad`. -/
theorem joinRows_anti_pad_union_inner (w : Nat) (p : Pred) (l r : Table)
    (hlen : l.length ≤ 1) :
    (joinRows .anti p l r).map (· ++ List.replicate w .null) ++ joinRows .inner p l r =
      joinRows (.left w) p l r := by
  cases l with
  | nil => simp [joinRows]
  | cons a tl =>
    cases tl with
    | cons _ _ => simp at hlen
    | nil =>
      simp only [joinRows, limitRows, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        filter_map_append_left, List.filter_cons, List.filter_nil]
      cases h : r.filter (fun b => test p (a ++ b)) with
      | nil => simp [extend]
      | cons b bs => simp [extend]

/-! ## Step Matchers and Guards -/

/-- Match an optional one-step traversal (`.join (.left w)` or unbounded `.correlate (.left w)`). -/
def matchOptionalStep : Node → Option (Nat × Pred × Nat × Nat)
  | .join (.left w) p a e => some (w, p, a, e)
  | .correlate (.left w) p none a e => some (w, p, a, e)
  | _ => none

private theorem matchOptionalStep_exec (db : DB) (get : Nat → Table) {n : Node}
    {w : Nat} {p : Pred} {a e : Nat}
    (h : matchOptionalStep n = some (w, p, a, e)) :
    n.exec db get = joinRows (.left w) p (get a) (get e) := by
  cases n with
  | join k q i j =>
    cases k with
    | left w' =>
      simp only [matchOptionalStep, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl, rfl⟩
      rfl
    | _ => simp [matchOptionalStep] at h
  | correlate k q fetch i j =>
    cases k with
    | left w' =>
      cases fetch with
      | none =>
        simp only [matchOptionalStep, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl, rfl⟩
        rfl
      | some _ => simp [matchOptionalStep] at h
    | _ => simp [matchOptionalStep] at h
  | _ => simp [matchOptionalStep] at h

/-- Match an inner one-step traversal (`.join .inner` or unbounded `.correlate .inner`). -/
def matchInnerStep : Node → Option (Pred × Nat × Nat)
  | .join .inner p a e => some (p, a, e)
  | .correlate .inner p none a e => some (p, a, e)
  | _ => none

private theorem matchInnerStep_exec (db : DB) (get : Nat → Table) {n : Node}
    {p : Pred} {a e : Nat}
    (h : matchInnerStep n = some (p, a, e)) :
    n.exec db get = joinRows .inner p (get a) (get e) := by
  cases n with
  | join k q i j =>
    cases k with
    | inner =>
      simp only [matchInnerStep, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      rfl
    | _ => simp [matchInnerStep] at h
  | correlate k q fetch i j =>
    cases k with
    | inner =>
      cases fetch with
      | none =>
        simp only [matchInnerStep, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩
        rfl
      | some _ => simp [matchInnerStep] at h
    | _ => simp [matchInnerStep] at h
  | _ => simp [matchInnerStep] at h

/-- Match an anti one-step traversal (`.join .anti` or unbounded `.correlate .anti`). -/
def matchAntiStep : Node → Option (Pred × Nat × Nat)
  | .join .anti p a e => some (p, a, e)
  | .correlate .anti p none a e => some (p, a, e)
  | _ => none

private theorem matchAntiStep_exec (db : DB) (get : Nat → Table) {n : Node}
    {p : Pred} {a e : Nat}
    (h : matchAntiStep n = some (p, a, e)) :
    n.exec db get = joinRows .anti p (get a) (get e) := by
  cases n with
  | join k q i j =>
    cases k with
    | anti =>
      simp only [matchAntiStep, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      rfl
    | _ => simp [matchAntiStep] at h
  | correlate k q fetch i j =>
    cases k with
    | anti =>
      cases fetch with
      | none =>
        simp only [matchAntiStep, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩
        rfl
      | some _ => simp [matchAntiStep] at h
    | _ => simp [matchAntiStep] at h
  | _ => simp [matchAntiStep] at h

/-- Match a NULL-padded anti one-step traversal, either via a typed singleton NULL-row
cross-join or via an identity-plus-NULL-literals projection. -/
def matchPaddedAnti (g : Graph) : Node → Option (Nat × Pred × Nat × Nat)
  | .join .inner (.const true) antiIdx padIdx =>
    match matchAntiStep (prior g antiIdx), prior g padIdx with
    | some (p, a, e), .values _ [pad] =>
      if pad.all (· == .null) then some (pad.length, p, a, e) else none
    | _, _ => none
  | .project es antiIdx =>
    match matchAntiStep (prior g antiIdx) with
    | some (p, a, e) =>
      match DAG.read (tabulate rowWidthProperty.derive g) a with
      | some wl =>
        let w := es.length - wl
        if wl ≤ es.length && es == identityExprs wl ++ List.replicate w (.lit .null) then
          some (w, p, a, e)
        else none
      | none => none
    | none => none
  | _ => none

private theorem matchPaddedAnti_exec (db : DB) (g : Graph) {n : Node}
    {w : Nat} {p : Pred} {a e : Nat}
    (h : matchPaddedAnti g n = some (w, p, a, e)) :
    n.exec db (read (tables db g)) =
      (joinRows .anti p (read (tables db g) a) (read (tables db g) e)).map
        (· ++ List.replicate w .null) := by
  cases n with
  | join k q antiIdx padIdx =>
    cases k with
    | inner =>
      cases q with
      | const bv =>
        cases bv with
        | false => simp [matchPaddedAnti] at h
        | true =>
          simp only [matchPaddedAnti] at h
          cases ha : matchAntiStep (prior g antiIdx) with
          | none => simp [ha] at h
          | some triple =>
            rcases triple with ⟨p', a', e'⟩
            cases hp : prior g padIdx with
            | values _ rows =>
              cases rows with
              | nil => simp [ha, hp] at h
              | cons pad rest =>
                cases rest with
                | cons _ _ => simp [ha, hp] at h
                | nil =>
                  simp only [ha, hp] at h
                  split at h
                  · next hall =>
                    simp only [Option.some.injEq, Prod.mk.injEq] at h
                    rcases h with ⟨rfl, rfl, rfl, rfl⟩
                    simp only [Node.exec]
                    rw [← prior_exec db g antiIdx, matchAntiStep_exec db _ ha,
                      ← prior_exec db g padIdx, hp]
                    simp only [Node.exec, joinRows_inner_true_singleton]
                    rw [← replicate_null_eq_of_all hall]
                  · cases h
            | _ => simp [ha, hp] at h
      | _ => simp [matchPaddedAnti] at h
    | _ => simp [matchPaddedAnti] at h
  | project es antiIdx =>
    simp only [matchPaddedAnti] at h
    cases ha : matchAntiStep (prior g antiIdx) with
    | none => simp [ha] at h
    | some triple =>
      rcases triple with ⟨p', a', e'⟩
      simp only [ha] at h
      cases hw : DAG.read (tabulate rowWidthProperty.derive g) a' with
      | none => simp [hw] at h
      | some wl =>
        simp only [hw] at h
        split at h
        · next hcond =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl, rfl⟩
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
          rcases hcond with ⟨_, hes⟩
          simp only [Node.exec]
          rw [← prior_exec db g antiIdx, matchAntiStep_exec db _ ha]
          apply List.map_congr_left
          intro row hrow
          have hmem : row ∈ read (tables db g) a' := by
            simp only [joinRows, List.mem_filter] at hrow
            exact hrow.1
          have hlen : row.length = wl :=
            Property.correct rowWidthProperty db trivial g a' wl hw row hmem
          have hrep : List.replicate (es.length - wl) (Expr.lit .null) =
              (List.replicate (es.length - wl) Cell.null).map .lit := by
            simp [List.map_replicate]
          calc
            SummonDB.project es row
                = SummonDB.project (identityExprs wl ++ List.replicate (es.length - wl) (.lit .null)) row := by
                  exact congrArg (fun xs => SummonDB.project xs row) hes
            _ = SummonDB.project (identityExprs row.length ++ (List.replicate (es.length - wl) Cell.null).map .lit) row := by
                  rw [hrep, hlen]
            _ = row ++ List.replicate (es.length - wl) Cell.null :=
                  project_append_lits row (List.replicate (es.length - wl) Cell.null)
        · cases h
  | _ => simp [matchPaddedAnti] at h

/-- Certified guard checking `upper ≤ 1` for node `a` using `cardProperty`. -/
def isAtMostOneRow (g : Graph) (a : Nat) : Bool :=
  match (DAG.read (cardBounds TableBounds.none g) a).upper with
  | some u => decide (u ≤ 1)
  | none => false

private theorem isAtMostOneRow_sound (db : DB) (g : Graph) (a : Nat)
    (h : isAtMostOneRow g a = true) :
    (read (tables db g) a).length ≤ 1 := by
  unfold isAtMostOneRow at h
  cases hu : (DAG.read (cardBounds TableBounds.none g) a).upper with
  | none => simp [hu] at h
  | some u =>
    simp only [hu, decide_eq_true_eq] at h
    have hcard : (DAG.read (cardBounds TableBounds.none g) a).holds (read (tables db g) a) :=
      (cardProperty TableBounds.none).correct db (fun _ => CardBound.holds_unknown _) g a
    exact Nat.le_trans (hcard.2 u hu) h

/-! ## Certified `Expansion` and `Rule` -/

private def fuseUnionOptional (g : Graph) (i j : Nat) : Replacement :=
  let keep := Replacement.keep (.union true i j)
  let ni := prior g i
  let nj := prior g j
  match matchOptionalStep ni, matchOptionalStep nj with
  | some (w, p, a, e), some (w', p', b, e') =>
    if w == w' && p == p' && e == e' then
      ⟨[.join (.left w) p 0 (e + 1), .union true a b], 0⟩
    else keep
  | _, _ =>
    match matchInnerStep ni, matchPaddedAnti g nj with
    | some (p, a, e), some (w, p', a', e') =>
      if p == p' && a == a' && e == e' && isAtMostOneRow g a then
        ⟨[.join (.left w) p a e], 0⟩
      else keep
    | _, _ =>
      match matchPaddedAnti g ni, matchInnerStep nj with
      | some (w, p', a', e'), some (p, a, e) =>
        if p == p' && a == a' && e == e' && isAtMostOneRow g a then
          ⟨[.join (.left w) p a e], 0⟩
        else keep
      | _, _ => keep

private theorem fuseUnionOptional_sound (db : DB) (g : Graph) (i j : Nat) :
    (fuseUnionOptional g i j).result db g =
      setRows true (read (tables db g) i ++ read (tables db g) j) := by
  unfold fuseUnionOptional
  dsimp only
  cases hi : matchOptionalStep (prior g i) with
  | some opt1 =>
    rcases opt1 with ⟨w, p, a, e⟩
    cases hj : matchOptionalStep (prior g j) with
    | some opt2 =>
      rcases opt2 with ⟨w', p', b, e'⟩
      dsimp only
      split
      · next hcond =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        rcases hcond with ⟨⟨rfl, rfl⟩, rfl⟩
        change joinRows (.left w) p
            (setRows true (read (tables db g) a ++ read (tables db g) b))
            (read (tables db g) e) =
          setRows true (read (tables db g) i ++ read (tables db g) j)
        simp only [setRows, ↓reduceIte]
        rw [← prior_exec db g i, matchOptionalStep_exec db _ hi,
          ← prior_exec db g j, matchOptionalStep_exec db _ hj,
          joinRows_left_union_left]
      · rfl
    | none =>
      dsimp only
      split
      · next p1 a1 e1 w2 p2 a2 e2 hinner hanti =>
        split
        · next hcond =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hcond
          rcases hcond with ⟨⟨⟨rfl, rfl⟩, rfl⟩, hone⟩
          change joinRows (.left w2) p1 (read (tables db g) a1) (read (tables db g) e1) =
            setRows true (read (tables db g) i ++ read (tables db g) j)
          simp only [setRows, ↓reduceIte]
          rw [← prior_exec db g i, matchInnerStep_exec db _ hinner,
            ← prior_exec db g j, matchPaddedAnti_exec db g hanti]
          exact (joinRows_inner_union_anti_pad w2 p1 _ _ (isAtMostOneRow_sound db g a1 hone)).symm
        · rfl
      · split
        · next w1 p1 a1 e1 p2 a2 e2 hanti hinner =>
          split
          · next hcond =>
            simp only [Bool.and_eq_true, beq_iff_eq] at hcond
            rcases hcond with ⟨⟨⟨rfl, rfl⟩, rfl⟩, hone⟩
            change joinRows (.left w1) p2 (read (tables db g) a2) (read (tables db g) e2) =
              setRows true (read (tables db g) i ++ read (tables db g) j)
            simp only [setRows, ↓reduceIte]
            rw [← prior_exec db g i, matchPaddedAnti_exec db g hanti,
              ← prior_exec db g j, matchInnerStep_exec db _ hinner]
            exact (joinRows_anti_pad_union_inner w1 p2 _ _ (isAtMostOneRow_sound db g a2 hone)).symm
          · rfl
        · rfl
  | none =>
    dsimp only
    split
    · next p1 a1 e1 w2 p2 a2 e2 hinner hanti =>
      split
      · next hcond =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        rcases hcond with ⟨⟨⟨rfl, rfl⟩, rfl⟩, hone⟩
        change joinRows (.left w2) p1 (read (tables db g) a1) (read (tables db g) e1) =
          setRows true (read (tables db g) i ++ read (tables db g) j)
        simp only [setRows, ↓reduceIte]
        rw [← prior_exec db g i, matchInnerStep_exec db _ hinner,
          ← prior_exec db g j, matchPaddedAnti_exec db g hanti]
        exact (joinRows_inner_union_anti_pad w2 p1 _ _ (isAtMostOneRow_sound db g a1 hone)).symm
      · rfl
    · split
      · next w1 p1 a1 e1 p2 a2 e2 hanti hinner =>
        split
        · next hcond =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hcond
          rcases hcond with ⟨⟨⟨rfl, rfl⟩, rfl⟩, hone⟩
          change joinRows (.left w1) p2 (read (tables db g) a2) (read (tables db g) e2) =
            setRows true (read (tables db g) i ++ read (tables db g) j)
          simp only [setRows, ↓reduceIte]
          rw [← prior_exec db g i, matchPaddedAnti_exec db g hanti,
            ← prior_exec db g j, matchInnerStep_exec db _ hinner]
          exact (joinRows_anti_pad_union_inner w1 p2 _ _ (isAtMostOneRow_sound db g a2 hone)).symm
        · rfl
      · rfl

private def fuseOptionalFilter (g : Graph) (n : Node) (w : Nat) (p : Pred) (a r : Nat) :
    Replacement :=
  match prior g r with
  | .filter q e =>
    match DAG.read (tabulate rowWidthProperty.derive g) a with
    | some wl => ⟨[.join (.left w) (.and p (predShiftCols wl q)) a e], 0⟩
    | none => .keep n
  | _ => .keep n

private theorem fuseOptionalFilter_sound (db : DB) (g : Graph) (n : Node)
    (w : Nat) (p : Pred) (a r : Nat)
    (hn : n.exec db (read (tables db g)) =
      joinRows (.left w) p (read (tables db g) a) (read (tables db g) r)) :
    (fuseOptionalFilter g n w p a r).result db g = n.exec db (read (tables db g)) := by
  unfold fuseOptionalFilter
  cases hr : prior g r with
  | filter q e =>
    cases hw : DAG.read (tabulate rowWidthProperty.derive g) a with
    | none => rfl
    | some wl =>
      change joinRows (.left w) (.and p (predShiftCols wl q))
          (read (tables db g) a) (read (tables db g) e) =
        n.exec db (read (tables db g))
      rw [hn, ← prior_exec db g r, hr]
      exact (joinRows_left_filter_right w wl p q (read (tables db g) a) (read (tables db g) e)
        (Property.correct rowWidthProperty db trivial g a wl hw)).symm
  | _ => rfl

/-- Certified `Expansion` for `graph.optional-traverse-fuse`:
fuses optional one-step traversals over `UNION ALL` seeds, inner edge filters, and
cardinality-safe inner+anti padded connections while preserving exact row order and
one NULL-padded row per unmatched input. -/
def optionalTraverseFuseRule : Expansion where
  apply g n := match n with
    | .union true i j => fuseUnionOptional g i j
    | .join (.left w) p a r => fuseOptionalFilter g n w p a r
    | .correlate (.left w) p none a r => fuseOptionalFilter g n w p a r
    | _ => .keep n
  sound db g n := by
    cases n with
    | union all i j =>
      cases all with
      | false => rfl
      | true => exact fuseUnionOptional_sound db g i j
    | join k p a r =>
      cases k with
      | left w => exact fuseOptionalFilter_sound db g _ w p a r rfl
      | _ => rfl
    | correlate k p fetch a r =>
      cases k with
      | left w =>
        cases fetch with
        | none => exact fuseOptionalFilter_sound db g _ w p a r rfl
        | some _ => rfl
      | _ => rfl
    | _ => rfl

/-- Certified `Rule` for `graph.optional-traverse-fuse` in exploration phase at priority 45. -/
def OptionalTopicRule : Rule :=
  .ofExpansion
    ⟨"graph.optional-traverse-fuse", "graph", [.explore], 45,
      fun
        | .union true .. => true
        | .join (.left _) .. => true
        | .correlate (.left _) _ none .. => true
        | _ => false⟩
    optionalTraverseFuseRule

end SummonDB.DAG
