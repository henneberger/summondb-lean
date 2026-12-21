import SummonDB.Rewrite.Expansion
import SummonDB.Metadata.Width
import SummonDB.Semantics.Substitution

namespace SummonDB.DAG

/-!
# Global Argmax / Argmin Self-Join Elimination (`agg.argmax-join`)

Eliminates an inner self-join between a relation `R` and a single-call global
aggregate over `R` (such as `R ⋈_{col_k = MAX(col_k)} (SELECT MAX(col_k) FROM R)`
or `MIN`), replacing the two-pass self-join with a single-pass unbounded window
followed by a filter:

1. **Left-oriented (`R ⋈_p AGG(R)`):**
   ```
   Join(.inner, p, R, Aggregate({ keys := [], sets := none, calls := [call] }, R'))
     ==>
   Filter(p, Window({ partitionBy := [], order := [], functions := [.aggregate call (.rows none none)] }, R))
   ```
   Exact list equality (`=`) holds unconditionally for every table `t`, predicate `p`,
   and aggregate call `call` (including `t = []`).

2. **Right-oriented (`AGG(R) ⋈_p R`):**
   ```
   Join(.inner, p, Aggregate({ keys := [], sets := none, calls := [call] }, R'), R)
     ==>
   Project(permRightExprs w,
     Filter(p.mapExpr (Expr.substCols (permRightExprs w)),
       Window({ partitionBy := [], order := [], functions := [.aggregate call (.rows none none)] }, R)))
   ```
   Exact list equality (`=`) holds whenever `R` has certified uniform row width `w`
   (`rowWidthProperty`), restoring the exact output column layout `[agg_val] ++ r`.

Equivalence between `R` and `R'` is checked via `sameSubdag`, covering both shared
DAG node indices (`lIdx == cIdx`), identical shifted `prior` instructions
(`prior g lIdx == prior g cIdx`), and multi-level structurally identical sub-DAGs.
-/

/-- Full unbounded row frame: `ROWS BETWEEN UNBOUNDED PRECEDING AND UNBOUNDED FOLLOWING`. -/
def fullFrame : Frame := .rows none none

/-- Single-pass unpartitioned, unordered global window for an aggregate call. -/
def globalWindow (call : AggCall) : Window :=
  { partitionBy := [], order := [], functions := [.aggregate call fullFrame] }

/-- Projection expressions moving the appended window column `w` to column `0`,
followed by original columns `0 .. w - 1`. -/
def permRightExprs (w : Nat) : List Expr :=
  .col w :: (List.range w).map Expr.col

private theorem zipIdx_filterMap_fst (t : Table) (n : Nat) :
    (t.zipIdx n).filterMap (fun p => some p.1) = t := by
  induction t generalizing n with
  | nil => rfl
  | cons _ _ ih => simp [List.zipIdx, ih]

private theorem fullFrame_rowsAt (rows : Table) (r : Row) (i : Nat) :
    Frame.rowsAt [] rows r i fullFrame = rows := by
  simp only [fullFrame, Frame.rowsAt]
  exact zipIdx_filterMap_fst rows 0

private theorem windowFn_fullFrame_run (call : AggCall) (rows : Table) (r : Row) (i : Nat) :
    WindowFn.run [] rows r i (.aggregate call fullFrame) = call.run rows := by
  simp [WindowFn.run, fullFrame_rowsAt]

private theorem eraseDups_loop_const_nil :
    ∀ (xs : List Row),
      List.eraseDups.loop (xs.map fun _ => ([] : Row)) [[]] = [[]]
  | [] => rfl
  | _ :: xs => by
    simp only [List.map_cons, List.eraseDups.loop]
    exact eraseDups_loop_const_nil xs

private theorem zipIdx_map_fst (f : Row → Row) (t : Table) (n : Nat) :
    (t.zipIdx n).map (fun p => f p.1) = t.map f := by
  induction t generalizing n with
  | nil => rfl
  | cons _ _ ih => simp [List.zipIdx, ih]

/-- Evaluating an unpartitioned, unordered unbounded window over `t` appends
`[call.run t]` to every row of `t` (and yields `[]` when `t = []`). -/
theorem globalWindow_run (call : AggCall) (t : Table) :
    (globalWindow call).run t = t.map fun r => r ++ [call.run t] := by
  cases t with
  | nil => rfl
  | cons r0 rs =>
    unfold Window.run globalWindow
    simp only [List.map_nil]
    have herase : ((r0 :: rs).map fun _ => ([] : Row)).eraseDups = [[]] := by
      simp only [List.eraseDups, List.map_cons, List.eraseDups.loop]
      exact eraseDups_loop_const_nil rs
    have hfilt : (r0 :: rs).filter (fun _ => ([] : Row) == []) = r0 :: rs :=
      List.filter_eq_self.mpr (fun _ _ => rfl)
    rw [herase]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hfilt, orderRows,
      List.isEmpty_nil, ↓reduceIte, List.map_cons, List.map_nil, windowFn_fullFrame_run]
    exact zipIdx_map_fst (fun r => r ++ [call.run (r0 :: rs)]) (r0 :: rs) 0

private theorem map_append_eq_flatMap (v : Cell) (t : Table) :
    t.map (fun r => r ++ [v]) = t.flatMap (fun a => [a ++ [v]]) := by
  induction t with
  | nil => rfl
  | cons r rs ih => simp [ih]

/-- Exact list equality for left-oriented global aggregate self-join elimination:
`R ⋈_p AGG(R) = FILTER p (WINDOW [call OVER ()] R)`. -/
theorem argmaxJoin_left_sound (p : Pred) (call : AggCall) (t : Table) :
    ((globalWindow call).run t).filter (test p) =
      joinRows .inner p t (Grouping.run { keys := [], sets := none, calls := [call] } t) none := by
  rw [globalWindow_run]
  have hg : Grouping.run { keys := [], sets := none, calls := [call] } t = [[call.run t]] := by
    simp [Grouping.run, project]
  rw [hg]
  simp only [joinRows, List.map_cons, List.map_nil]
  rw [map_append_eq_flatMap]

private theorem project_permRightExprs (w : Nat) (r : Row) (v : Cell) (hr : r.length = w) :
    SummonDB.project (permRightExprs w) (r ++ [v]) = [v] ++ r := by
  simp only [SummonDB.project, permRightExprs, List.map_cons, List.map_map, List.singleton_append]
  congr 1
  · simp [Expr.eval, Row.atCol, hr]
  · apply List.ext_getElem
    · simp [hr]
    · intro i hi1 hi2
      simp only [List.getElem_map, Function.comp_apply, List.getElem_range, Expr.eval, Row.atCol,
        List.getElem?_append_left hi2, List.getElem?_eq_getElem hi2, Option.getD_some]

private theorem project_filter_permRight (p : Pred) (w : Nat) (v : Cell) :
    ∀ (t : Table), (∀ r ∈ t, r.length = w) →
      ((t.map fun r => r ++ [v]).filter
          (test (p.mapExpr (Expr.substCols (permRightExprs w))))).map
          (SummonDB.project (permRightExprs w)) =
        (t.map ([v] ++ ·)).filter (test p)
  | [], _ => rfl
  | r :: rs, hw => by
    have hr : r.length = w := hw r (List.mem_cons_self ..)
    have hrs : ∀ x ∈ rs, x.length = w := fun x hx => hw x (List.mem_cons_of_mem _ hx)
    have hproj : SummonDB.project (permRightExprs w) (r ++ [v]) = [v] ++ r :=
      project_permRightExprs w r v hr
    have htest :
        test (p.mapExpr (Expr.substCols (permRightExprs w))) (r ++ [v]) = test p ([v] ++ r) := by
      simp only [test,
        Pred.map_eval (Expr.substCols (permRightExprs w)) (r ++ [v])
          (SummonDB.project (permRightExprs w) (r ++ [v]))
          (Expr.subst_eval (permRightExprs w) (r ++ [v])) p, hproj]
    simp only [List.map_cons, List.filter_cons, htest]
    cases test p ([v] ++ r)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact project_filter_permRight p w v rs hrs
    · simp only [↓reduceIte, List.map_cons, hproj]
      exact congrArg (([v] ++ r) :: ·) (project_filter_permRight p w v rs hrs)

/-- Exact list equality for right-oriented global aggregate self-join elimination:
`AGG(R) ⋈_p R = PROJECT permRightExprs (FILTER p' (WINDOW [call OVER ()] R))`. -/
theorem argmaxJoin_right_sound (p : Pred) (call : AggCall) (w : Nat) (t : Table)
    (hw : ∀ r ∈ t, r.length = w) :
    (((globalWindow call).run t).filter (test (p.mapExpr (Expr.substCols (permRightExprs w))))).map
        (SummonDB.project (permRightExprs w)) =
      joinRows .inner p (Grouping.run { keys := [], sets := none, calls := [call] } t) t none := by
  rw [globalWindow_run]
  have hg : Grouping.run { keys := [], sets := none, calls := [call] } t = [[call.run t]] := by
    simp [Grouping.run, project]
  rw [hg]
  simp only [joinRows, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  exact project_filter_permRight p w (call.run t) t hw

/-- Bounded structural equivalence check between two DAG node references in `g`.
Handles shared node indices, equal shifted `prior` nodes, transparent spool/exchange
wrappers, and recursively identical sub-DAGs. -/
def sameSubdag : Nat → Graph → Nat → Nat → Bool
  | 0, _, x, y => x == y
  | fuel + 1, g, x, y =>
    if x == y then true
    else
      let nx := prior g x
      let ny := prior g y
      if nx == ny then true
      else match nx, ny with
        | .tableSpool a1, _ => sameSubdag fuel g a1 y
        | _, .tableSpool a2 => sameSubdag fuel g x a2
        | .exchange _ a1, _ => sameSubdag fuel g a1 y
        | _, .exchange _ a2 => sameSubdag fuel g x a2
        | .filter p1 a1, .filter p2 a2 => p1 == p2 && sameSubdag fuel g a1 a2
        | .project e1 a1, .project e2 a2 => e1 == e2 && sameSubdag fuel g a1 a2
        | .calc p1 e1 a1, .calc p2 e2 a2 => p1 == p2 && e1 == e2 && sameSubdag fuel g a1 a2
        | .aggregate s1 a1, .aggregate s2 a2 => s1 == s2 && sameSubdag fuel g a1 a2
        | .sort k1 o1 f1 a1, .sort k2 o2 f2 a2 =>
          k1 == k2 && o1 == o2 && f1 == f2 && sameSubdag fuel g a1 a2
        | .window w1 a1, .window w2 a2 => w1 == w2 && sameSubdag fuel g a1 a2
        | .join k1 p1 l1 r1, .join k2 p2 l2 r2 =>
          k1 == k2 && p1 == p2 && sameSubdag fuel g l1 l2 && sameSubdag fuel g r1 r2
        | .union u1 l1 r1, .union u2 l2 r2 =>
          u1 == u2 && sameSubdag fuel g l1 l2 && sameSubdag fuel g r1 r2
        | .intersect u1 l1 r1, .intersect u2 l2 r2 =>
          u1 == u2 && sameSubdag fuel g l1 l2 && sameSubdag fuel g r1 r2
        | .minus u1 l1 r1, .minus u2 l2 r2 =>
          u1 == u2 && sameSubdag fuel g l1 l2 && sameSubdag fuel g r1 r2
        | _, _ => false

theorem sameSubdag_sound (db : DB) (g : Graph) :
    ∀ (fuel x y : Nat), sameSubdag fuel g x y = true →
      read (tables db g) x = read (tables db g) y
  | 0, x, y, h => by
    simp only [sameSubdag, beq_iff_eq] at h
    rw [h]
  | fuel + 1, x, y, h => by
    unfold sameSubdag at h
    split at h
    · next hxy => rw [beq_iff_eq.mp hxy]
    · dsimp only at h
      split at h
      · next hpr =>
        rw [← prior_exec db g x, ← prior_exec db g y, beq_iff_eq.mp hpr]
      · split at h
        · next a1 hnx =>
          rw [← prior_exec db g x, hnx]
          exact sameSubdag_sound db g fuel a1 y h
        · next a2 hny _ =>
          rw [← prior_exec db g y, hny]
          exact sameSubdag_sound db g fuel x a2 h
        · next _ a1 hnx _ =>
          rw [← prior_exec db g x, hnx]
          exact sameSubdag_sound db g fuel a1 y h
        · next _ a2 hny _ _ =>
          rw [← prior_exec db g y, hny]
          exact sameSubdag_sound db g fuel x a2 h
        · next p1 a1 p2 a2 hnx hny =>
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          rw [← prior_exec db g x, ← prior_exec db g y, hnx, hny]
          simp only [Node.exec, h.1, sameSubdag_sound db g fuel a1 a2 h.2]
        · next e1 a1 e2 a2 hnx hny =>
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          rw [← prior_exec db g x, ← prior_exec db g y, hnx, hny]
          simp only [Node.exec, h.1, sameSubdag_sound db g fuel a1 a2 h.2]
        · next p1 e1 a1 p2 e2 a2 hnx hny =>
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          rw [← prior_exec db g x, ← prior_exec db g y, hnx, hny]
          simp only [Node.exec, h.1.1, h.1.2, sameSubdag_sound db g fuel a1 a2 h.2]
        · next s1 a1 s2 a2 hnx hny =>
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          rw [← prior_exec db g x, ← prior_exec db g y, hnx, hny]
          simp only [Node.exec, h.1, sameSubdag_sound db g fuel a1 a2 h.2]
        · next k1 o1 f1 a1 k2 o2 f2 a2 hnx hny =>
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          rw [← prior_exec db g x, ← prior_exec db g y, hnx, hny]
          simp only [Node.exec, h.1.1.1, h.1.1.2, h.1.2, sameSubdag_sound db g fuel a1 a2 h.2]
        · next w1 a1 w2 a2 hnx hny =>
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          rw [← prior_exec db g x, ← prior_exec db g y, hnx, hny]
          simp only [Node.exec, h.1, sameSubdag_sound db g fuel a1 a2 h.2]
        · next k1 p1 l1 r1 k2 p2 l2 r2 hnx hny =>
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          rw [← prior_exec db g x, ← prior_exec db g y, hnx, hny]
          simp only [Node.exec, h.1.1.1, h.1.1.2,
            sameSubdag_sound db g fuel l1 l2 h.1.2, sameSubdag_sound db g fuel r1 r2 h.2]
        · next u1 l1 r1 u2 l2 r2 hnx hny =>
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          rw [← prior_exec db g x, ← prior_exec db g y, hnx, hny]
          simp only [Node.exec, h.1.1,
            sameSubdag_sound db g fuel l1 l2 h.1.2, sameSubdag_sound db g fuel r1 r2 h.2]
        · next u1 l1 r1 u2 l2 r2 hnx hny =>
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          rw [← prior_exec db g x, ← prior_exec db g y, hnx, hny]
          simp only [Node.exec, h.1.1,
            sameSubdag_sound db g fuel l1 l2 h.1.2, sameSubdag_sound db g fuel r1 r2 h.2]
        · next u1 l1 r1 u2 l2 r2 hnx hny =>
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          rw [← prior_exec db g x, ← prior_exec db g y, hnx, hny]
          simp only [Node.exec, h.1.1,
            sameSubdag_sound db g fuel l1 l2 h.1.2, sameSubdag_sound db g fuel r1 r2 h.2]
        · contradiction

private def tryLeft (g : Graph) (p : Pred) (lIdx rIdx : Nat) : Option Replacement :=
  match prior g rIdx with
  | .aggregate ⟨[], none, [call]⟩ cIdx =>
    if sameSubdag 16 g lIdx cIdx then
      some ⟨[.filter p 0, .window (globalWindow call) lIdx], 0⟩
    else none
  | _ => none

private theorem tryLeft_sound (db : DB) (g : Graph) (p : Pred) (lIdx rIdx : Nat)
    (rep : Replacement) (h : tryLeft g p lIdx rIdx = some rep) :
    rep.result db g = (Node.join .inner p lIdx rIdx).exec db (read (tables db g)) := by
  unfold tryLeft at h
  split at h
  · next call cIdx hr =>
    split at h
    · next hsame =>
      simp only [Option.some.injEq] at h
      subst h
      have htab : read (tables db g) lIdx = read (tables db g) cIdx :=
        sameSubdag_sound db g 16 lIdx cIdx hsame
      have hagg : read (tables db g) rIdx =
          Grouping.run { keys := [], sets := none, calls := [call] } (read (tables db g) lIdx) := by
        rw [← prior_exec db g rIdx, hr]
        simp only [Node.exec, ← htab]
      change ((globalWindow call).run (read (tables db g) lIdx)).filter (test p) =
        joinRows .inner p (read (tables db g) lIdx) (read (tables db g) rIdx) none
      rw [hagg]
      exact argmaxJoin_left_sound p call (read (tables db g) lIdx)
    · cases h
  · cases h

private def tryRight (g : Graph) (p : Pred) (lIdx rIdx : Nat) : Option Replacement :=
  match prior g lIdx with
  | .aggregate ⟨[], none, [call]⟩ cIdx =>
    if sameSubdag 16 g rIdx cIdx then
      match read (tabulate rowWidthProperty.derive g) rIdx with
      | some w =>
        let es := permRightExprs w
        let p' := p.mapExpr (Expr.substCols es)
        some ⟨[.project es 0, .filter p' 0, .window (globalWindow call) rIdx], 0⟩
      | none => none
    else none
  | _ => none

private theorem tryRight_sound (db : DB) (g : Graph) (p : Pred) (lIdx rIdx : Nat)
    (rep : Replacement) (h : tryRight g p lIdx rIdx = some rep) :
    rep.result db g = (Node.join .inner p lIdx rIdx).exec db (read (tables db g)) := by
  unfold tryRight at h
  split at h
  · next call cIdx hl =>
    split at h
    · next hsame =>
      split at h
      · next w hw =>
        simp only [Option.some.injEq] at h
        subst h
        have htab : read (tables db g) rIdx = read (tables db g) cIdx :=
          sameSubdag_sound db g 16 rIdx cIdx hsame
        have hagg : read (tables db g) lIdx =
            Grouping.run { keys := [], sets := none, calls := [call] } (read (tables db g) rIdx) := by
          rw [← prior_exec db g lIdx, hl]
          simp only [Node.exec, ← htab]
        have hwidth : ∀ r ∈ read (tables db g) rIdx, r.length = w :=
          rowWidthProperty.correct db trivial g rIdx w hw
        change (((globalWindow call).run (read (tables db g) rIdx)).filter
            (test (p.mapExpr (Expr.substCols (permRightExprs w))))).map
            (SummonDB.project (permRightExprs w)) =
          joinRows .inner p (read (tables db g) lIdx) (read (tables db g) rIdx) none
        rw [hagg]
        exact argmaxJoin_right_sound p call w (read (tables db g) rIdx) hwidth
      · cases h
    · cases h
  · cases h

/-- Global argmax/argmin self-join elimination expansion (`agg.argmax-join`).
Replaces `R ⋈_p (SELECT agg FROM R)` (and symmetric `(SELECT agg FROM R) ⋈_p R`)
with a single-pass unbounded `WINDOW` + `FILTER` (plus column-reordering `PROJECT`
when the aggregate is on the left). -/
def argmaxJoinExpansion : Expansion where
  apply g n := match n with
    | .join .inner p lIdx rIdx =>
      if p == .const true then .keep n
      else
        match tryLeft g p lIdx rIdx with
        | some rep => rep
        | none =>
          match tryRight g p lIdx rIdx with
          | some rep => rep
          | none => .keep n
    | _ => .keep n
  sound db g n := by
    cases n with
    | join k p lIdx rIdx =>
      cases k with
      | inner =>
        dsimp only
        split
        · rfl
        · cases hL : tryLeft g p lIdx rIdx with
          | some rep => exact tryLeft_sound db g p lIdx rIdx rep hL
          | none =>
            cases hR : tryRight g p lIdx rIdx with
            | some rep => exact tryRight_sound db g p lIdx rIdx rep hR
            | none => rfl
      | semi | anti | left _ | right _ | full _ _ => rfl
    | _ => rfl

end SummonDB.DAG
