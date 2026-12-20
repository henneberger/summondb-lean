import SummonDB.Rules.Predicate.Implication
import SummonDB.Metadata.Cardinality
import SummonDB.Metadata.Width
import SummonDB.Metadata.Schema
import SummonDB.Rewrite.Pattern
import SummonDB.Rewrite.Local
import SummonDB.Rewrite.Pass

namespace SummonDB.DAG

/-!
# Join Empty Propagation, Cross-to-Inner, Single-Row Inlining, and Semijoin Idempotence

Covers:
- `join.empty-prune`: empty-relation propagation across all 6 join kinds using `cardProperty`.
- `join.cross-to-inner`: cartesian product `.join .inner (.const true)` under `.filter p` → `.join .inner p`.
- `join.single-row-values` / `join.const-table`: inlining a single-row constant `.values _ [row]`
  join operand into a `filter` + `project`, preserving exact row order and schema.
- `join.semijoin-idempotence`: eliminating repeated identical `semi` / `anti` joins and
  detecting contradictory `semi`/`anti` compositions.
-/

/-! ## 1. Projection Identity Helper -/

/-- Projection expression list that copies columns `0 .. w - 1` verbatim. -/
def identityExprs (w : Nat) : List Expr :=
  (List.range w).map .col

theorem project_identityExprs (a : Row) :
    SummonDB.project (identityExprs a.length) a = a := by
  unfold SummonDB.project identityExprs
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp only [List.length_map, List.length_range] at hi1
    simp [Expr.eval, Row.atCol, List.getElem?_eq_getElem hi1]

theorem project_append_lits (a c : Row) :
    SummonDB.project (identityExprs a.length ++ c.map .lit) a = a ++ c := by
  unfold SummonDB.project
  rw [List.map_append]
  congr 1
  · exact project_identityExprs a
  · simp [Function.comp_def, Expr.eval]

theorem project_prepend_lits (c b : Row) :
    SummonDB.project (c.map .lit ++ identityExprs b.length) b = c ++ b := by
  unfold SummonDB.project
  rw [List.map_append]
  congr 1
  · simp [Function.comp_def, Expr.eval]
  · exact project_identityExprs b

/-! ## 2. Empty-Relation Propagation (`join.empty-prune`) -/

theorem joinRows_inner_nil_left (p : Pred) (r : Table) :
    joinRows .inner p [] r none = [] := by
  simp [joinRows]

theorem joinRows_inner_nil_right (p : Pred) (l : Table) :
    joinRows .inner p l [] none = [] := by
  simp [joinRows]

theorem joinRows_semi_nil_left (p : Pred) (r : Table) :
    joinRows .semi p [] r none = [] := by
  simp [joinRows]

theorem joinRows_semi_nil_right (p : Pred) (l : Table) :
    joinRows .semi p l [] none = [] := by
  simp [joinRows, limitRows]

theorem joinRows_anti_nil_left (p : Pred) (r : Table) :
    joinRows .anti p [] r none = [] := by
  simp [joinRows]

theorem joinRows_anti_nil_right (p : Pred) (l : Table) :
    joinRows .anti p l [] none = l := by
  simp [joinRows, limitRows]

theorem joinRows_left_nil_left (rw : Nat) (p : Pred) (r : Table) :
    joinRows (.left rw) p [] r none = [] := by
  simp [joinRows]

theorem joinRows_left_nil_right (rw : Nat) (p : Pred) (l : Table) :
    joinRows (.left rw) p l [] none = l.map (· ++ List.replicate rw .null) := by
  simp [joinRows, limitRows, extend]
  induction l with
  | nil => rfl
  | cons a tl ih => simp [ih]

theorem joinRows_right_nil_left (lw : Nat) (p : Pred) (r : Table) :
    joinRows (.right lw) p [] r none = r.map (List.replicate lw .null ++ ·) := by
  simp [joinRows]

theorem joinRows_right_nil_right (lw : Nat) (p : Pred) (l : Table) :
    joinRows (.right lw) p l [] none = [] := by
  simp [joinRows, limitRows, extend]

theorem joinRows_full_nil_left (lw rw : Nat) (p : Pred) (r : Table) :
    joinRows (.full lw rw) p [] r none = r.map (List.replicate lw .null ++ ·) := by
  simp [joinRows]

theorem joinRows_full_nil_right (lw rw : Nat) (p : Pred) (l : Table) :
    joinRows (.full lw rw) p l [] none = l.map (· ++ List.replicate rw .null) := by
  simp [joinRows, limitRows, extend]
  induction l with
  | nil => rfl
  | cons a tl ih => simp [ih]

private def isProvablyEmpty (g : Graph) (idx : Nat) : Bool :=
  (read (tabulate (cardProperty TableBounds.none).derive g) idx).upper == some 0

private theorem isProvablyEmpty_sound (db : DB) (g : Graph) (idx : Nat)
    (h : isProvablyEmpty g idx = true) : read (tables db g) idx = [] := by
  have hcard := (cardProperty TableBounds.none).correct db (TableBounds.holds_none db) g idx
  unfold isProvablyEmpty at h
  have hhi : (read (tabulate (cardProperty TableBounds.none).derive g) idx).upper = some 0 :=
    eq_of_beq h
  have hle : (read (tables db g) idx).length ≤ 0 := hcard.2 0 hhi
  exact List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hle)

private def widthAt (g : Graph) (idx : Nat) : Option Nat :=
  read (tabulate rowWidthProperty.derive g) idx

/-- Schema-preserving local empty-join propagation pass (`join.empty-prune`).
Uses certified `cardProperty` and `rowWidthProperty` on `g`, and inferred schema `sources`
for typed empty `.values s []` replacements. -/
def emptyJoinNode (sources : Schemas) (g : Graph) (n : Node) : Node :=
  match n with
  | .join k _ i j =>
    let emptyL := isProvablyEmpty g i
    let emptyR := isProvablyEmpty g j
    let schema? := n.schema sources (read (tabulate (Node.schema sources) g))
    match k with
    | .inner | .semi =>
      if emptyL || emptyR then
        match schema? with
        | some s => .values s []
        | none => n
      else n
    | .anti =>
      if emptyL then
        match schema? with
        | some s => .values s []
        | none => n
      else if emptyR then
        -- handled cleanly as bypass in `emptyJoinExpansion`; keep schema-identical here
        n
      else n
    | .left rw =>
      if emptyL then
        match schema? with
        | some s => .values s []
        | none => n
      else if emptyR then
        match widthAt g i with
        | some wl => .project (identityExprs wl ++ List.replicate rw (.lit .null)) i
        | none => n
      else n
    | .right lw =>
      if emptyR then
        match schema? with
        | some s => .values s []
        | none => n
      else if emptyL then
        match widthAt g j with
        | some wr => .project (List.replicate lw (.lit .null) ++ identityExprs wr) j
        | none => n
      else n
    | .full lw rw =>
      if emptyL && emptyR then
        match schema? with
        | some s => .values s []
        | none => n
      else if emptyL then
        match widthAt g j with
        | some wr => .project (List.replicate lw (.lit .null) ++ identityExprs wr) j
        | none => n
      else if emptyR then
        match widthAt g i with
        | some wl => .project (identityExprs wl ++ List.replicate rw (.lit .null)) i
        | none => n
      else n
  | _ => n

private theorem map_project_append_nulls {l : Table} {wl rw : Nat}
    (hl : ∀ a ∈ l, a.length = wl) :
    l.map (SummonDB.project (identityExprs wl ++ List.replicate rw (.lit .null))) =
      l.map (· ++ List.replicate rw .null) := by
  apply List.map_congr_left
  intro a ha
  have hlen := hl a ha
  rw [← hlen]
  have hrep : List.replicate rw (Expr.lit Cell.null) = (List.replicate rw Cell.null).map .lit := by
    simp [List.map_replicate]
  rw [hrep]
  exact project_append_lits a (List.replicate rw .null)

private theorem map_project_prepend_nulls {r : Table} {lw wr : Nat}
    (hr : ∀ b ∈ r, b.length = wr) :
    r.map (SummonDB.project (List.replicate lw (.lit .null) ++ identityExprs wr)) =
      r.map (List.replicate lw .null ++ ·) := by
  apply List.map_congr_left
  intro b hb
  have hlen := hr b hb
  rw [← hlen]
  have hrep : List.replicate lw (Expr.lit Cell.null) = (List.replicate lw Cell.null).map .lit := by
    simp [List.map_replicate]
  rw [hrep]
  exact project_prepend_lits (List.replicate lw .null) b

theorem emptyJoinNode_exec (sources : Schemas) (db : DB) (g : Graph) (n : Node) :
    (emptyJoinNode sources g n).exec db (read (tables db g)) =
      n.exec db (read (tables db g)) := by
  cases n with
  | join k p i j =>
    dsimp only [emptyJoinNode]
    cases k with
    | inner =>
      dsimp only
      split
      · next hemp =>
        cases n_schema : (Node.join .inner p i j).schema sources
            (read (tabulate (Node.schema sources) g)) with
        | none => rfl
        | some s =>
          simp only [Node.exec]
          rcases Bool.or_eq_true_iff.mp hemp with hL | hR
          · rw [isProvablyEmpty_sound db g i hL, joinRows_inner_nil_left]
          · rw [isProvablyEmpty_sound db g j hR, joinRows_inner_nil_right]
      · rfl
    | semi =>
      dsimp only
      split
      · next hemp =>
        cases n_schema : (Node.join .semi p i j).schema sources
            (read (tabulate (Node.schema sources) g)) with
        | none => rfl
        | some s =>
          simp only [Node.exec]
          rcases Bool.or_eq_true_iff.mp hemp with hL | hR
          · rw [isProvablyEmpty_sound db g i hL, joinRows_semi_nil_left]
          · rw [isProvablyEmpty_sound db g j hR, joinRows_semi_nil_right]
      · rfl
    | anti =>
      dsimp only
      split
      · next hL =>
        cases n_schema : (Node.join .anti p i j).schema sources
            (read (tabulate (Node.schema sources) g)) with
        | none => rfl
        | some s =>
          simp only [Node.exec, isProvablyEmpty_sound db g i hL, joinRows_anti_nil_left]
      · split <;> rfl
    | left rw =>
      dsimp only
      split
      · next hL =>
        cases n_schema : (Node.join (.left rw) p i j).schema sources
            (read (tabulate (Node.schema sources) g)) with
        | none => rfl
        | some s =>
          simp only [Node.exec, isProvablyEmpty_sound db g i hL, joinRows_left_nil_left]
      · split
        · next hR =>
          cases hw : widthAt g i with
          | none => rfl
          | some wl =>
            simp only [Node.exec, isProvablyEmpty_sound db g j hR, joinRows_left_nil_right]
            exact map_project_append_nulls (rowWidthProperty.correct db trivial g i wl hw)
        · rfl
    | right lw =>
      dsimp only
      split
      · next hR =>
        cases n_schema : (Node.join (.right lw) p i j).schema sources
            (read (tabulate (Node.schema sources) g)) with
        | none => rfl
        | some s =>
          simp only [Node.exec, isProvablyEmpty_sound db g j hR, joinRows_right_nil_right]
      · split
        · next hL =>
          cases hw : widthAt g j with
          | none => rfl
          | some wr =>
            simp only [Node.exec, isProvablyEmpty_sound db g i hL, joinRows_right_nil_left]
            exact map_project_prepend_nulls (rowWidthProperty.correct db trivial g j wr hw)
        · rfl
    | full lw rw =>
      dsimp only
      split
      · next hLR =>
        cases n_schema : (Node.join (.full lw rw) p i j).schema sources
            (read (tabulate (Node.schema sources) g)) with
        | none => rfl
        | some s =>
          have hL := (Bool.and_eq_true _ _ |>.mp hLR).1
          have hR := (Bool.and_eq_true _ _ |>.mp hLR).2
          simp only [Node.exec, isProvablyEmpty_sound db g i hL,
            isProvablyEmpty_sound db g j hR, joinRows_full_nil_left, List.map_nil]
      · split
        · next hL =>
          cases hw : widthAt g j with
          | none => rfl
          | some wr =>
            simp only [Node.exec, isProvablyEmpty_sound db g i hL, joinRows_full_nil_left]
            exact map_project_prepend_nulls (rowWidthProperty.correct db trivial g j wr hw)
        · split
          · next hR =>
            cases hw : widthAt g i with
            | none => rfl
            | some wl =>
              simp only [Node.exec, isProvablyEmpty_sound db g j hR, joinRows_full_nil_right]
              exact map_project_append_nulls (rowWidthProperty.correct db trivial g i wl hw)
          · rfl
  | _ => rfl

def emptyJoinLocal (sources : Schemas) : Local where
  apply := emptyJoinNode sources
  sound := emptyJoinNode_exec sources

def emptyJoinPass (sources : Schemas) : Pass where
  name := "join.empty-prune"
  run m := ⟨(emptyJoinLocal sources).visit m.graph, m.roots⟩
  preserves db m := by
    simp only [MultiRoot.eval, evalRoots, (emptyJoinLocal sources).correct]

/-- Expansion bypassing an `anti` join whose right side is provably empty,
or a `semi`/`anti` join whose left side is provably empty. -/
def emptyAntiBypassExpansion : Expansion where
  apply g n := match n with
    | .join .anti _ i j =>
      if isProvablyEmpty g i || isProvablyEmpty g j then .bypass i else .keep n
    | .join .semi _ i _ =>
      if isProvablyEmpty g i then .bypass i else .keep n
    | _ => .keep n
  sound := by
    intro db g n
    cases n with
    | join k p i j =>
      cases k with
      | anti =>
        dsimp only
        split
        · next h =>
          simp only [Replacement.result, Replacement.bypass, List.nil_append, Node.exec]
          rcases Bool.or_eq_true_iff.mp h with hL | hR
          · rw [isProvablyEmpty_sound db g i hL, joinRows_anti_nil_left]
          · rw [isProvablyEmpty_sound db g j hR, joinRows_anti_nil_right]
        · rfl
      | semi =>
        dsimp only
        split
        · next hL =>
          simp only [Replacement.result, Replacement.bypass, List.nil_append, Node.exec]
          rw [isProvablyEmpty_sound db g i hL, joinRows_semi_nil_left]
        · rfl
      | inner | left _ | right _ | full _ _ => rfl
    | _ => rfl

def emptyAntiBypassPass : Pass := emptyAntiBypassExpansion.toPass "join.empty-anti-bypass"

/-! ## 3. Cartesian Product to Inner Join (`join.cross-to-inner`) -/

/-- Convert a filter `p` over a cartesian product `.join .inner (.const true) i j` directly
into `.join .inner p i j` without introducing a redundant `.and p (.const true)`. -/
def crossToInnerRule : FilterRule where
  match? p
    | .join .inner (.const true) i j => some [.join .inner p.factorFilter i j]
    | _ => none
  sound := by
    intro p n out h db g
    cases n with
    | join k q i j =>
      cases k <;> try cases h
      cases q with
      | const b =>
        cases b with
        | false => cases h
        | true =>
          simp only [Option.some.injEq] at h
          subst out
          simp [show test p.factorFilter = test p from funext p.factorFilter_sound, eval, tables_cons, read, Node.exec, joinRows, List.filter_filter,
            show (fun r => test p r && test (.const true) r) = test p from by
              funext r; simp [test, Pred.eval, Truth.accept]]
      | _ => cases h
    | _ => cases h

def crossToInnerPass : Pass := crossToInnerRule.expand.toPass "join.cross-to-inner"

/-! ## 4. Single-Row Constant Values Inlining (`join.single-row-values`, `join.const-table`) -/

theorem joinRows_inner_singleton_right (p : Pred) (l : Table) (c : Row) :
    joinRows .inner p l [c] none = (l.map (· ++ c)).filter (test p) := by
  simp only [joinRows]
  congr 1
  induction l with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.flatMap_cons, List.map_cons, List.map_nil, List.singleton_append]
    exact congrArg ((a ++ c) :: ·) ih

theorem joinRows_inner_singleton_left (p : Pred) (c : Row) (r : Table) :
    joinRows .inner p [c] r none = (r.map (c ++ ·)).filter (test p) := by
  simp [joinRows]

private theorem map_project_append_row {l : Table} {wl : Nat} (c : Row)
    (hl : ∀ a ∈ l, a.length = wl) :
    l.map (SummonDB.project (identityExprs wl ++ c.map .lit)) = l.map (· ++ c) := by
  apply List.map_congr_left
  intro a ha
  rw [← hl a ha]
  exact project_append_lits a c

private theorem map_project_prepend_row {r : Table} {wr : Nat} (c : Row)
    (hr : ∀ b ∈ r, b.length = wr) :
    r.map (SummonDB.project (c.map .lit ++ identityExprs wr)) = r.map (c ++ ·) := by
  apply List.map_congr_left
  intro b hb
  rw [← hr b hb]
  exact project_prepend_lits c b

/-- Inline an inner join with a single-row constant `.values _ [c]` into `.filter p` over
`.project`, preserving exact row order, multiplicities, and schema. -/
def singleRowValuesExpansion : Expansion where
  apply g n := match n with
    | .join .inner p i j =>
      match prior g j, widthAt g i with
      | .values _ [c], some wl =>
        ⟨[.filter p 0, .project (identityExprs wl ++ c.map .lit) i], 0⟩
      | _, _ =>
        match prior g i, widthAt g j with
        | .values _ [c], some wr =>
          ⟨[.filter p 0, .project (c.map .lit ++ identityExprs wr) j], 0⟩
        | _, _ => .keep n
    | _ => .keep n
  sound := by
    intro db g n
    cases n with
    | join k p i j =>
      cases k with
      | inner =>
        dsimp only
        have hpri := (prior_exec db g i).symm
        have hprj := (prior_exec db g j).symm
        split
        · next _ s c wl hpj hw =>
          simp only [Replacement.result, List.cons_append, List.nil_append,
            tables_cons, read_cons, Node.exec]
          rw [hpj] at hprj
          simp only [Node.exec] at hprj
          rw [hprj, joinRows_inner_singleton_right]
          rw [map_project_append_row c (rowWidthProperty.correct db trivial g i wl hw)]
          rfl
        · split
          · next _ s c wr hpi hw =>
            simp only [Replacement.result, List.cons_append, List.nil_append,
              tables_cons, read_cons, Node.exec]
            rw [hpi] at hpri
            simp only [Node.exec] at hpri
            rw [hpri, joinRows_inner_singleton_left]
            rw [map_project_prepend_row c (rowWidthProperty.correct db trivial g j wr hw)]
            rfl
          · rfl
      | _ => rfl
    | _ => rfl

def singleRowValuesPass : Pass := singleRowValuesExpansion.toPass "join.single-row-values"

/-! ## 5. Semijoin and Antijoin Idempotence (`join.semijoin-idempotence`) -/

theorem joinRows_semi_idem (p : Pred) (l r : Table) :
    joinRows .semi p (joinRows .semi p l r none) r none = joinRows .semi p l r none := by
  simp only [joinRows, limitRows, List.filter_filter, Bool.and_self]

theorem joinRows_anti_idem (p : Pred) (l r : Table) :
    joinRows .anti p (joinRows .anti p l r none) r none = joinRows .anti p l r none := by
  simp only [joinRows, limitRows, List.filter_filter, Bool.and_self]

theorem joinRows_semi_anti_empty (p : Pred) (l r : Table) :
    joinRows .semi p (joinRows .anti p l r none) r none = [] := by
  simp only [joinRows, limitRows, List.filter_filter]
  rw [List.filter_eq_nil_iff]
  intro a _
  simp

theorem joinRows_anti_semi_empty (p : Pred) (l r : Table) :
    joinRows .anti p (joinRows .semi p l r none) r none = [] := by
  simp only [joinRows, limitRows, List.filter_filter]
  rw [List.filter_eq_nil_iff]
  intro a _
  simp

/-- Eliminate repeated identical semijoins (`semi p (semi p A B) B → semi p A B`) and
repeated identical antijoins (`anti p (anti p A B) B → anti p A B`). -/
def semijoinIdemExpansion : Expansion where
  apply g n := match n with
    | .join .semi p i j =>
      match prior g i with
      | .join .semi q _ j' =>
        if p == q && j == j' then .bypass i else .keep n
      | _ => .keep n
    | .join .anti p i j =>
      match prior g i with
      | .join .anti q _ j' =>
        if p == q && j == j' then .bypass i else .keep n
      | _ => .keep n
    | _ => .keep n
  sound := by
    intro db g n
    cases n with
    | join k p i j =>
      have hpri := (prior_exec db g i).symm
      cases k with
      | semi =>
        dsimp only
        cases hp : prior g i with
        | join k' q i' j' =>
          cases k' with
          | semi =>
            dsimp only
            split
            · next heq =>
              simp only [Bool.and_eq_true, beq_iff_eq] at heq
              rcases heq with ⟨rfl, rfl⟩
              rw [hp] at hpri
              simp only [Replacement.result, Replacement.bypass, List.nil_append, Node.exec, hpri]
              exact (joinRows_semi_idem p _ _).symm
            · rfl
          | _ => rfl
        | _ => rfl
      | anti =>
        dsimp only
        cases hp : prior g i with
        | join k' q i' j' =>
          cases k' with
          | anti =>
            dsimp only
            split
            · next heq =>
              simp only [Bool.and_eq_true, beq_iff_eq] at heq
              rcases heq with ⟨rfl, rfl⟩
              rw [hp] at hpri
              simp only [Replacement.result, Replacement.bypass, List.nil_append, Node.exec, hpri]
              exact (joinRows_anti_idem p _ _).symm
            · rfl
          | _ => rfl
        | _ => rfl
      | _ => rfl
    | _ => rfl

def semijoinIdemPass : Pass := semijoinIdemExpansion.toPass "join.semijoin-idempotence"

end SummonDB.DAG
