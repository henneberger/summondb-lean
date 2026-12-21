import SummonDB.Rules.Projection.Compose
import SummonDB.Semantics.Observation

namespace SummonDB.DAG

def restoreExprs (es : List Expr) := es.map fun e => Expr.col (es.eraseDups.idxOf e)

theorem restoreExprs_sound (es : List Expr) (r : Row) :
    project (restoreExprs es) (project es.eraseDups r) = project es r := by
  unfold project restoreExprs
  rw [List.map_map]
  apply List.map_congr_left
  intro e he
  have hi := List.idxOf_lt_length_iff.mpr (SetEq.mem_eraseDups.mpr he)
  simp only [Function.comp_def, Expr.eval, Row.atCol]
  rw [List.getElem?_eq_getElem (by simpa using hi)]
  simp [List.getElem_idxOf]

theorem restoreExprs_project (es : List Expr) (t : Table) :
    (t.map (project es.eraseDups)).map (project (restoreExprs es)) = t.map (project es) := by
  rw [List.map_map]
  exact List.map_congr_left fun r _ => restoreExprs_sound es r

/-- A shared expression must contain a non-column node: a column read already yields one
    identical value per row of its input table. -/
def workExpressions (es : List Expr) : Bool :=
  es.any fun e => !(e matches .col _)

private def repeatedWork (es : List Expr) : Bool :=
  let work := es.filter fun e => e.size > 1
  work.eraseDups.length < work.length

/-- A repeated expression is evaluated once per row and then re-read by index. The whole
    duplicated expression list — repeated entries included — is shared through a
    well-typed intermediate projection, and the outer `project` rebuilds the
    original list from that shared row. -/
def commonExpressions : Expansion where
  apply _ n := match n with
    | .project es i =>
      if repeatedWork es then
        ⟨[.project (restoreExprs es) 0, .project es.eraseDups i], 0⟩
      else .keep n
    | .calc p es i =>
      if repeatedWork es then
        ⟨[.project (restoreExprs es) 0, .calc p es.eraseDups i], 0⟩
      else .keep n
    | n => .keep n
  sound db g n := by
    cases n with
    | project es i =>
      dsimp only
      split
      · exact restoreExprs_project es (read (tables db g) i)
      · rfl
    | «calc» p es i =>
      dsimp only
      split
      · exact restoreExprs_project es ((read (tables db g) i).filter (test p))
      · rfl
    | _ => rfl

def commonExpressionRule : Rule :=
  .ofExpansion ⟨"expr.cse", "projection", [.explore], 46,
    fun | .project es _ | .calc _ es _ => repeatedWork es | _ => false⟩
    commonExpressions

/-- All subexpressions of `e`, including `e` itself. -/
def subexprs : Expr → List Expr
  | e@(.lit _) | e@(.col _) => [e]
  | e@(.abs x) => e :: subexprs x
  | e@(.add a b) | e@(.mul a b) | e@(.call _ a b) => e :: (subexprs a ++ subexprs b)

/-- Non-trivial subexpressions (`size > 1`, i.e. neither `.col` nor `.lit`) that appear at
    least twice across `es`, keeping only maximal ones so subsumed inner subexpressions are
    not redundantly materialized. -/
def maximalRepeatedSubexprs (es : List Expr) : List Expr :=
  let subs := (es.flatMap subexprs).filter fun e => e.size > 1
  let rep := (subs.filter fun e => subs.count e ≥ 2).eraseDups
  rep.filter fun e => !rep.any fun e' => e' != e && (subexprs e').contains e

/-- Input column indices referenced by `e` outside any occurrence of an expression in `shared`. -/
def unsharedCols (shared : List Expr) : Expr → List Nat
  | .col c => if shared.contains (.col c) then [] else [c]
  | .lit v => if shared.contains (.lit v) then [] else []
  | .abs x => if shared.contains (.abs x) then [] else unsharedCols shared x
  | .add a b =>
    if shared.contains (.add a b) then []
    else unsharedCols shared a ++ unsharedCols shared b
  | .mul a b =>
    if shared.contains (.mul a b) then []
    else unsharedCols shared a ++ unsharedCols shared b
  | .call op a b =>
    if shared.contains (.call op a b) then []
    else unsharedCols shared a ++ unsharedCols shared b

/-- Rewrite `e` to read from `cols.map Expr.col ++ shared`: any subexpression in `shared`
    becomes a direct column reference, and remaining column references are remapped through `cols`. -/
def rewriteSubexpr (cols : List Nat) (shared : List Expr) : Expr → Expr
  | .col c =>
    if shared.contains (.col c) then .col (cols.length + shared.idxOf (.col c))
    else .col (cols.idxOf c)
  | .lit v =>
    if shared.contains (.lit v) then .col (cols.length + shared.idxOf (.lit v))
    else .lit v
  | .abs x =>
    if shared.contains (.abs x) then .col (cols.length + shared.idxOf (.abs x))
    else .abs (rewriteSubexpr cols shared x)
  | .add a b =>
    if shared.contains (.add a b) then .col (cols.length + shared.idxOf (.add a b))
    else .add (rewriteSubexpr cols shared a) (rewriteSubexpr cols shared b)
  | .mul a b =>
    if shared.contains (.mul a b) then .col (cols.length + shared.idxOf (.mul a b))
    else .mul (rewriteSubexpr cols shared a) (rewriteSubexpr cols shared b)
  | .call op a b =>
    if shared.contains (.call op a b) then .col (cols.length + shared.idxOf (.call op a b))
    else .call op (rewriteSubexpr cols shared a) (rewriteSubexpr cols shared b)

private theorem eval_shared_col (cols : List Nat) (shared : List Expr) (r : Row) {e : Expr}
    (hmem : shared.contains e = true) :
    (Expr.col (cols.length + shared.idxOf e)).eval (project (cols.map Expr.col ++ shared) r) =
      e.eval r := by
  have hin : e ∈ shared := List.contains_iff_mem.mp hmem
  have hi : shared.idxOf e < shared.length := List.idxOf_lt_length_iff.mpr hin
  simp only [Expr.eval, Row.atCol, project, List.map_append, List.map_map]
  rw [List.getElem?_append_right (by simp), List.length_map, Nat.add_sub_cancel_left]
  rw [List.getElem?_eq_getElem (by simpa using hi)]
  simp [List.getElem_idxOf]

theorem rewriteSubexpr_eval (cols : List Nat) (shared : List Expr) (r : Row) (e : Expr)
    (hcols : ∀ c ∈ unsharedCols shared e, c ∈ cols) :
    (rewriteSubexpr cols shared e).eval (project (cols.map Expr.col ++ shared) r) = e.eval r := by
  induction e with
  | lit v =>
    simp only [rewriteSubexpr]
    split
    · next hmem => exact eval_shared_col cols shared r hmem
    · rfl
  | col c =>
    simp only [rewriteSubexpr]
    split
    · next hmem => exact eval_shared_col cols shared r hmem
    · next hnot =>
      have hc : c ∈ cols := hcols c (by simp only [unsharedCols, hnot, Bool.false_eq_true, ↓reduceIte, List.mem_singleton])
      have hi : cols.idxOf c < cols.length := List.idxOf_lt_length_iff.mpr hc
      simp only [Expr.eval, Row.atCol, project, List.map_append, List.map_map]
      rw [List.getElem?_append_left (by simpa using hi)]
      rw [List.getElem?_eq_getElem (by simpa using hi)]
      simp [List.getElem_idxOf, Expr.eval, Row.atCol]
  | abs x ih =>
    simp only [rewriteSubexpr]
    split
    · next hmem => exact eval_shared_col cols shared r hmem
    · next hnot =>
      have hx : ∀ c ∈ unsharedCols shared x, c ∈ cols := fun c hc =>
        hcols c (by simp only [unsharedCols, hnot, Bool.false_eq_true, ↓reduceIte]; exact hc)
      simp only [Expr.eval, ih hx]
  | add a b iha ihb =>
    simp only [rewriteSubexpr]
    split
    · next hmem => exact eval_shared_col cols shared r hmem
    · next hnot =>
      have ha : ∀ c ∈ unsharedCols shared a, c ∈ cols := fun c hc =>
        hcols c (by simp only [unsharedCols, hnot, Bool.false_eq_true, ↓reduceIte, List.mem_append]; exact Or.inl hc)
      have hb : ∀ c ∈ unsharedCols shared b, c ∈ cols := fun c hc =>
        hcols c (by simp only [unsharedCols, hnot, Bool.false_eq_true, ↓reduceIte, List.mem_append]; exact Or.inr hc)
      simp only [Expr.eval, iha ha, ihb hb]
  | mul a b iha ihb =>
    simp only [rewriteSubexpr]
    split
    · next hmem => exact eval_shared_col cols shared r hmem
    · next hnot =>
      have ha : ∀ c ∈ unsharedCols shared a, c ∈ cols := fun c hc =>
        hcols c (by simp only [unsharedCols, hnot, Bool.false_eq_true, ↓reduceIte, List.mem_append]; exact Or.inl hc)
      have hb : ∀ c ∈ unsharedCols shared b, c ∈ cols := fun c hc =>
        hcols c (by simp only [unsharedCols, hnot, Bool.false_eq_true, ↓reduceIte, List.mem_append]; exact Or.inr hc)
      simp only [Expr.eval, iha ha, ihb hb]
  | call op a b iha ihb =>
    simp only [rewriteSubexpr]
    split
    · next hmem => exact eval_shared_col cols shared r hmem
    · next hnot =>
      have ha : ∀ c ∈ unsharedCols shared a, c ∈ cols := fun c hc =>
        hcols c (by simp only [unsharedCols, hnot, Bool.false_eq_true, ↓reduceIte, List.mem_append]; exact Or.inl hc)
      have hb : ∀ c ∈ unsharedCols shared b, c ∈ cols := fun c hc =>
        hcols c (by simp only [unsharedCols, hnot, Bool.false_eq_true, ↓reduceIte, List.mem_append]; exact Or.inr hc)
      simp only [Expr.eval, iha ha, ihb hb]

theorem subexprCse_project (es : List Expr) (shared : List Expr) (t : Table) :
    let cols := (es.flatMap (unsharedCols shared)).eraseDups
    (t.map (project (cols.map Expr.col ++ shared))).map
      (project (es.map (rewriteSubexpr cols shared))) =
    t.map (project es) := by
  dsimp only
  rw [List.map_map]
  apply List.map_congr_left
  intro r _
  simp only [Function.comp_def, project, List.map_map]
  apply List.map_congr_left
  intro e he
  exact rewriteSubexpr_eval _ shared r e fun c hc =>
    SetEq.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨e, he, hc⟩)

/-- Factors any repeated non-trivial subexpression (whether appearing at top level and nested
    inside another expression, or nested multiple times) into a child `.project` computed once
    per row and referenced by `.col` above. -/
def subexprCse : Expansion where
  apply _ n := match n with
    | .project es i =>
      let shared := maximalRepeatedSubexprs es
      if shared.isEmpty then .keep n
      else
        let cols := (es.flatMap (unsharedCols shared)).eraseDups
        let inner := cols.map Expr.col ++ shared
        let outer := es.map (rewriteSubexpr cols shared)
        ⟨[.project outer 0, .project inner i], 0⟩
    | .calc p es i =>
      let shared := maximalRepeatedSubexprs es
      if shared.isEmpty then .keep n
      else
        let cols := (es.flatMap (unsharedCols shared)).eraseDups
        let inner := cols.map Expr.col ++ shared
        let outer := es.map (rewriteSubexpr cols shared)
        ⟨[.project outer 0, .calc p inner i], 0⟩
    | n => .keep n
  sound db g n := by
    cases n with
    | project es i =>
      dsimp only
      split
      · rfl
      · exact subexprCse_project es (maximalRepeatedSubexprs es) (read (tables db g) i)
    | «calc» p es i =>
      dsimp only
      split
      · rfl
      · exact subexprCse_project es (maximalRepeatedSubexprs es)
          ((read (tables db g) i).filter (test p))
    | _ => rfl

def subexprCseRule : Rule :=
  .ofExpansion ⟨"expr.subexpr-cse", "projection", [.explore], 46,
    fun | .project es _ | .calc _ es _ => !(maximalRepeatedSubexprs es).isEmpty | _ => false⟩
    subexprCse

end SummonDB.DAG
