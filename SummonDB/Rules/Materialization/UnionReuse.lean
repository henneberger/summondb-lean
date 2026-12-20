import SummonDB.Rewrite.Registry.Core

namespace SummonDB.DAG

/-!
# Scan Reuse with Projection Union (`mat.scan-reuse-union`)

When a `UNION ALL` combines two different projections over the same wide table scan,
identical-scan sharing (`materialize.share` / `materialize.equiv-share`) cannot share
the projections because their projection lists differ. This rule introduces a single
materialized (`tableSpool`) narrow projection over the union of column demands from
both branches and remaps both projections to read from that shared spool.
-/

/-- Collect all column indices referenced in an expression. -/
def exprCols : Expr → List Nat
  | .abs a => exprCols a
  | .lit _ => []
  | .col i => [i]
  | .add a b => exprCols a ++ exprCols b
  | .call builtin a b => exprCols a ++ exprCols b
  | .mul a b => exprCols a ++ exprCols b

/-- Collect all column indices referenced in a projection expression list. -/
def exprsCols (es : List Expr) : List Nat :=
  es.flatMap exprCols

/-- Deduplicate column indices while preserving first-seen order. -/
def dedupColsAux (seen : List Nat) : List Nat → List Nat
  | [] => []
  | c :: cs =>
    if seen.contains c then dedupColsAux seen cs
    else c :: dedupColsAux (c :: seen) cs

/-- Union of column demands from two projection expression lists, deduplicated in
first-seen order. -/
def unionCols (es₁ es₂ : List Expr) : List Nat :=
  dedupColsAux [] (exprsCols es₁ ++ exprsCols es₂)

/-- Find the position of column `c` in `cols`. -/
def findColIdx : List Nat → Nat → Option Nat
  | [], _ => none
  | x :: xs, c => if x == c then some 0 else (findColIdx xs c).map Nat.succ

/-- Narrow projection expressions selecting the demanded columns in `cols`. -/
def narrowExprs (cols : List Nat) : List Expr :=
  cols.map Expr.col

/-- Remap column references in `e` to read from `narrowExprs cols`. -/
def remapExpr (cols : List Nat) : Expr → Expr
  | .abs a => .abs (remapExpr cols a)
  | .lit v => .lit v
  | .col i => .col ((findColIdx cols i).getD i)
  | .add a b => .add (remapExpr cols a) (remapExpr cols b)
  | .call builtin a b => .call builtin (remapExpr cols a) (remapExpr cols b)
  | .mul a b => .mul (remapExpr cols a) (remapExpr cols b)

/-- Check whether `cols` is strictly narrower than the schema of table `tbl` in `sources`. -/
def isNarrowScanFor (sources : Schemas) (tbl : String) (cols : List Nat) : Bool :=
  match sources tbl with
  | some s => decide (cols.length < s.length)
  | none => false

theorem mem_dedupColsAux (seen cs : List Nat) {c : Nat} (h : c ∈ cs) :
    c ∈ seen ∨ c ∈ dedupColsAux seen cs := by
  induction cs generalizing seen with
  | nil => cases h
  | cons x xs ih =>
    simp only [dedupColsAux]
    rcases List.mem_cons.mp h with rfl | hxs
    · by_cases hs : seen.contains c = true
      · left; exact List.mem_of_elem_eq_true hs
      · right; rw [if_neg hs]; exact List.mem_cons_self
    · by_cases hs : seen.contains x = true
      · rw [if_pos hs]
        exact ih seen hxs
      · rw [if_neg hs]
        rcases ih (x :: seen) hxs with hseen | hres
        · rcases List.mem_cons.mp hseen with rfl | hseen'
          · right; exact List.mem_cons_self
          · left; exact hseen'
        · right; exact List.mem_cons_of_mem _ hres

theorem mem_unionCols_left {es₁ es₂ : List Expr} {c : Nat} (h : c ∈ exprsCols es₁) :
    c ∈ unionCols es₁ es₂ := by
  rcases mem_dedupColsAux [] (exprsCols es₁ ++ exprsCols es₂)
      (List.mem_append_left _ h) with hnil | hmem
  · cases hnil
  · exact hmem

theorem mem_unionCols_right {es₁ es₂ : List Expr} {c : Nat} (h : c ∈ exprsCols es₂) :
    c ∈ unionCols es₁ es₂ := by
  rcases mem_dedupColsAux [] (exprsCols es₁ ++ exprsCols es₂)
      (List.mem_append_right _ h) with hnil | hmem
  · cases hnil
  · exact hmem

theorem findColIdx_getElem? :
    ∀ (cols : List Nat) (c k : Nat), findColIdx cols c = some k → cols[k]? = some c
  | [], _, _, h => by cases h
  | x :: xs, c, k, h => by
    unfold findColIdx at h
    by_cases hxc : (x == c) = true
    · simp only [hxc, ↓reduceIte, Option.some.injEq] at h
      subst h
      have heq : x = c := eq_of_beq hxc
      simp [heq]
    · simp only [hxc, Bool.false_eq_true, ↓reduceIte] at h
      cases hf : findColIdx xs c with
      | none => simp [hf] at h
      | some k' =>
        simp [hf] at h
        subst h
        exact findColIdx_getElem? xs c k' hf

theorem findColIdx_of_mem :
    ∀ (cols : List Nat) {c : Nat}, c ∈ cols → ∃ k, findColIdx cols c = some k
  | [], _, h => by cases h
  | x :: xs, c, h => by
    unfold findColIdx
    by_cases hxc : (x == c) = true
    · exact ⟨0, by simp [hxc]⟩
    · have hne : c ≠ x := fun heq => hxc (by subst heq; exact beq_self_eq_true _)
      rcases List.mem_cons.mp h with rfl | hxs
      · exact absurd rfl hne
      · obtain ⟨k, hk⟩ := findColIdx_of_mem xs hxs
        exact ⟨k + 1, by simp [hxc, hk]⟩

theorem remapExpr_eval (cols : List Nat) (r : Row) (e : Expr)
    (h : ∀ c ∈ exprCols e, c ∈ cols) :
    (remapExpr cols e).eval (project (narrowExprs cols) r) = e.eval r := by
  induction e with
  | abs a ih =>
    simp only [remapExpr, Expr.eval]
    rw [ih h]
  | lit v => rfl
  | col i =>
    have hi : i ∈ cols := h i (by simp [exprCols])
    obtain ⟨k, hk⟩ := findColIdx_of_mem cols hi
    have hget : cols[k]? = some i := findColIdx_getElem? cols i k hk
    simp [remapExpr, hk, Expr.eval, Row.atCol, project, narrowExprs, hget]
  | add a b iha ihb =>
    simp only [remapExpr, Expr.eval]
    rw [iha fun c hc => h c (by simp [exprCols, hc]),
        ihb fun c hc => h c (by simp [exprCols, hc])]
  | call builtin a b iha ihb =>
    simp only [remapExpr, Expr.eval]
    rw [iha fun c hc => h c (by simp [exprCols, hc]),
        ihb fun c hc => h c (by simp [exprCols, hc])]
  | mul a b iha ihb =>
    simp only [remapExpr, Expr.eval]
    rw [iha fun c hc => h c (by simp [exprCols, hc]),
        ihb fun c hc => h c (by simp [exprCols, hc])]

theorem project_remap_narrow (cols : List Nat) (es : List Expr) (t : Table)
    (h : ∀ c ∈ exprsCols es, c ∈ cols) :
    (t.map (project (narrowExprs cols))).map (project (es.map (remapExpr cols))) =
      t.map (project es) := by
  rw [List.map_map]
  apply List.map_congr_left
  intro r _
  simp only [Function.comp_apply, project, List.map_map]
  apply List.map_congr_left
  intro e he
  exact remapExpr_eval cols r e fun c hc =>
    h c (List.mem_flatMap.mpr ⟨e, he, hc⟩)

/-- Certified `Expansion` for `mat.scan-reuse-union`: shares a materialized (`tableSpool`)
narrow projection of the union of column demands from two different projections of the same
wide scan feeding `UNION ALL`, and remaps both projections onto that spool. -/
def unionReuseExpansion (sources : Schemas) : Expansion where
  apply g n := match n with
    | .union true i j =>
      match prior g i, prior g j with
      | .project es₁ s₁, .project es₂ s₂ =>
        if es₁ != es₂ then
          match prior g s₁, prior g s₂ with
          | .scan tbl₁, .scan tbl₂ =>
            let cols := unionCols es₁ es₂
            if tbl₁ == tbl₂ && isNarrowScanFor sources tbl₁ cols then
              let narrow := narrowExprs cols
              let es₁' := es₁.map (remapExpr cols)
              let es₂' := es₂.map (remapExpr cols)
              ⟨[ .union true 0 1,
                 .project es₁' 1,
                 .project es₂' 0,
                 .tableSpool 0,
                 .project narrow s₁ ], 0⟩
            else .keep n
          | _, _ => .keep n
        else .keep n
      | _, _ => .keep n
    | _ => .keep n
  sound db g n := by
    cases n with
    | union all i j =>
      cases all with
      | false => rfl
      | true =>
        dsimp only
        split
        · next es₁ s₁ es₂ s₂ hi hj =>
          split
          · split
            · next tbl₁ tbl₂ hs₁ hs₂ =>
              split
              · next hcond =>
                have htbl : tbl₁ = tbl₂ := eq_of_beq (Bool.and_eq_true _ _ |>.mp hcond).1
                have hscan : read (tables db g) s₁ = read (tables db g) s₂ := by
                  rw [← prior_exec db g s₁, ← prior_exec db g s₂, hs₁, hs₂, htbl]
                have hleft :
                    ((read (tables db g) s₁).map (project (narrowExprs (unionCols es₁ es₂)))).map
                      (project (es₁.map (remapExpr (unionCols es₁ es₂)))) =
                    read (tables db g) i := by
                  rw [project_remap_narrow _ es₁ _ (fun _ hc => mem_unionCols_left hc)]
                  rw [← prior_exec db g i, hi]
                  rfl
                have hright :
                    ((read (tables db g) s₁).map (project (narrowExprs (unionCols es₁ es₂)))).map
                      (project (es₂.map (remapExpr (unionCols es₁ es₂)))) =
                    read (tables db g) j := by
                  rw [project_remap_narrow _ es₂ _ (fun _ hc => mem_unionCols_right hc)]
                  rw [hscan, ← prior_exec db g j, hj]
                  rfl
                change setRows true
                    (((read (tables db g) s₁).map (project (narrowExprs (unionCols es₁ es₂)))).map
                        (project (es₁.map (remapExpr (unionCols es₁ es₂)))) ++
                     ((read (tables db g) s₁).map (project (narrowExprs (unionCols es₁ es₂)))).map
                        (project (es₂.map (remapExpr (unionCols es₁ es₂))))) =
                  setRows true (read (tables db g) i ++ read (tables db g) j)
                rw [hleft, hright]
              · rfl
            · rfl
          · rfl
        · rfl
    | _ => rfl

/-- `unionReuseExpansion` never rewrites `UNION DISTINCT`. -/
theorem unionReuseExpansion_no_union_distinct (sources : Schemas) (g : Graph) (i j : Nat) :
    (unionReuseExpansion sources).apply g (.union false i j) = .keep (.union false i j) := rfl

/-- Certified pass for `mat.scan-reuse-union`. -/
def unionReusePass (sources : Schemas) : Pass :=
  (unionReuseExpansion sources).toPass "mat.scan-reuse-union"

/-- Certified `Rule` for `mat.scan-reuse-union`: shares a materialized narrow projection
of the union of column demands from two different projections of the same wide scan
feeding `UNION ALL`, remapping both branches. -/
def UnionReuseTopicRule : Rule :=
  .ofPass
    ⟨"mat.scan-reuse-union", "materialization", [.explore], 45,
      fun | .union true _ _ => true | _ => false⟩
    unionReusePass

end SummonDB.DAG
