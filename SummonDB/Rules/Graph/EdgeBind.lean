import SummonDB.Rewrite.Registry.Core
import SummonDB.Metadata.Width
import SummonDB.Rules.Predicate.Remap
import SummonDB.Rules.Graph.Pruning

namespace SummonDB.DAG

/-!
# Certified Edge-Binding Elision (`graph.edge-bind-elide`)

Skips resolving a representative edge id (a tensor lookup through the
materialize / deduplicate / delta layers of the recursion) when nothing in the
iteration reads the edge columns.

Concretely: the edge input of a `repeatUnion spec i j` is a literal `.values`
relation whose every row has uniform width `w + n` (frontier width `w`, `n > 0`
edge columns).  If neither `spec.condition` nor `spec.project` mentions a
column at or beyond index `w + k` (for a `k` strictly smaller than `n`), then
the edge rows may be narrowed to `List.take k` without changing the recursion.

Because rows are narrowed via `List.take k` (never deduplicated), exact row
order and bag multiplicities are preserved for both `spec.all = true` and
`spec.all = false`.  Because `Expansion.rebuild` leaves the original graph tail
intact, any other root or consumer referencing the original literal edge table
retains all columns unchanged.
-/

/-- Minimum row prefix width needed to evaluate `e` (`0` if `e` references no columns). -/
def exprColBound : Expr → Nat
  | .abs x => exprColBound x
  | .lit _ => 0
  | .col i => i + 1
  | .add a b | .mul a b | .call _ a b => max (exprColBound a) (exprColBound b)

/-- Minimum row prefix width needed to evaluate `p` (`0` if `p` references no columns). -/
def predColBound : Pred → Nat
  | .const _ | .unknown => 0
  | .isNull a => exprColBound a
  | .notDistinct a b | .gt a b | .eq a b => max (exprColBound a) (exprColBound b)
  | .and a b | .or a b => max (predColBound a) (predColBound b)
  | .neg p => predColBound p

/-- Minimum edge-row prefix width needed by `spec` when frontier rows have width `w`.
Clamped at `0` so a solver that cannot see any edge usage never requests a negative prefix. -/
def usedEdgePrefix (w : Nat) (spec : Iteration) : Nat :=
  let projBound := spec.project.foldl (fun acc e => max acc (exprColBound e)) 0
  let totalBound := max (predColBound spec.condition) projBound
  totalBound - w

theorem exprColBound_le_of_colsBelow {w : Nat} {e : Expr}
    (h : exprColsBelow w e = true) : exprColBound e ≤ w := by
  induction e generalizing w with
  | abs x ih => simpa [exprColBound] using ih h
  | lit v => simp [exprColBound]
  | col i =>
    simp only [exprColsBelow, decide_eq_true_eq] at h
    simp [exprColBound]; omega
  | add a b iha ihb =>
    simp only [exprColsBelow, Bool.and_eq_true] at h
    simp only [exprColBound]
    exact max_le (iha h.1) (ihb h.2)
  | mul a b iha ihb =>
    simp only [exprColsBelow, Bool.and_eq_true] at h
    simp only [exprColBound]
    exact max_le (iha h.1) (ihb h.2)
  | call op a b iha ihb =>
    simp only [exprColsBelow, Bool.and_eq_true] at h
    simp only [exprColBound]
    exact max_le (iha h.1) (ihb h.2)

theorem predColBound_le_of_colsBelow {w : Nat} {p : Pred}
    (h : predColsBelow w p = true) : predColBound p ≤ w := by
  induction p generalizing w with
  | const b => simp [predColBound]
  | unknown => simp [predColBound]
  | isNull a =>
    simp only [predColsBelow] at h
    simpa [predColBound] using exprColBound_le_of_colsBelow h
  | notDistinct a b =>
    simp only [predColsBelow, Bool.and_eq_true] at h
    simp only [predColBound]
    exact max_le (exprColBound_le_of_colsBelow h.1) (exprColBound_le_of_colsBelow h.2)
  | gt a b =>
    simp only [predColsBelow, Bool.and_eq_true] at h
    simp only [predColBound]
    exact max_le (exprColBound_le_of_colsBelow h.1) (exprColBound_le_of_colsBelow h.2)
  | eq a b =>
    simp only [predColsBelow, Bool.and_eq_true] at h
    simp only [predColBound]
    exact max_le (exprColBound_le_of_colsBelow h.1) (exprColBound_le_of_colsBelow h.2)
  | and a b iha ihb =>
    simp only [predColsBelow, Bool.and_eq_true] at h
    simp only [predColBound]
    exact max_le (iha h.1) (ihb h.2)
  | or a b iha ihb =>
    simp only [predColsBelow, Bool.and_eq_true] at h
    simp only [predColBound]
    exact max_le (iha h.1) (ihb h.2)
  | neg a ih =>
    simp only [predColsBelow] at h
    simpa [predColBound] using ih h

private theorem foldl_max_le (es : List Expr) (acc w : Nat)
    (hacc : acc ≤ w) (h : es.all (exprColsBelow w) = true) :
    es.foldl (fun acc e => max acc (exprColBound e)) acc ≤ w := by
  induction es generalizing acc with
  | nil => exact hacc
  | cons e es ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [List.foldl_cons]
    exact ih (max acc (exprColBound e)) (max_le hacc (exprColBound_le_of_colsBelow h.1)) h.2

theorem project_bound_le (es : List Expr) (w : Nat)
    (h : es.all (exprColsBelow w) = true) :
    es.foldl (fun acc e => max acc (exprColBound e)) 0 ≤ w :=
  foldl_max_le es 0 w (Nat.zero_le w) h

/-- A guard that asks for zero edge columns whenever the condition and projection are
fully visible in the frontier: the used prefix is then empty. -/
theorem usedEdgePrefix_zero (w : Nat) (spec : Iteration)
    (hproj : spec.project.all (exprColsBelow w) = true)
    (hcond : predColsBelow w spec.condition = true) :
    usedEdgePrefix w spec = 0 := by
  have h1 := predColBound_le_of_colsBelow hcond
  have h2 := project_bound_le spec.project w hproj
  have h3 : max (predColBound spec.condition)
      (spec.project.foldl (fun acc e => max acc (exprColBound e)) 0) ≤ w := max_le h1 h2
  unfold usedEdgePrefix
  exact Nat.sub_eq_zero_of_le h3

theorem expr_eval_append_take (a b : Row) (k : Nat) (e : Expr)
    (he : exprColsBelow (a.length + k) e = true) :
    e.eval (a ++ b.take k) = e.eval (a ++ b) := by
  by_cases hlen : k ≤ b.length
  · have hlen' : (a ++ b.take k).length = a.length + k := by
      simp [List.length_take, Nat.min_eq_left hlen]
    have hsplit : a ++ b = (a ++ b.take k) ++ b.drop k := by
      rw [List.append_assoc, List.take_append_drop]
    rw [hsplit]
    exact (expr_eval_append_left (a ++ b.take k) (b.drop k) e (hlen' ▸ he)).symm
  · have hle : b.length ≤ k := Nat.le_of_not_ge hlen
    rw [List.take_of_length_le hle]

theorem project_append_take (a b : Row) (k : Nat) (es : List Expr)
    (hes : es.all (exprColsBelow (a.length + k)) = true) :
    SummonDB.project es (a ++ b.take k) = SummonDB.project es (a ++ b) := by
  unfold SummonDB.project
  apply List.map_congr_left
  intro e he
  exact expr_eval_append_take a b k e (List.all_eq_true.mp hes e he)

theorem test_append_take (a b : Row) (k : Nat) (p : Pred)
    (hp : predColsBelow (a.length + k) p = true) :
    test p (a ++ b.take k) = test p (a ++ b) := by
  by_cases hlen : k ≤ b.length
  · have hlen' : (a ++ b.take k).length = a.length + k := by
      simp [List.length_take, Nat.min_eq_left hlen]
    have hsplit : a ++ b = (a ++ b.take k) ++ b.drop k := by
      rw [List.append_assoc, List.take_append_drop]
    unfold test
    rw [hsplit]
    exact congrArg Truth.accept
      (pred_eval_append_left (a ++ b.take k) (b.drop k) p (hlen' ▸ hp)).symm
  · have hle : b.length ≤ k := Nat.le_of_not_ge hlen
    rw [List.take_of_length_le hle]

private theorem step_map_take (spec : Iteration) (w k : Nat)
    (hcond : predColsBelow (w + k) spec.condition = true)
    (hproj : spec.project.all (exprColsBelow (w + k)) = true)
    (a : Row) (ha : a.length = w) (links : Table) :
    (((links.map (List.take k)).map (a ++ ·)).filter (test spec.condition)).map
        (SummonDB.project spec.project) =
      ((links.map (a ++ ·)).filter (test spec.condition)).map
        (SummonDB.project spec.project) := by
  induction links with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.map_cons, List.filter_cons]
    have ht : test spec.condition (a ++ b.take k) = test spec.condition (a ++ b) :=
      test_append_take a b k spec.condition (ha.symm ▸ hcond)
    rw [ht]
    cases test spec.condition (a ++ b) with
    | false => exact ih
    | true =>
      simp only [↓reduceIte, List.map_cons]
      rw [project_append_take a b k spec.project (ha.symm ▸ hproj), ih]

theorem advance_map_take (spec : Iteration) (w k : Nat)
    (hcond : predColsBelow (w + k) spec.condition = true)
    (hproj : spec.project.all (exprColsBelow (w + k)) = true)
    (delta links : Table) (hdelta : ∀ a ∈ delta, a.length = w) :
    (joinRows .inner spec.condition delta (links.map (List.take k))).map
        (SummonDB.project spec.project) =
      (joinRows .inner spec.condition delta links).map
        (SummonDB.project spec.project) := by
  simp only [joinRows]
  induction delta with
  | nil => rfl
  | cons a rest ih =>
    have ha : a.length = w := hdelta a (List.mem_cons_self ..)
    have hrest : ∀ x ∈ rest, x.length = w := fun x hx => hdelta x (List.mem_cons_of_mem a hx)
    simp only [List.flatMap_cons, List.filter_append, List.map_append]
    rw [step_map_take spec w k hcond hproj a ha links, ih hrest]

/-- Exact soundness of dropping unused trailing edge columns in `Iteration.run`:
preserves exact row order and bag multiplicities for both `all = true` and `all = false`. -/
theorem iteration_run_edge_bind_elide (spec : Iteration) (w k : Nat)
    (hplen : spec.project.length = w)
    (hcond : predColsBelow (w + k) spec.condition = true)
    (hproj : spec.project.all (exprColsBelow (w + k)) = true)
    (seed links : Table) (hseed : ∀ r ∈ seed, r.length = w) :
    spec.run seed (links.map (List.take k)) = spec.run seed links := by
  unfold Iteration.run iterateRows
  have hinit : ∀ r ∈ (if spec.all then seed else seed.eraseDups), r.length = w := by
    intro r hr
    cases hall : spec.all with
    | true => exact hseed r (by simpa [hall] using hr)
    | false =>
      simp only [hall, Bool.false_eq_true, ↓reduceIte] at hr
      exact hseed r (SetEq.mem_eraseDups.mp hr)
  apply Rules.Graph.Pruning.iterateRows_go_congr_width spec.all w _ _ ?_ ?_ spec.limit _ _ hinit
  · intro delta hdelta
    exact advance_map_take spec w k hcond hproj delta links hdelta
  · intro delta r hr
    rcases List.mem_map.mp hr with ⟨x, _, rfl⟩
    simp [SummonDB.project, hplen]

/-! ### The pass -/

/-- `graph.edge-bind-elide`: narrow an unused trailing-column edge relation of a
`repeatUnion` to the prefix of columns the iteration condition and step projection
actually read. -/
def edgeBindElideRule : Expansion where
  apply g n := match n with
    | .repeatUnion spec i j =>
      match prior g j with
      | .values edgeSchema rows =>
        let widths := tabulate rowWidthProperty.derive g
        match DAG.read widths i with
        | none => .keep n
        | some w =>
          let k := usedEdgePrefix w spec
          if spec.project.length == w &&
              spec.project.all (exprColsBelow (w + k)) &&
              predColsBelow (w + k) spec.condition &&
              decide (k < edgeSchema.length) then
            ⟨[.repeatUnion spec (i + 1) 0,
              .values (edgeSchema.take k) (rows.map (List.take k))], 0⟩
          else .keep n
      | _ => .keep n
    | _ => .keep n
  sound := by
    intro db g n
    cases n with
    | repeatUnion spec i j =>
      dsimp only
      cases hp : prior g j with
      | values edgeSchema rows =>
        dsimp only
        cases hw : DAG.read (tabulate rowWidthProperty.derive g) i with
        | none => rfl
        | some w =>
          dsimp only
          split
          · next hguard =>
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hguard
            rcases hguard with ⟨⟨⟨hplen, hproj⟩, hcond⟩, hk⟩
            simp only [Replacement.result, List.cons_append, List.nil_append,
              tables_cons, read_cons, Node.exec]
            have hlinks : DAG.read (tables db g) j = rows := by
              rw [← prior_exec db g j, hp]; rfl
            have hseed : ∀ r ∈ DAG.read (tables db g) i, r.length = w :=
              Property.correct rowWidthProperty db trivial g i w hw
            rw [hlinks]
            exact iteration_run_edge_bind_elide spec w
              (usedEdgePrefix w spec) hplen hcond hproj _ rows hseed
          · rfl
      | _ => rfl
    | _ => rfl

/-- Certified pass for `graph.edge-bind-elide`. -/
def edgeBindElide : Pass := edgeBindElideRule.toPass "graph.edge-bind-elide"

/-- Certified `Rule` for `graph.edge-bind-elide` (exploration phase, priority 45). -/
def EdgeBindTopicRule : Rule :=
  .ofExpansion
    ⟨"graph.edge-bind-elide", "graph", [.explore], 45,
      fun | .repeatUnion .. => true | _ => false⟩
    edgeBindElideRule

end SummonDB.DAG
