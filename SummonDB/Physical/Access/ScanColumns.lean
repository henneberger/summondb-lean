import SummonDB.Physical.Access.ScanFilter
import SummonDB.Physical.Policy
import SummonDB.Semantics.Aggregates
import SummonDB.Rules.Projection.JoinPrune
import SummonDB.Rules.Projection.Compose
import SummonDB.Rules.Join.Elimination
import SummonDB.DAG.Compaction.Dense

namespace SummonDB.Physical

/-!
## Arbitrary Column-Subset Projection Pushdown into Scans

Computes the exact sorted subset of base-table columns required by a single-use
`.scan` node's consumer (`.project`, `.calc`, `.filter`, or `.aggregate`,
including `.filter` / identity `.calc` under `.project` or `.aggregate`),
remaps column references into the compacted scan layout, and proves exact
evaluation equivalence for expressions, predicates, projections, calcs,
aggregates, and remapped scan-level filter pushdown.
-/

/-- Collect all column indices referenced by an expression. -/
def exprCols : Expr → List Nat
  | .col c => [c]
  | .lit _ => []
  | .abs a => exprCols a
  | .add a b | .mul a b | .call _ a b => exprCols a ++ exprCols b

/-- Collect all column indices referenced by a predicate. -/
def predCols : Pred → List Nat
  | .const _ | .unknown => []
  | .isNull a => exprCols a
  | .eq a b | .gt a b | .notDistinct a b => exprCols a ++ exprCols b
  | .and p q | .or p q => predCols p ++ predCols q
  | .neg p => predCols p

/-- Collect all column indices referenced by an aggregate function. -/
def aggFnCols : Aggregate → List Nat
  | .count => []
  | .countExpr e | .sum e | .min e | .max e | .avg e => exprCols e

/-- Collect all column indices referenced by an aggregate call (excluding order keys). -/
def aggCallCols (c : AggCall) : List Nat :=
  aggFnCols c.fn ++ predCols c.filter

/-- Collect all column indices referenced by a grouping specification. -/
def groupingCols (g : Grouping) : List Nat :=
  g.keys.flatMap exprCols ++ g.calls.flatMap aggCallCols

/-- Remap column references in an expression from base scan positions to positions
    in the pruned column list `cols`. -/
def remapExpr (cols : List Nat) : Expr → Expr
  | .col c => .col (cols.idxOf c)
  | .lit v => .lit v
  | .abs a => .abs (remapExpr cols a)
  | .add a b => .add (remapExpr cols a) (remapExpr cols b)
  | .mul a b => .mul (remapExpr cols a) (remapExpr cols b)
  | .call op a b => .call op (remapExpr cols a) (remapExpr cols b)

/-- Remap column references in a predicate from base scan positions to positions
    in the pruned column list `cols`. -/
def remapPred (cols : List Nat) : Pred → Pred
  | .const b => .const b
  | .unknown => .unknown
  | .isNull a => .isNull (remapExpr cols a)
  | .eq a b => .eq (remapExpr cols a) (remapExpr cols b)
  | .gt a b => .gt (remapExpr cols a) (remapExpr cols b)
  | .notDistinct a b => .notDistinct (remapExpr cols a) (remapExpr cols b)
  | .and p q => .and (remapPred cols p) (remapPred cols q)
  | .or p q => .or (remapPred cols p) (remapPred cols q)
  | .neg p => .neg (remapPred cols p)

/-- Remap column references in an aggregate function. -/
def remapAggFn (cols : List Nat) : Aggregate → Aggregate
  | .count => .count
  | .countExpr e => .countExpr (remapExpr cols e)
  | .sum e => .sum (remapExpr cols e)
  | .min e => .min (remapExpr cols e)
  | .max e => .max (remapExpr cols e)
  | .avg e => .avg (remapExpr cols e)

/-- Remap column references in an aggregate call. -/
def remapAggCall (cols : List Nat) (c : AggCall) : AggCall :=
  { c with fn := remapAggFn cols c.fn, filter := remapPred cols c.filter }

/-- Remap column references in a grouping specification. -/
def remapGrouping (cols : List Nat) (g : Grouping) : Grouping :=
  { g with keys := g.keys.map (remapExpr cols), calls := g.calls.map (remapAggCall cols) }

/-- Reading column `cols.idxOf c` from a row projected onto `cols` recovers `Row.atCol r c`. -/
theorem atCol_map_idxOf (r : Row) (cols : List Nat) (c : Nat) (hc : c ∈ cols) :
    Row.atCol (cols.map (Row.atCol r)) (cols.idxOf c) = Row.atCol r c := by
  induction cols with
  | nil => cases hc
  | cons a xs ih =>
    simp only [List.map_cons, List.idxOf_cons]
    by_cases hca : a == c
    · have ha : a = c := eq_of_beq hca
      subst ha
      simp [hca, Row.atCol]
    · simp only [hca, cond_false, Row.atCol, List.getElem?_cons_succ]
      have hmem : c ∈ xs := by
        rcases List.mem_cons.mp hc with rfl | hmem
        · simp at hca
        · exact hmem
      exact ih hmem

/-- Evaluating a remapped expression on a column-pruned row matches the original evaluation. -/
theorem expr_eval_remapCols (cols : List Nat) (r : Row) :
    ∀ e : Expr, (∀ c ∈ exprCols e, c ∈ cols) →
      (remapExpr cols e).eval (cols.map (Row.atCol r)) = e.eval r
  | .col c, h =>
    atCol_map_idxOf r cols c (h c (List.mem_singleton_self c))
  | .lit _, _ => rfl
  | .abs a, h => by
    simp only [remapExpr, Expr.eval]
    rw [expr_eval_remapCols cols r a h]
  | .add a b, h => by
    simp only [remapExpr, Expr.eval]
    rw [expr_eval_remapCols cols r a (fun c hc => h c (List.mem_append_left _ hc)),
        expr_eval_remapCols cols r b (fun c hc => h c (List.mem_append_right _ hc))]
  | .mul a b, h => by
    simp only [remapExpr, Expr.eval]
    rw [expr_eval_remapCols cols r a (fun c hc => h c (List.mem_append_left _ hc)),
        expr_eval_remapCols cols r b (fun c hc => h c (List.mem_append_right _ hc))]
  | .call op a b, h => by
    simp only [remapExpr, Expr.eval]
    rw [expr_eval_remapCols cols r a (fun c hc => h c (List.mem_append_left _ hc)),
        expr_eval_remapCols cols r b (fun c hc => h c (List.mem_append_right _ hc))]

/-- Evaluating a remapped predicate on a column-pruned row matches the original evaluation. -/
theorem pred_eval_remapCols (cols : List Nat) (r : Row) :
    ∀ p : Pred, (∀ c ∈ predCols p, c ∈ cols) →
      (remapPred cols p).eval (cols.map (Row.atCol r)) = p.eval r
  | .const _, _ => rfl
  | .unknown, _ => rfl
  | .isNull a, h => by
    simp only [remapPred, Pred.eval]
    rw [expr_eval_remapCols cols r a h]
  | .eq a b, h => by
    simp only [remapPred, Pred.eval]
    rw [expr_eval_remapCols cols r a (fun c hc => h c (List.mem_append_left _ hc)),
        expr_eval_remapCols cols r b (fun c hc => h c (List.mem_append_right _ hc))]
  | .gt a b, h => by
    simp only [remapPred, Pred.eval]
    rw [expr_eval_remapCols cols r a (fun c hc => h c (List.mem_append_left _ hc)),
        expr_eval_remapCols cols r b (fun c hc => h c (List.mem_append_right _ hc))]
  | .notDistinct a b, h => by
    simp only [remapPred, Pred.eval]
    rw [expr_eval_remapCols cols r a (fun c hc => h c (List.mem_append_left _ hc)),
        expr_eval_remapCols cols r b (fun c hc => h c (List.mem_append_right _ hc))]
  | .and p q, h => by
    simp only [remapPred, Pred.eval]
    rw [pred_eval_remapCols cols r p (fun c hc => h c (List.mem_append_left _ hc)),
        pred_eval_remapCols cols r q (fun c hc => h c (List.mem_append_right _ hc))]
  | .or p q, h => by
    simp only [remapPred, Pred.eval]
    rw [pred_eval_remapCols cols r p (fun c hc => h c (List.mem_append_left _ hc)),
        pred_eval_remapCols cols r q (fun c hc => h c (List.mem_append_right _ hc))]
  | .neg p, h => by
    simp only [remapPred, Pred.eval]
    rw [pred_eval_remapCols cols r p h]

/-- Testing a remapped predicate on a column-pruned row matches `test p r`. -/
theorem pred_test_remapCols (cols : List Nat) (r : Row) (p : Pred)
    (h : ∀ c ∈ predCols p, c ∈ cols) :
    test (remapPred cols p) (cols.map (Row.atCol r)) = test p r :=
  congrArg Truth.accept (pred_eval_remapCols cols r p h)

/-- Projecting a column-pruned table with remapped expressions produces the exact same rows. -/
theorem project_remapCols (cols : List Nat) (es : List Expr) (t : Table)
    (h : ∀ e ∈ es, ∀ c ∈ exprCols e, c ∈ cols) :
    (t.map fun r => cols.map (Row.atCol r)).map (project (es.map (remapExpr cols))) =
      t.map (project es) := by
  rw [List.map_map]
  apply List.map_congr_left
  intro r _
  simp only [Function.comp_def, project, List.map_map]
  apply List.map_congr_left
  intro e he
  exact expr_eval_remapCols cols r e (h e he)

/-- Filtering and projecting a column-pruned table with remapped predicate and expressions
    produces the exact same rows. -/
theorem calc_remapCols (cols : List Nat) (p : Pred) (es : List Expr) (t : Table)
    (hp : ∀ c ∈ predCols p, c ∈ cols)
    (hes : ∀ e ∈ es, ∀ c ∈ exprCols e, c ∈ cols) :
    ((t.map fun r => cols.map (Row.atCol r)).filter (test (remapPred cols p))).map
        (project (es.map (remapExpr cols))) =
      (t.filter (test p)).map (project es) := by
  rw [List.filter_map, List.map_map]
  have hfilt : t.filter (test (remapPred cols p) ∘ fun r => cols.map (Row.atCol r)) =
      t.filter (test p) := by
    apply List.filter_congr
    intro r _
    exact pred_test_remapCols cols r p hp
  rw [hfilt]
  apply List.map_congr_left
  intro r _
  simp only [Function.comp_def, project, List.map_map]
  apply List.map_congr_left
  intro e he
  exact expr_eval_remapCols cols r e (hes e he)

/-- Splitting a remapped predicate into scan-level filters and residual over a column-pruned
    table preserves exact calc output rows. -/
theorem calc_splitScanFilter_remapCols (cols : List Nat) (p : Pred) (es : List Expr) (t : Table)
    (hp : ∀ c ∈ predCols p, c ∈ cols)
    (hes : ∀ e ∈ es, ∀ c ∈ exprCols e, c ∈ cols) :
    let (pushed, residual) := splitScanFilter (remapPred cols p)
    ((((t.map fun r => cols.map (Row.atCol r)).filter
        fun r => pushed.all (fun sf => evalScanFilter sf r)).filter
      (test residual)).map (project (es.map (remapExpr cols)))) =
      (t.filter (test p)).map (project es) := by
  dsimp only
  rw [← filter_splitScanFilter (remapPred cols p) (t.map fun r => cols.map (Row.atCol r))]
  exact calc_remapCols cols p es t hp hes

private theorem numbers_remapCols (cols : List Nat) (e : Expr) (t : Table)
    (h : ∀ c ∈ exprCols e, c ∈ cols) :
    numbers (remapExpr cols e) (t.map fun r => cols.map (Row.atCol r)) = numbers e t := by
  unfold numbers
  rw [List.filterMap_map]
  apply List.filterMap_congr
  intro r _
  simp only [Function.comp_def, expr_eval_remapCols cols r e h]

private theorem present_length_remapCols (cols : List Nat) (e : Expr) (t : Table)
    (h : ∀ c ∈ exprCols e, c ∈ cols) :
    (present (remapExpr cols e) (t.map fun r => cols.map (Row.atCol r))).length =
      (present e t).length := by
  unfold present
  rw [List.filter_map, List.length_map]
  congr 1
  apply List.filter_congr
  intro r _
  simp only [Function.comp_def, expr_eval_remapCols cols r e h]

private theorem aggFn_eval_remapCols (cols : List Nat) (fn : Aggregate) (t : Table)
    (h : ∀ c ∈ aggFnCols fn, c ∈ cols) :
    (remapAggFn cols fn).eval (t.map fun r => cols.map (Row.atCol r)) = fn.eval t := by
  cases fn with
  | count => simp [remapAggFn, Aggregate.eval, SummonDB.count]
  | countExpr e =>
    simp [remapAggFn, Aggregate.eval, SummonDB.count, present_length_remapCols cols e t h]
  | sum e => simp [remapAggFn, Aggregate.eval, numbers_remapCols cols e t h]
  | avg e => simp [remapAggFn, Aggregate.eval, SummonDB.avg, numbers_remapCols cols e t h]
  | min e => simp [remapAggFn, Aggregate.eval, numbers_remapCols cols e t h]
  | max e => simp [remapAggFn, Aggregate.eval, numbers_remapCols cols e t h]

private theorem distinctBy_foldl_map (f : Row → Row) (eq₁ eq₂ : Row → Row → Bool)
    (heq : ∀ a b, eq₁ (f a) (f b) = eq₂ a b) :
    ∀ (rows acc : Table),
      (rows.map f).foldl (fun seen r => if seen.any (eq₁ r) then seen else seen ++ [r]) (acc.map f) =
        (rows.foldl (fun seen r => if seen.any (eq₂ r) then seen else seen ++ [r]) acc).map f
  | [], _ => rfl
  | r :: rs, acc => by
    simp only [List.map_cons, List.foldl_cons]
    have hany : (acc.map f).any (eq₁ (f r)) = acc.any (eq₂ r) := by
      rw [List.any_map]
      congr 1
      funext x
      exact heq r x
    rw [hany]
    cases acc.any (eq₂ r) with
    | true => exact distinctBy_foldl_map f eq₁ eq₂ heq rs acc
    | false =>
      have happ : acc.map f ++ [f r] = (acc ++ [r]).map f := by simp
      rw [happ]
      exact distinctBy_foldl_map f eq₁ eq₂ heq rs (acc ++ [r])

private theorem aggCall_run_remapCols (cols : List Nat) (call : AggCall) (t : Table)
    (hord : call.order = [])
    (hdist : !(call.distinct && call.fn == .count) = true)
    (hcols : ∀ c ∈ aggCallCols call, c ∈ cols) :
    (remapAggCall cols call).run (t.map fun r => cols.map (Row.atCol r)) = call.run t := by
  have hfn : ∀ c ∈ aggFnCols call.fn, c ∈ cols :=
    fun c hc => hcols c (List.mem_append_left _ hc)
  have hfilt : ∀ c ∈ predCols call.filter, c ∈ cols :=
    fun c hc => hcols c (List.mem_append_right _ hc)
  unfold AggCall.run remapAggCall
  dsimp only
  rw [hord]
  simp only [orderRows, List.isEmpty_nil, ↓reduceIte, List.filter_map]
  have hf : t.filter (test (remapPred cols call.filter) ∘ fun r => cols.map (Row.atCol r)) =
      t.filter (test call.filter) := by
    apply List.filter_congr
    intro r _
    exact pred_test_remapCols cols r call.filter hfilt
  rw [hf]
  cases hd : call.distinct with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [aggFn_eval_remapCols cols call.fn _ hfn]
  | true =>
    simp only [↓reduceIte]
    cases hfnCase : call.fn with
    | count =>
      simp [hd, hfnCase] at hdist
    | countExpr e | sum e | avg e | min e | max e =>
      have he : ∀ c ∈ exprCols e, c ∈ cols := by
        simpa [hfnCase, aggFnCols] using hfn
      have hdm := distinctBy_foldl_map
        (fun r => cols.map (Row.atCol r))
        (fun a b => (remapExpr cols e).eval a == (remapExpr cols e).eval b)
        (fun a b => e.eval a == e.eval b)
        (fun a b => by simp [expr_eval_remapCols cols a e he, expr_eval_remapCols cols b e he])
        (t.filter (test call.filter)) []
      simp only [distinctBy, remapAggFn, Aggregate.argument, List.map_nil] at hdm ⊢
      rw [hdm]
      simpa [hfnCase, remapAggFn] using congrArg (fun o => (o.map Cell.num).getD .null)
        (aggFn_eval_remapCols cols call.fn _ hfn)

/-- Grouping and aggregating a column-pruned table with remapped keys and calls produces the
    exact same rows (for unordered aggregate calls without `COUNT(DISTINCT *)`). -/
theorem grouping_remapCols (cols : List Nat) (spec : Grouping) (t : Table)
    (hcalls : ∀ a ∈ spec.calls, a.order = [] ∧ !(a.distinct && a.fn == .count) = true)
    (hcols : ∀ c ∈ groupingCols spec, c ∈ cols) :
    (remapGrouping cols spec).run (t.map fun r => cols.map (Row.atCol r)) = spec.run t := by
  have hkeys : ∀ e ∈ spec.keys, ∀ c ∈ exprCols e, c ∈ cols := by
    intro e he c hc
    exact hcols c (List.mem_append_left _ (List.mem_flatMap.mpr ⟨e, he, hc⟩))
  have hcallCols : ∀ a ∈ spec.calls, ∀ c ∈ aggCallCols a, c ∈ cols := by
    intro a ha c hc
    exact hcols c (List.mem_append_right _ (List.mem_flatMap.mpr ⟨a, ha, hc⟩))
  have hproj : ∀ r, project (spec.keys.map (remapExpr cols)) (cols.map (Row.atCol r)) =
      project spec.keys r := by
    intro r
    simp only [project, List.map_map]
    apply List.map_congr_left
    intro e he
    exact expr_eval_remapCols cols r e (hkeys e he)
  unfold Grouping.run remapGrouping
  simp only [List.length_map]
  apply List.flatMap_congr
  intro indices _
  have hmapKey : (t.map fun r => cols.map (Row.atCol r)).map
      (fun r => (project (spec.keys.map (remapExpr cols)) r).zipIdx.map
        fun (x, i) => if indices.contains i then x else Cell.null) =
      t.map (fun r => (project spec.keys r).zipIdx.map
        fun (x, i) => if indices.contains i then x else Cell.null) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro r _
    simp only [Function.comp_def, hproj]
  rw [hmapKey]
  apply List.map_congr_left
  intro k _
  congr 1
  rw [List.map_map, List.filter_map]
  have hgrp : t.filter ((fun r => ((project (spec.keys.map (remapExpr cols)) r).zipIdx.map
        fun (x, i) => if indices.contains i then x else Cell.null) == k) ∘
        fun r => cols.map (Row.atCol r)) =
      t.filter (fun r => ((project spec.keys r).zipIdx.map
        fun (x, i) => if indices.contains i then x else Cell.null) == k) := by
    apply List.filter_congr
    intro r _
    simp only [Function.comp_def, hproj]
  rw [hgrp]
  apply List.map_congr_left
  intro a ha
  exact aggCall_run_remapCols cols a _ (hcalls a ha).1 (hcalls a ha).2 (hcallCols a ha)

/-- Check if a grouping specification is eligible for column-subset remapping. -/
def canRemapGrouping (g : Grouping) : Bool :=
  g.sets.isNone && g.calls.all fun c => c.order.isEmpty && !(c.distinct && c.fn == .count)

/-- A planned column-subset pushdown for a single-use base scan. -/
structure ScanColPlan where
  /-- DAG offset of the `.scan name` node. -/
  scanOffset : Nat
  /-- Sorted deduplicated base column indices to read (`0 < cols.length < srcWidth`). -/
  cols : List Nat
  /-- DAG offset of the `.project`, `.calc`, `.filter`, or `.aggregate` directly above the scan. -/
  consumerOffset : Nat
  /-- If `consumerOffset` is `.filter` or identity `.calc` and its sole parent is `.project`, that parent's offset. -/
  outerProjectOffset : Option Nat := none
  /-- If `consumerOffset` is `.filter` or identity `.calc` and its sole parent is `.aggregate`, that parent's offset. -/
  outerAggregateOffset : Option Nat := none
  deriving Repr, DecidableEq, Hashable

/-- Plan arbitrary column-subset projection pushdown into single-use base scans. -/
def planScanColumns (m : DAG.MultiRoot) (sources : Schemas) (canProject : String → Bool) :
    List ScanColPlan :=
  let g := m.graph
  g.zipIdx.filterMap fun (node, j) => do
    let .scan name := node | none
    guard (canProject name && DAG.refCount g m.roots j == 1)
    let srcCols ← sources name
    let (consumerNode, i) ← g.zipIdx.find? fun (n, idx) =>
      idx < j && n.refs.any (fun r => idx + 1 + r == j)
    let (rawCols, outerProj, outerAgg) ← match consumerNode with
      | .project es child =>
        if i + 1 + child == j then some (es.flatMap exprCols, none, none) else none
      | .aggregate spec child =>
        if i + 1 + child == j && canRemapGrouping spec then
          some (groupingCols spec, none, none)
        else none
      | .calc p es child =>
        if i + 1 + child == j then
          if es == (List.range srcCols.length).map Expr.col && DAG.refCount g m.roots i == 1 then
            match g.zipIdx.find? fun (pn, k) =>
                k < i && pn.refs.any (fun r => k + 1 + r == i) with
            | some (.project es2 child', k) =>
              if k + 1 + child' == i then
                some (predCols p ++ es2.flatMap exprCols, some k, none)
              else some (predCols p ++ es.flatMap exprCols, none, none)
            | some (.aggregate spec child', k) =>
              if k + 1 + child' == i && canRemapGrouping spec then
                some (predCols p ++ groupingCols spec, none, some k)
              else some (predCols p ++ es.flatMap exprCols, none, none)
            | _ => some (predCols p ++ es.flatMap exprCols, none, none)
          else
            some (predCols p ++ es.flatMap exprCols, none, none)
        else none
      | .filter p child =>
        if i + 1 + child == j && DAG.refCount g m.roots i == 1 then
          match g.zipIdx.find? fun (pn, k) =>
              k < i && pn.refs.any (fun r => k + 1 + r == i) with
          | some (.project es child', k) =>
            if k + 1 + child' == i then
              some (predCols p ++ es.flatMap exprCols, some k, none)
            else none
          | some (.aggregate spec child', k) =>
            if k + 1 + child' == i && canRemapGrouping spec then
              some (predCols p ++ groupingCols spec, none, some k)
            else none
          | _ => none
        else none
      | _ => none
    let cols := rawCols.eraseDups.mergeSort (· ≤ ·)
    guard (!cols.isEmpty && cols.length < srcCols.length && cols.all (· < srcCols.length))
    return {
      scanOffset := j
      cols
      consumerOffset := i
      outerProjectOffset := outerProj
      outerAggregateOffset := outerAgg
    }

/-!
## Cascading Join-Column Pruning with Policy Remapping

Pushes column pruning from `.aggregate`, `.calc`, and `.project` nodes down through
`.inner` and `.left` joins (and intermediate projections/filters) so that `planScanColumns`
can push the minimal column subset directly into base scans, while translating physical
`Policy` offsets and `.hashJoin` left-input widths.
-/

private def isColExpr : Expr → Bool
  | .col _ => true
  | _ => false

private def pruneJoinKindPhys (k : JoinKind) (rWidth : Nat) : JoinKind :=
  match k with
  | .left _ => .left rWidth
  | _ => k

private structure PruneState where
  rebuild : DAG.Rebuild
  decisions : List (Nat × Decision)
  widths : List (Option Nat)

private def pushWidth (ws : List (Option Nat)) (n : DAG.Node) : List (Option Nat) :=
  DAG.rowWidthProperty.derive (DAG.read ws) n :: ws

private def pruneJoinStep (origGraph : DAG.Graph) (policy : Policy)
    (origIdx : Nat) (n : DAG.Node) (st : PruneState) : PruneState :=
  let b := st.rebuild
  let node := n.mapRefs b.translate
  let keepStep : PruneState :=
    let shifted := st.decisions.map fun (off, d) => (off + 1, d)
    let decisions' := match policy.decisionAt origIdx with
      | some d => (0, d) :: shifted
      | none => shifted
    ⟨b.prepend (.keep node), decisions', pushWidth st.widths node⟩
  match n with
  | .filter p iOrig =>
    let i := b.translate iOrig
    let singleUse := DAG.refCount origGraph [0] (origIdx + 1 + iOrig) == 1
    match DAG.prior b.graph i with
    | .project es j =>
      let childIsScan := match DAG.prior b.graph j with | .scan _ => true | _ => false
      if singleUse && childIsScan && es.all isColExpr then
        let p' := (Lineage.projection es).predicate p
        let nFilt : DAG.Node := .filter p' j
        let nProj : DAG.Node := .project es 0
        let shifted := st.decisions.map fun (off, d) => (off + 2, d)
        let ws1 := pushWidth st.widths nFilt
        let ws2 := pushWidth ws1 nProj
        ⟨b.prepend ⟨[nProj, nFilt], 0⟩, shifted, ws2⟩
      else keepStep
    | _ => keepStep
  | .project es iOrig =>
    let i := b.translate iOrig
    let singleUse := DAG.refCount origGraph [0] (origIdx + 1 + iOrig) == 1
    let childIsScan := match DAG.prior b.graph i with | .scan _ => true | _ => false
    let isIdentity := match DAG.read st.widths i with
      | some w => es == DAG.identityExprs w
      | none => false
    if isIdentity && !childIsScan then
      ⟨b.prepend (.bypass i), st.decisions, st.widths⟩
    else
    match DAG.prior b.graph i with
    | .project es₁ j =>
      if es.all isColExpr || es₁.all isColExpr then
        let node' : DAG.Node := .project (es.map (Lineage.projection es₁).substitute) j
        let shifted := st.decisions.map fun (off, d) => (off + 1, d)
        ⟨b.prepend (.keep node'), shifted, pushWidth st.widths node'⟩
      else keepStep
    | .calc p₁ es₁ j =>
      if es.all isColExpr || es₁.all isColExpr then
        let node' : DAG.Node := .calc p₁ (es.map (Lineage.projection es₁).substitute) j
        let shifted := st.decisions.map fun (off, d) => (off + 1, d)
        ⟨b.prepend (.keep node'), shifted, pushWidth st.widths node'⟩
      else keepStep
    | .filter p₁ j =>
      let childIsScan := match DAG.prior b.graph j with | .scan _ => true | _ => false
      if singleUse && !childIsScan then
        match DAG.read st.widths j with
        | some w =>
          let cols := (es.flatMap exprCols ++ predCols p₁).eraseDups.mergeSort (· ≤ ·)
          if !cols.isEmpty && cols.length < w && cols.all (· < w) then
            let nIn : DAG.Node := .project (cols.map .col) j
            let nFilt : DAG.Node := .filter (remapPred cols p₁) 0
            let nOut : DAG.Node := .project (es.map (remapExpr cols)) 0
            let shifted := st.decisions.map fun (off, d) => (off + 3, d)
            let ws1 := pushWidth st.widths nIn
            let ws2 := pushWidth ws1 nFilt
            let ws3 := pushWidth ws2 nOut
            ⟨b.prepend ⟨[nOut, nFilt, nIn], 0⟩, shifted, ws3⟩
          else keepStep
        | none => keepStep
      else keepStep
    | .join k p l r =>
      if !singleUse then keepStep
      else
        match DAG.read st.widths l, DAG.read st.widths r with
        | some wl, some wr =>
          let kindOk := match k with
            | .inner => true
            | .left rw => wr == rw
            | _ => false
          if !kindOk then keepStep
          else
            let used := (es.flatMap exprCols ++ predCols p).eraseDups
            let lCols := (used.filter (fun c => decide (c < wl))).mergeSort (· ≤ ·)
            let rCols := ((used.filter (fun c => decide (wl ≤ c))).map (· - wl)).mergeSort (· ≤ ·)
            if !lCols.isEmpty && !rCols.isEmpty && rCols.all (fun c => decide (c < wr)) then
              let shrinkL := decide (lCols.length < wl)
              let shrinkR := decide (rCols.length < wr)
              let joinDec := st.decisions.lookup i
              if shrinkL && shrinkR then
                let k' := pruneJoinKindPhys k rCols.length
                let p' := DAG.remapJoinPred wl lCols rCols p
                let es' := es.map (DAG.remapJoinExpr wl lCols rCols)
                let nR : DAG.Node := .project (rCols.map .col) r
                let nL : DAG.Node := .project (lCols.map .col) (l + 1)
                let nJ : DAG.Node := .join k' p' 0 1
                let nP : DAG.Node := .project es' 0
                let shifted := st.decisions.map fun (off, d) => (off + 4, d)
                let decisions' := match joinDec with
                  | some (.hashJoin lw) => if lw == wl then (1, .hashJoin lCols.length) :: shifted else shifted
                  | _ => shifted
                let ws1 := pushWidth st.widths nR
                let ws2 := pushWidth ws1 nL
                let ws3 := pushWidth ws2 nJ
                let ws4 := pushWidth ws3 nP
                ⟨b.prepend ⟨[nP, nJ, nL, nR], 0⟩, decisions', ws4⟩
              else if shrinkL then
                let rEff := List.range wr
                let k' := pruneJoinKindPhys k rEff.length
                let p' := DAG.remapJoinPred wl lCols rEff p
                let es' := es.map (DAG.remapJoinExpr wl lCols rEff)
                let nL : DAG.Node := .project (lCols.map .col) l
                let nJ : DAG.Node := .join k' p' 0 (r + 1)
                let nP : DAG.Node := .project es' 0
                let shifted := st.decisions.map fun (off, d) => (off + 3, d)
                let decisions' := match joinDec with
                  | some (.hashJoin lw) => if lw == wl then (1, .hashJoin lCols.length) :: shifted else shifted
                  | _ => shifted
                let ws1 := pushWidth st.widths nL
                let ws2 := pushWidth ws1 nJ
                let ws3 := pushWidth ws2 nP
                ⟨b.prepend ⟨[nP, nJ, nL], 0⟩, decisions', ws3⟩
              else if shrinkR then
                let lEff := List.range wl
                let k' := pruneJoinKindPhys k rCols.length
                let p' := DAG.remapJoinPred wl lEff rCols p
                let es' := es.map (DAG.remapJoinExpr wl lEff rCols)
                let nR : DAG.Node := .project (rCols.map .col) r
                let nJ : DAG.Node := .join k' p' (l + 1) 0
                let nP : DAG.Node := .project es' 0
                let shifted := st.decisions.map fun (off, d) => (off + 3, d)
                let decisions' := match joinDec with
                  | some (.hashJoin lw) => if lw == wl then (1, .hashJoin wl) :: shifted else shifted
                  | _ => shifted
                let ws1 := pushWidth st.widths nR
                let ws2 := pushWidth ws1 nJ
                let ws3 := pushWidth ws2 nP
                ⟨b.prepend ⟨[nP, nJ, nR], 0⟩, decisions', ws3⟩
              else keepStep
            else keepStep
        | _, _ => keepStep
    | _ => keepStep
  | .calc p es iOrig =>
    let i := b.translate iOrig
    let childPrunable := match DAG.prior b.graph i with
      | .join .. | .project .. => true
      | .filter _ j | .calc _ _ j => match DAG.prior b.graph j with | .scan _ => false | _ => true
      | _ => false
    if childPrunable then
      match DAG.read st.widths i with
      | some w =>
        let cols := (es.flatMap exprCols ++ predCols p).eraseDups.mergeSort (· ≤ ·)
        if !cols.isEmpty && cols.length < w && cols.all (· < w) then
          let nIn : DAG.Node := .project (cols.map .col) i
          let nOut : DAG.Node := .calc (remapPred cols p) (es.map (remapExpr cols)) 0
          let shifted := st.decisions.map fun (off, d) => (off + 2, d)
          let ws1 := pushWidth st.widths nIn
          let ws2 := pushWidth ws1 nOut
          ⟨b.prepend ⟨[nOut, nIn], 0⟩, shifted, ws2⟩
        else keepStep
      | none => keepStep
    else keepStep
  | .aggregate spec iOrig =>
    let i := b.translate iOrig
    let childPrunable := match DAG.prior b.graph i with
      | .join .. | .project .. => true
      | .filter _ j | .calc _ _ j => match DAG.prior b.graph j with | .scan _ => false | _ => true
      | _ => false
    if canRemapGrouping spec && childPrunable then
      match DAG.read st.widths i with
      | some w =>
        let cols := (groupingCols spec).eraseDups.mergeSort (· ≤ ·)
        if !cols.isEmpty && cols.length < w && cols.all (· < w) then
          let nIn : DAG.Node := .project (cols.map .col) i
          let nOut : DAG.Node := .aggregate (remapGrouping cols spec) 0
          let shifted := st.decisions.map fun (off, d) => (off + 2, d)
          let ws1 := pushWidth st.widths nIn
          let ws2 := pushWidth ws1 nOut
          ⟨b.prepend ⟨[nOut, nIn], 0⟩, shifted, ws2⟩
        else keepStep
      | none => keepStep
    else keepStep
  | _ => keepStep

private def pruneJoinGo (origGraph : DAG.Graph) (policy : Policy) :
    Nat → DAG.Graph → PruneState
  | _, [] => ⟨⟨[], id⟩, [], []⟩
  | origIdx, n :: rest =>
    pruneJoinStep origGraph policy origIdx n
      (pruneJoinGo origGraph policy (origIdx + 1) rest)

/-- One bottom-up pass of join-column pruning followed by dense compaction, keeping
    `Policy` offsets and `.hashJoin` left widths synchronized. -/
def pruneJoinColumnsOnce (g : DAG.Graph) (policy : Policy) : DAG.Graph × Policy :=
  let st := pruneJoinGo g policy 0 g
  let g1 := st.rebuild.graph
  let p1 : Policy := { decisions := st.decisions, maxBuildRows := policy.maxBuildRows }
  match (⟨g1, [st.rebuild.translate 0]⟩ : DAG.MultiRoot).compactChecked with
  | some comp =>
    (comp.plan.graph, {
      decisions := p1.decisions.filterMap fun (pos, d) =>
        (comp.mapOffset pos).map (·, d)
      maxBuildRows := p1.maxBuildRows
    })
  | none => (g1, p1)

/-- Bounded fixed-point (default 6 iterations) cascading column pruning through `.inner`
    and `.left` joins down to base scans, preserving physical `Policy` offsets and
    hash-join left widths. -/
def pruneJoinColumns (g : DAG.Graph) (policy : Policy) (fuel : Nat := 6) : DAG.Graph × Policy :=
  match fuel with
  | 0 => (g, policy)
  | n + 1 =>
    let (g', p') := pruneJoinColumnsOnce g policy
    if g' == g then (g', p')
    else pruneJoinColumns g' p' n

end SummonDB.Physical
