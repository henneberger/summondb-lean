import SummonDB.Physical.Join.Keys
import SummonDB.Semantics.CellOrder
import SummonDB.Semantics.Laws.Order
import SummonDB.DAG.MultiRoot
import SummonDB.DAG.References

namespace SummonDB.Physical

/-!
## Scan Filter Pushdown

Splits conjunctive filter predicates into pushable single-column comparisons and
null checks (`ScanFilterSpec`) plus an exact residual predicate, with verified
equivalence against `SummonDB.test` and DAG-level scan filter assignment.
-/

/-- Pushable single-column scan filter operator. -/
inductive ScanFilterOp where
  | eq
  | lt
  | le
  | gt
  | ge
  | isNull
  | isNotNull
  deriving Repr, DecidableEq, Hashable

/-- A single pushable column filter over a base table scan. -/
structure ScanFilterSpec where
  col : Nat
  op : ScanFilterOp
  val : Option Cell
  deriving Repr, DecidableEq, Hashable

/-- Evaluate a `ScanFilterSpec` on a row, matching `SummonDB.test` semantics on `Row.atCol r sf.col`. -/
def evalScanFilter (sf : ScanFilterSpec) (r : Row) : Bool :=
  let x := Row.atCol r sf.col
  match sf.op, sf.val with
  | .eq, some v => Truth.accept (x.sqlEq v)
  | .lt, some v => x.compare? v == some .lt
  | .le, some v => (x.compare? v).any (· != .gt)
  | .gt, some v => x.compare? v == some .gt
  | .ge, some v => (x.compare? v).any (· != .lt)
  | .isNull, _ => x == .null
  | .isNotNull, _ => x != .null
  | _, none => false

private theorem isOrderedScalar_ne_null {v : Cell} (h : v.isOrderedScalar = true) : v ≠ .null := by
  intro hv
  subst hv
  simp [Cell.null, Cell.isOrderedScalar] at h

/-- Recognize a single pushable column comparison or null check against a non-null scalar literal. -/
def extractScanFilterAtom : Pred → Option ScanFilterSpec
  | .eq (.col c) (.lit v) =>
    if v.isOrderedScalar then some ⟨c, .eq, some v⟩ else none
  | .eq (.lit v) (.col c) =>
    if v.isOrderedScalar then some ⟨c, .eq, some v⟩ else none
  | .gt (.col c) (.lit v) =>
    if v.isOrderedScalar then some ⟨c, .gt, some v⟩ else none
  | .gt (.lit v) (.col c) =>
    if v.isOrderedScalar then some ⟨c, .lt, some v⟩ else none
  | .neg (.gt (.col c) (.lit v)) =>
    if v.isOrderedScalar then some ⟨c, .le, some v⟩ else none
  | .neg (.gt (.lit v) (.col c)) =>
    if v.isOrderedScalar then some ⟨c, .ge, some v⟩ else none
  | .isNull (.col c) => some ⟨c, .isNull, none⟩
  | .neg (.isNull (.col c)) => some ⟨c, .isNotNull, none⟩
  | .notDistinct (.col c) (.lit v) =>
    if v == .null then some ⟨c, .isNull, none⟩
    else if v.isOrderedScalar then some ⟨c, .eq, some v⟩
    else none
  | .notDistinct (.lit v) (.col c) =>
    if v == .null then some ⟨c, .isNull, none⟩
    else if v.isOrderedScalar then some ⟨c, .eq, some v⟩
    else none
  | .neg (.notDistinct (.col c) (.lit v)) =>
    if v == .null then some ⟨c, .isNotNull, none⟩ else none
  | .neg (.notDistinct (.lit v) (.col c)) =>
    if v == .null then some ⟨c, .isNotNull, none⟩ else none
  | _ => none

private theorem eval_gt_lit_col (v : Cell) (c : Nat) (r : Row) :
    test (.gt (.lit v) (.col c)) r = ((Row.atCol r c).compare? v == some .lt) := by
  simp only [test, Pred.eval, Expr.eval, Cell.sqlGt, Cell.compare?_swap v (Row.atCol r c)]
  cases (Row.atCol r c).compare? v with
  | none => rfl
  | some o => cases o <;> rfl

private theorem eval_neg_gt_col_lit (c : Nat) (v : Cell) (r : Row) :
    test (.neg (.gt (.col c) (.lit v))) r = ((Row.atCol r c).compare? v).any (· != .gt) := by
  simp only [test, Pred.eval, Expr.eval, Cell.sqlGt, Truth.neg]
  cases (Row.atCol r c).compare? v with
  | none => rfl
  | some o => cases o <;> rfl

private theorem eval_neg_gt_lit_col (v : Cell) (c : Nat) (r : Row) :
    test (.neg (.gt (.lit v) (.col c))) r = ((Row.atCol r c).compare? v).any (· != .lt) := by
  simp only [test, Pred.eval, Expr.eval, Cell.sqlGt, Truth.neg,
    Cell.compare?_swap v (Row.atCol r c)]
  cases (Row.atCol r c).compare? v with
  | none => rfl
  | some o => cases o <;> rfl

private theorem eval_notDistinct_nonNull (x v : Cell) (hv : v ≠ .null) :
    Truth.accept (some (decide (x = v))) = Truth.accept (x.sqlEq v) := by
  simp only [Cell.sqlEq]
  by_cases hx : x = .null
  · subst hx
    simp [Ne.symm hv, Truth.accept]
  · simp [hx, hv, Truth.accept]

theorem extractScanFilterAtom_sound (p : Pred) (sf : ScanFilterSpec)
    (h : extractScanFilterAtom p = some sf) (r : Row) :
    test p r = evalScanFilter sf r := by
  cases p with
  | eq a b =>
    cases a with
    | col c =>
      cases b with
      | lit v =>
        simp only [extractScanFilterAtom] at h
        split at h
        · injection h with hsf; subst hsf; rfl
        · cases h
      | _ => simp [extractScanFilterAtom] at h
    | lit v =>
      cases b with
      | col c =>
        simp only [extractScanFilterAtom] at h
        split at h
        · injection h with hsf; subst hsf
          rw [test_eq_comm]
          rfl
        · cases h
      | _ => simp [extractScanFilterAtom] at h
    | _ => simp [extractScanFilterAtom] at h
  | gt a b =>
    cases a with
    | col c =>
      cases b with
      | lit v =>
        simp only [extractScanFilterAtom] at h
        split at h
        · injection h with hsf; subst hsf
          simp only [test, Pred.eval, Expr.eval, Cell.sqlGt, evalScanFilter]
          cases (Row.atCol r c).compare? v with
          | none => rfl
          | some o => cases o <;> rfl
        · cases h
      | _ => simp [extractScanFilterAtom] at h
    | lit v =>
      cases b with
      | col c =>
        simp only [extractScanFilterAtom] at h
        split at h
        · injection h with hsf; subst hsf
          exact eval_gt_lit_col v c r
        · cases h
      | _ => simp [extractScanFilterAtom] at h
    | _ => simp [extractScanFilterAtom] at h
  | isNull a =>
    cases a with
    | col c =>
      simp only [extractScanFilterAtom, Option.some.injEq] at h
      subst h
      simp only [test, Pred.eval, Expr.eval, Truth.accept, evalScanFilter]
      by_cases hx : Row.atCol r c = .null <;> simp [hx]
    | _ => simp [extractScanFilterAtom] at h
  | notDistinct a b =>
    cases a with
    | col c =>
      cases b with
      | lit v =>
        simp only [extractScanFilterAtom] at h
        split at h
        · rename_i hnull
          have hv : v = .null := eq_of_beq hnull
          subst hv
          injection h with hsf; subst hsf
          simp only [test, Pred.eval, Expr.eval, Truth.accept, evalScanFilter]
          by_cases hx : Row.atCol r c = .null <;> simp [hx]
        · split at h
          · rename_i _ hord
            injection h with hsf; subst hsf
            exact eval_notDistinct_nonNull (Row.atCol r c) v (isOrderedScalar_ne_null hord)
          · cases h
      | _ => simp [extractScanFilterAtom] at h
    | lit v =>
      cases b with
      | col c =>
        simp only [extractScanFilterAtom] at h
        split at h
        · rename_i hnull
          have hv : v = .null := eq_of_beq hnull
          subst hv
          injection h with hsf; subst hsf
          simp only [test, Pred.eval, Expr.eval, Truth.accept, evalScanFilter]
          by_cases hx : Row.atCol r c = .null
          · simp [hx]
          · simp [hx, Ne.symm hx]
        · split at h
          · rename_i _ hord
            injection h with hsf; subst hsf
            have hcomm : test (.notDistinct (.lit v) (.col c)) r =
                test (.notDistinct (.col c) (.lit v)) r := by
              simp [test, Pred.eval, Expr.eval, eq_comm]
            rw [hcomm]
            exact eval_notDistinct_nonNull (Row.atCol r c) v (isOrderedScalar_ne_null hord)
          · cases h
      | _ => simp [extractScanFilterAtom] at h
    | _ => simp [extractScanFilterAtom] at h
  | neg q =>
    cases q with
    | gt a b =>
      cases a with
      | col c =>
        cases b with
        | lit v =>
          simp only [extractScanFilterAtom] at h
          split at h
          · injection h with hsf; subst hsf
            exact eval_neg_gt_col_lit c v r
          · cases h
        | _ => simp [extractScanFilterAtom] at h
      | lit v =>
        cases b with
        | col c =>
          simp only [extractScanFilterAtom] at h
          split at h
          · injection h with hsf; subst hsf
            exact eval_neg_gt_lit_col v c r
          · cases h
        | _ => simp [extractScanFilterAtom] at h
      | _ => simp [extractScanFilterAtom] at h
    | isNull a =>
      cases a with
      | col c =>
        simp only [extractScanFilterAtom, Option.some.injEq] at h
        subst h
        simp only [test, Pred.eval, Expr.eval, Truth.neg, Truth.accept, evalScanFilter]
        by_cases hx : Row.atCol r c = .null <;> simp [hx]
      | _ => simp [extractScanFilterAtom] at h
    | notDistinct a b =>
      cases a with
      | col c =>
        cases b with
        | lit v =>
          simp only [extractScanFilterAtom] at h
          split at h
          · rename_i hnull
            have hv : v = .null := eq_of_beq hnull
            subst hv
            injection h with hsf; subst hsf
            simp only [test, Pred.eval, Expr.eval, Truth.neg, Truth.accept, evalScanFilter]
            by_cases hx : Row.atCol r c = .null <;> simp [hx]
          · cases h
        | _ => simp [extractScanFilterAtom] at h
      | lit v =>
        cases b with
        | col c =>
          simp only [extractScanFilterAtom] at h
          split at h
          · rename_i hnull
            have hv : v = .null := eq_of_beq hnull
            subst hv
            injection h with hsf; subst hsf
            simp only [test, Pred.eval, Expr.eval, Truth.neg, Truth.accept, evalScanFilter]
            by_cases hx : Row.atCol r c = .null
            · simp [hx]
            · simp [hx, Ne.symm hx]
          · cases h
        | _ => simp [extractScanFilterAtom] at h
      | _ => simp [extractScanFilterAtom] at h
    | _ => simp [extractScanFilterAtom] at h
  | _ => simp [extractScanFilterAtom] at h

/-- Split a conjunctive predicate into pushed scan filters satisfying `allow` and residual conjuncts. -/
def splitScanFilterPartsWhere (allow : ScanFilterSpec → Bool) :
    Pred → List ScanFilterSpec × List Pred
  | .and a b =>
    let (sa, ra) := splitScanFilterPartsWhere allow a
    let (sb, rb) := splitScanFilterPartsWhere allow b
    (sa ++ sb, ra ++ rb)
  | .const true => ([], [])
  | p =>
    match extractScanFilterAtom p with
    | some sf => if allow sf then ([sf], []) else ([], [p])
    | none => ([], [p])

/-- Split a predicate into pushable scan filters satisfying `allow` and a residual predicate
    (defaulting to `.const true` when all conjuncts are pushed). -/
def splitScanFilterWhere (allow : ScanFilterSpec → Bool) (p : Pred) :
    List ScanFilterSpec × Pred :=
  let (specs, residuals) := splitScanFilterPartsWhere allow p
  (specs, conjoinPreds residuals)

/-- Split conjunctions (`Pred.and`) into pushable single-column scan filters and a residual `Pred`
    (defaulting to `.const true` if all conjuncts were pushed). -/
def splitScanFilter (p : Pred) : List ScanFilterSpec × Pred :=
  splitScanFilterWhere (fun _ => true) p

/-- Split conjunctions pushing only filters on columns strictly below `width`. -/
def splitScanFilterBelow (width : Nat) (p : Pred) : List ScanFilterSpec × Pred :=
  splitScanFilterWhere (fun sf => decide (sf.col < width)) p

private theorem splitScanFilterPartsWhere_allow (allow : ScanFilterSpec → Bool) (p : Pred) :
    ∀ sf ∈ (splitScanFilterPartsWhere allow p).1, allow sf = true := by
  induction p with
  | and a b iha ihb =>
    intro sf hsf
    simp only [splitScanFilterPartsWhere, List.mem_append] at hsf
    exact hsf.elim (iha sf) (ihb sf)
  | const v =>
    cases v <;> simp [splitScanFilterPartsWhere, extractScanFilterAtom]
  | _ =>
    unfold splitScanFilterPartsWhere
    cases hex : extractScanFilterAtom _ with
    | none => simp
    | some sf =>
      dsimp only
      split
      · rename_i hal
        intro sf' hsf'
        simp only [List.mem_singleton] at hsf'
        exact hsf' ▸ hal
      · simp

private theorem splitScanFilterPartsWhere_sound (allow : ScanFilterSpec → Bool)
    (p : Pred) (r : Row) :
    test p r =
      ((splitScanFilterPartsWhere allow p).1.all (fun sf => evalScanFilter sf r) &&
        test (conjoinPreds (splitScanFilterPartsWhere allow p).2) r) := by
  induction p with
  | and a b iha ihb =>
    simp only [splitScanFilterPartsWhere, test_and, List.all_append, test_conjoinPreds_append]
    rw [iha, ihb]
    cases (splitScanFilterPartsWhere allow a).1.all (fun sf => evalScanFilter sf r) <;>
      cases test (conjoinPreds (splitScanFilterPartsWhere allow a).2) r <;>
      cases (splitScanFilterPartsWhere allow b).1.all (fun sf => evalScanFilter sf r) <;>
      cases test (conjoinPreds (splitScanFilterPartsWhere allow b).2) r <;>
      rfl
  | const v =>
    cases v
    · simp [splitScanFilterPartsWhere, extractScanFilterAtom, conjoinPreds,
        test, Pred.eval, Truth.accept]
    · simp [splitScanFilterPartsWhere, conjoinPreds, test, Pred.eval, Truth.accept]
  | _ =>
    unfold splitScanFilterPartsWhere
    cases hex : extractScanFilterAtom _ with
    | none =>
      simp [conjoinPreds]
    | some sf =>
      dsimp only
      split
      · simp only [List.all_cons, List.all_nil, Bool.and_true, conjoinPreds]
        have htrue : test (.const true) r = true := rfl
        rw [htrue, Bool.and_true]
        exact extractScanFilterAtom_sound _ sf hex r
      · simp [conjoinPreds]

theorem splitScanFilterWhere_allow (allow : ScanFilterSpec → Bool) (p : Pred) :
    ∀ sf ∈ (splitScanFilterWhere allow p).1, allow sf = true :=
  splitScanFilterPartsWhere_allow allow p

theorem splitScanFilterWhere_sound (allow : ScanFilterSpec → Bool) (p : Pred) (r : Row) :
    test p r =
      ((splitScanFilterWhere allow p).1.all (fun sf => evalScanFilter sf r) &&
        test (splitScanFilterWhere allow p).2 r) :=
  splitScanFilterPartsWhere_sound allow p r

/-- Soundness of `splitScanFilter`: evaluating `p` equals evaluating all pushed `ScanFilterSpec`s
    conjoined with the residual predicate. -/
theorem splitScanFilter_sound (p : Pred) (r : Row) :
    test p r =
      ((splitScanFilter p).1.all (fun sf => evalScanFilter sf r) &&
        test (splitScanFilter p).2 r) :=
  splitScanFilterWhere_sound (fun _ => true) p r

theorem splitScanFilterBelow_cols (width : Nat) (p : Pred) :
    ∀ sf ∈ (splitScanFilterBelow width p).1, sf.col < width := by
  intro sf hsf
  exact of_decide_eq_true (splitScanFilterWhere_allow _ p sf hsf)

theorem filter_splitScanFilter (p : Pred) (t : Table) :
    t.filter (test p) =
      (t.filter fun r => (splitScanFilter p).1.all (fun sf => evalScanFilter sf r)).filter
        (test (splitScanFilter p).2) := by
  rw [List.filter_filter]
  apply List.filter_congr
  intro r _
  rw [splitScanFilter_sound p r, Bool.and_comm]

/-! ### Prefix-Projection Commutation and DAG Scan Filter Assignment -/

/-- Whether `es` is a non-empty identity prefix projection `[.col 0, ..., .col (k - 1)]`. -/
def isPrefixProjection (es : List Expr) : Bool :=
  !es.isEmpty && es == (List.range es.length).map Expr.col

private theorem atCol_prefixProject (w : Nat) (r : Row) {c : Nat} (hc : c < w) :
    Row.atCol (project ((List.range w).map Expr.col) r) c = Row.atCol r c := by
  simp only [Row.atCol, project, List.map_map, List.getElem?_map, List.getElem?_range hc]
  rfl

private theorem evalScanFilter_prefixProject (w : Nat) (sf : ScanFilterSpec)
    (hc : sf.col < w) (r : Row) :
    evalScanFilter sf (project ((List.range w).map Expr.col) r) = evalScanFilter sf r := by
  simp only [evalScanFilter, atCol_prefixProject w r hc]

private theorem list_all_congr {α : Type} {f g : α → Bool} :
    ∀ {xs : List α}, (∀ x ∈ xs, f x = g x) → xs.all f = xs.all g
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.all_cons, h x List.mem_cons_self,
      list_all_congr (fun y hy => h y (List.mem_cons_of_mem x hy))]

theorem filter_prefixProject_splitScanFilterBelow (w : Nat) (p : Pred) (t : Table) :
    (t.map (project ((List.range w).map Expr.col))).filter (test p) =
      ((t.filter fun r => (splitScanFilterBelow w p).1.all (fun sf => evalScanFilter sf r)).map
        (project ((List.range w).map Expr.col))).filter
        (test (splitScanFilterBelow w p).2) := by
  have hall : ∀ r, (splitScanFilterBelow w p).1.all
      (fun sf => evalScanFilter sf (project ((List.range w).map Expr.col) r)) =
      (splitScanFilterBelow w p).1.all (fun sf => evalScanFilter sf r) := by
    intro r
    apply list_all_congr
    intro sf hsf
    exact evalScanFilter_prefixProject w sf (splitScanFilterBelow_cols w p sf hsf) r
  have hcomm :
      (t.filter fun r => (splitScanFilterBelow w p).1.all (fun sf => evalScanFilter sf r)).map
        (project ((List.range w).map Expr.col)) =
      (t.map (project ((List.range w).map Expr.col))).filter
        (fun r' => (splitScanFilterBelow w p).1.all (fun sf => evalScanFilter sf r')) := by
    rw [List.filter_map]
    congr 1
    apply List.filter_congr
    intro r _
    exact (hall r).symm
  rw [hcomm, List.filter_filter]
  apply List.filter_congr
  intro r' _
  rw [splitScanFilterBelow, splitScanFilterWhere_sound _ p r', Bool.and_comm]

/-- A pushdown assignment from a `.filter` node to its underlying `.scan` node. -/
structure ScanFilterAssignment where
  filterOffset : Nat
  scanOffset : Nat
  pushed : List ScanFilterSpec
  residual : Pred
  projWidth : Option Nat := none
  deriving Repr, DecidableEq, Hashable

/-- Identify for each `.filter p child` node in `g` whose immediate child is an exclusively
    referenced `.scan name` (or exclusive scan-prefix `.project` over `.scan name`) the
    `(scanOffset, pushed, residual)` filters that can be pushed down to the scan. -/
def scanFiltersInGraph (g : DAG.Graph) (roots : List Nat) : List ScanFilterAssignment :=
  g.zipIdx.filterMap fun (node, i) =>
    match node with
    | .filter p child =>
      let j := i + 1 + child
      match g[j]? with
      | some (.scan _) =>
        if DAG.refCount g roots j == 1 then
          let (pushed, residual) := splitScanFilter p
          if !pushed.isEmpty then
            some { filterOffset := i, scanOffset := j, pushed, residual, projWidth := none }
          else none
        else none
      | some (.project es pchild) =>
        if isPrefixProjection es then
          let s := j + 1 + pchild
          match g[s]? with
          | some (.scan _) =>
            if DAG.refCount g roots j == 1 && DAG.refCount g roots s == 1 then
              let (pushed, residual) := splitScanFilterBelow es.length p
              if !pushed.isEmpty then
                some { filterOffset := i, scanOffset := s, pushed, residual,
                       projWidth := some es.length }
              else none
            else none
          | _ => none
        else none
      | _ => none
    | _ => none

/-- Identify pushable scan filters across a `DAG.MultiRoot` plan. -/
def scanFilters (plan : DAG.MultiRoot) : List ScanFilterAssignment :=
  scanFiltersInGraph plan.graph plan.roots

private theorem read_tables_of_getElem? (db : DB) (g : DAG.Graph) (k : Nat) (n : DAG.Node)
    (h : g[k]? = some n) :
    DAG.read (DAG.tables db g) k =
      n.exec db (fun c => DAG.read (DAG.tables db g) (k + 1 + c)) := by
  induction g generalizing k with
  | nil => simp at h
  | cons m g ih =>
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp only [DAG.tables_cons, DAG.read, List.getElem?_cons_zero, Option.getD_some]
      congr 1
      funext c
      simp [DAG.read, Nat.add_comm]
    | succ k =>
      simp only [List.getElem?_cons_succ] at h
      rw [DAG.tables_cons, DAG.read_cons, ih k h]
      congr 1
      funext c
      have heq : k + 1 + 1 + c = (k + 1 + c) + 1 := by omega
      rw [heq, DAG.read_cons]

private theorem mem_zipIdx_zero_getElem? {α : Type} (xs : List α) {x : α} {i : Nat}
    (h : (x, i) ∈ xs.zipIdx) : xs[i]? = some x := by
  have hgo : ∀ (ys : List α) (k : Nat), (x, i) ∈ ys.zipIdx k → k ≤ i ∧ ys[i - k]? = some x := by
    intro ys
    induction ys with
    | nil => intro k hk; cases hk
    | cons y ys ih =>
      intro k hk
      simp only [List.zipIdx_cons, List.mem_cons] at hk
      rcases hk with ⟨rfl, rfl⟩ | htl
      · exact ⟨Nat.le_refl _, by simp⟩
      · obtain ⟨hle, hget⟩ := ih (k + 1) htl
        refine ⟨Nat.le_of_succ_le hle, ?_⟩
        have hsub : i - k = (i - (k + 1)) + 1 := by omega
        rw [hsub]
        exact hget
  simpa using (hgo xs 0 h).2

/-- End-to-end semantic soundness of `scanFilters`: every emitted `ScanFilterAssignment`
    preserves exact output rows when `pushed` is evaluated at the base scan and `residual`
    is evaluated above the scan (or prefix projection). -/
theorem scanFilters_sound (db : DB) (plan : DAG.MultiRoot) (a : ScanFilterAssignment)
    (ha : a ∈ scanFilters plan) :
    ∃ name,
      plan.graph[a.scanOffset]? = some (.scan name) ∧
      match a.projWidth with
      | none =>
        DAG.read (DAG.tables db plan.graph) a.filterOffset =
          ((db name).filter fun r => a.pushed.all (fun sf => evalScanFilter sf r)).filter
            (test a.residual)
      | some w =>
        DAG.read (DAG.tables db plan.graph) a.filterOffset =
          (((db name).filter fun r => a.pushed.all (fun sf => evalScanFilter sf r)).map
            (project ((List.range w).map Expr.col))).filter
            (test a.residual) := by
  unfold scanFilters scanFiltersInGraph at ha
  rw [List.mem_filterMap] at ha
  rcases ha with ⟨⟨node, i⟩, hmem, hres⟩
  have hnode : plan.graph[i]? = some node := mem_zipIdx_zero_getElem? plan.graph hmem
  cases node with
  | filter p child =>
    dsimp only at hres
    cases hchild : plan.graph[i + 1 + child]? with
    | none => simp [hchild] at hres
    | some cn =>
      rw [hchild] at hres
      cases cn with
      | scan name =>
        dsimp only at hres
        split at hres
        · split at hres
          · injection hres with haeq
            subst haeq
            refine ⟨name, hchild, ?_⟩
            dsimp only
            rw [read_tables_of_getElem? db plan.graph i _ hnode]
            simp only [DAG.Node.exec]
            rw [read_tables_of_getElem? db plan.graph (i + 1 + child) _ hchild]
            simp only [DAG.Node.exec]
            exact filter_splitScanFilter p (db name)
          · cases hres
        · cases hres
      | project es pchild =>
        dsimp only at hres
        split at hres
        · rename_i hpref
          cases hscan : plan.graph[i + 1 + child + 1 + pchild]? with
          | none => simp [hscan] at hres
          | some sn =>
            rw [hscan] at hres
            cases sn with
            | scan name =>
              dsimp only at hres
              split at hres
              · split at hres
                · injection hres with haeq
                  subst haeq
                  refine ⟨name, hscan, ?_⟩
                  dsimp only
                  have hes : es = (List.range es.length).map Expr.col := by
                    simp only [isPrefixProjection, Bool.and_eq_true, beq_iff_eq] at hpref
                    exact hpref.2
                  rw [read_tables_of_getElem? db plan.graph i _ hnode]
                  simp only [DAG.Node.exec]
                  rw [read_tables_of_getElem? db plan.graph (i + 1 + child) _ hchild]
                  simp only [DAG.Node.exec]
                  rw [read_tables_of_getElem? db plan.graph (i + 1 + child + 1 + pchild) _ hscan]
                  simp only [DAG.Node.exec]
                  have hproj : project es = project ((List.range es.length).map Expr.col) :=
                    congrArg project hes
                  rw [hproj]
                  exact filter_prefixProject_splitScanFilterBelow es.length p (db name)
                · cases hres
              · cases hres
            | _ => simp at hres
        · cases hres
      | _ => simp at hres
  | _ => simp at hres

/-- Identify pushable scan filters for `.calc p es child` nodes over a direct `.scan` or
    prefix-projected `.scan`. -/
def calcScanFiltersInGraph (g : DAG.Graph) (roots : List Nat) :
    List (ScanFilterAssignment × List Expr) :=
  g.zipIdx.filterMap fun (node, i) =>
    match node with
    | .calc p es child =>
      let j := i + 1 + child
      match g[j]? with
      | some (.scan _) =>
        if DAG.refCount g roots j == 1 then
          let (pushed, residual) := splitScanFilter p
          if !pushed.isEmpty then
            some ({ filterOffset := i, scanOffset := j, pushed, residual, projWidth := none }, es)
          else none
        else none
      | some (.project pes pchild) =>
        if isPrefixProjection pes then
          let s := j + 1 + pchild
          match g[s]? with
          | some (.scan _) =>
            if DAG.refCount g roots j == 1 && DAG.refCount g roots s == 1 then
              let (pushed, residual) := splitScanFilterBelow pes.length p
              if !pushed.isEmpty then
                some ({ filterOffset := i, scanOffset := s, pushed, residual,
                        projWidth := some pes.length }, es)
              else none
            else none
          | _ => none
        else none
      | _ => none
    | _ => none

/-- Identify pushable scan filters for `.calc` nodes across a `DAG.MultiRoot` plan. -/
def calcScanFilters (plan : DAG.MultiRoot) : List (ScanFilterAssignment × List Expr) :=
  calcScanFiltersInGraph plan.graph plan.roots

/-- End-to-end semantic soundness of `calcScanFilters`: pushing `a.pushed` to the base scan
    and evaluating `a.residual` + `project es` above it preserves exact output rows. -/
theorem calcScanFilters_sound (db : DB) (plan : DAG.MultiRoot)
    (a : ScanFilterAssignment) (es : List Expr) (ha : (a, es) ∈ calcScanFilters plan) :
    ∃ name,
      plan.graph[a.scanOffset]? = some (.scan name) ∧
      match a.projWidth with
      | none =>
        DAG.read (DAG.tables db plan.graph) a.filterOffset =
          (((db name).filter fun r => a.pushed.all (fun sf => evalScanFilter sf r)).filter
            (test a.residual)).map (project es)
      | some w =>
        DAG.read (DAG.tables db plan.graph) a.filterOffset =
          ((((db name).filter fun r => a.pushed.all (fun sf => evalScanFilter sf r)).map
            (project ((List.range w).map Expr.col))).filter
            (test a.residual)).map (project es) := by
  unfold calcScanFilters calcScanFiltersInGraph at ha
  rw [List.mem_filterMap] at ha
  rcases ha with ⟨⟨node, i⟩, hmem, hres⟩
  have hnode : plan.graph[i]? = some node := mem_zipIdx_zero_getElem? plan.graph hmem
  cases node with
  | «calc» p es' child =>
    dsimp only at hres
    cases hchild : plan.graph[i + 1 + child]? with
    | none => simp [hchild] at hres
    | some cn =>
      rw [hchild] at hres
      cases cn with
      | scan name =>
        dsimp only at hres
        split at hres
        · split at hres
          · injection hres with hpair
            injection hpair with haeq heseq
            subst haeq; subst heseq
            refine ⟨name, hchild, ?_⟩
            dsimp only
            rw [read_tables_of_getElem? db plan.graph i _ hnode]
            simp only [DAG.Node.exec]
            rw [read_tables_of_getElem? db plan.graph (i + 1 + child) _ hchild]
            simp only [DAG.Node.exec]
            exact congrArg (List.map (project es')) (filter_splitScanFilter p (db name))
          · cases hres
        · cases hres
      | project pes pchild =>
        dsimp only at hres
        split at hres
        · rename_i hpref
          cases hscan : plan.graph[i + 1 + child + 1 + pchild]? with
          | none => simp [hscan] at hres
          | some sn =>
            rw [hscan] at hres
            cases sn with
            | scan name =>
              dsimp only at hres
              split at hres
              · split at hres
                · injection hres with hpair
                  injection hpair with haeq heseq
                  subst haeq; subst heseq
                  refine ⟨name, hscan, ?_⟩
                  dsimp only
                  have hpes : pes = (List.range pes.length).map Expr.col := by
                    simp only [isPrefixProjection, Bool.and_eq_true, beq_iff_eq] at hpref
                    exact hpref.2
                  rw [read_tables_of_getElem? db plan.graph i _ hnode]
                  simp only [DAG.Node.exec]
                  rw [read_tables_of_getElem? db plan.graph (i + 1 + child) _ hchild]
                  simp only [DAG.Node.exec]
                  rw [read_tables_of_getElem? db plan.graph (i + 1 + child + 1 + pchild) _ hscan]
                  simp only [DAG.Node.exec]
                  have hproj : project pes = project ((List.range pes.length).map Expr.col) :=
                    congrArg project hpes
                  rw [hproj]
                  exact congrArg (List.map (project es'))
                    (filter_prefixProject_splitScanFilterBelow pes.length p (db name))
                · cases hres
              · cases hres
            | _ => simp at hres
        · cases hres
      | _ => simp at hres
  | _ => simp at hres

end SummonDB.Physical
