import SummonDB.Rewrite.Expansion
import SummonDB.Rewrite.Registry.Core
import SummonDB.Rules.Predicate.Remap
import SummonDB.Rules.Join.Existence
import SummonDB.Metadata.Width

namespace SummonDB.DAG

/-!
# Verified Frozen Dimension / Small Reference Table Specialization

Ported from `CypherLean.Optimize.FrozenDimension` and `FrozenLookup` to `SummonDB`'s DAG IR:

1. **Snapshot-bound table metadata (`FrozenTable`, `FrozenCatalog`)**:
   - Schema, exact rows, lookup key column index, and optional snapshot tag.
   - Computable validity check (`FrozenTable.isValid`): key column in bounds, every row
     accepted by schema (hence uniform width), non-null keys, and unique keys.
   - Semantic binding: `FrozenCatalog.Matches cat db := ∀ ft ∈ cat, db ft.name = ft.rows`.
2. **Snapshot-bound scan expansion (`frozenScanApply` / `frozenScanGraph`)**:
   - Expands `.scan name` into `.values ft.schema ft.rows` under `Matches cat db`.
3. **Lookup-key extraction (`matchKeyEq` / `extractKeyEq`)**:
   - Extracts `leftKey = .col (wl + keyCol)` (either orientation) plus residual conjuncts
     from an inner join predicate.
4. **Inner-join-to-filter / IN-list specialization**:
   - `keyMembershipPred`: disjunctive equality filter (works for any `Cell` type).
   - `keyInArrayPred`: `Builtin.inArray` filter (for non-null scalar `Atom` keys).
   - Exact order-preserving reduction when no right-hand columns are projected and residual
     depends only on right-hand columns (evaluated directly on the frozen snapshot).
5. **Guarded-CASE projection specialization**:
   - `lookupColExpr`: `Builtin.lookup` expression replacing a projected right-hand column.
   - `guardedCaseExpr`: grouped `Builtin.choose` / `Builtin.equals` / `Builtin.boolOr`
     CASE chain with most-common fallback (collapses to a literal constant when uniform).
   - Exact order-preserving specialization of `.project es (.join .inner p i child)`.
6. **Snapshot-bound join specialization (`frozenJoinSpecializeGraph`)** and
   **unconditional `values` specialization rule (`valuesJoinSpecializeRule`)**.

Zero `sorry`, zero `native_decide`.
-/

/-! ## 1. Snapshot-bound frozen dimension metadata -/

structure FrozenTable where
  name : String
  schema : Schema
  rows : Table
  keyCol : Nat
  snapshot : Option Cell := none
  deriving Repr, DecidableEq

/-- Computable snapshot validity check: key column in bounds, all rows conform to schema,
all key cells are non-null, and keys are unique (duplicate-free). -/
def FrozenTable.isValid (ft : FrozenTable) : Bool :=
  decide (ft.keyCol < ft.schema.length) &&
  ft.rows.all ft.schema.accepts &&
  ft.rows.all (fun r => Row.atCol r ft.keyCol != .null) &&
  decide ((ft.rows.map (fun r => Row.atCol r ft.keyCol)).Nodup)

abbrev FrozenCatalog := List FrozenTable

/-- Exact snapshot binding: every frozen table matches the runtime database verbatim. -/
def FrozenCatalog.Matches (cat : FrozenCatalog) (db : DB) : Prop :=
  ∀ ft ∈ cat, db ft.name = ft.rows

/-- Lookup a validated frozen table by name (optionally bounded by `maxRows`). -/
def FrozenCatalog.lookup (cat : FrozenCatalog) (name : String) (maxRows : Nat := 64) :
    Option FrozenTable :=
  cat.find? fun ft => ft.name == name && ft.isValid && decide (ft.rows.length ≤ maxRows)

theorem FrozenTable.valid_key_inBounds {ft : FrozenTable} (hv : ft.isValid = true) :
    ft.keyCol < ft.schema.length := by
  unfold FrozenTable.isValid at hv
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
  exact hv.1.1.1

theorem FrozenTable.valid_accepts {ft : FrozenTable} (hv : ft.isValid = true)
    {r : Row} (hr : r ∈ ft.rows) : ft.schema.accepts r = true := by
  unfold FrozenTable.isValid at hv
  simp only [Bool.and_eq_true, List.all_eq_true] at hv
  exact hv.1.1.2 r hr

theorem FrozenTable.valid_row_length {ft : FrozenTable} (hv : ft.isValid = true)
    {r : Row} (hr : r ∈ ft.rows) : r.length = ft.schema.length := by
  have ha := ft.valid_accepts hv hr
  unfold Schema.accepts at ha
  simp only [Bool.and_eq_true, beq_iff_eq] at ha
  exact ha.1.symm

theorem FrozenTable.valid_col_type {ft : FrozenTable} (hv : ft.isValid = true)
    {r : Row} (hr : r ∈ ft.rows) {c : Nat} (hc : c < ft.schema.length) :
    (ft.schema[c]'hc).accepts (Row.atCol r c) = true := by
  have ha := ft.valid_accepts hv hr
  unfold Schema.accepts at ha
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at ha
  have hlen : r.length = ft.schema.length := ha.1.symm
  have hc_r : c < r.length := by omega
  have hmem : (ft.schema[c]'hc, r[c]'hc_r) ∈ ft.schema.zip r := by
    refine List.mem_iff_getElem.mpr ⟨c, ?_, ?_⟩
    · simp [List.length_zip, hlen]; omega
    · simp
  have hres := ha.2 _ hmem
  simpa [Row.atCol, List.getElem?_eq_getElem hc_r] using hres

theorem FrozenTable.valid_key_nonNull {ft : FrozenTable} (hv : ft.isValid = true)
    {r : Row} (hr : r ∈ ft.rows) : Row.atCol r ft.keyCol ≠ .null := by
  unfold FrozenTable.isValid at hv
  simp only [Bool.and_eq_true, List.all_eq_true, bne_iff_ne] at hv
  exact hv.1.2 r hr

theorem FrozenTable.valid_keys_nodup {ft : FrozenTable} (hv : ft.isValid = true) :
    (ft.rows.map (fun r => Row.atCol r ft.keyCol)).Nodup := by
  unfold FrozenTable.isValid at hv
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
  exact hv.2

theorem FrozenCatalog.lookup_spec {cat : FrozenCatalog} {name : String} {maxRows : Nat}
    {ft : FrozenTable} (h : cat.lookup name maxRows = some ft) :
    ft ∈ cat ∧ ft.name = name ∧ ft.isValid = true ∧ ft.rows.length ≤ maxRows := by
  unfold FrozenCatalog.lookup at h
  have hmem := List.mem_of_find?_eq_some h
  have hpred := List.find?_some h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hpred
  exact ⟨hmem, hpred.1.1, hpred.1.2, hpred.2⟩

/-! ## 2. Snapshot-bound scan expansion (`scan` → `values`) -/

/-- Expand a scan of a frozen table into an inline `values` node. -/
def frozenScanApply (cat : FrozenCatalog) (maxRows : Nat := 64) (n : Node) : Node :=
  match n with
  | .scan name =>
    match cat.lookup name maxRows with
    | some ft => .values ft.schema ft.rows
    | none => n
  | n => n

theorem frozenScanApply_sound {cat : FrozenCatalog} {db : DB} (hm : cat.Matches db)
    (maxRows : Nat := 64) (get : Nat → Table) (n : Node) :
    (frozenScanApply cat maxRows n).exec db get = n.exec db get := by
  cases n with
  | scan name =>
    dsimp only [frozenScanApply]
    cases hl : cat.lookup name maxRows with
    | none => rfl
    | some ft =>
      obtain ⟨hmem, hname, _, _⟩ := FrozenCatalog.lookup_spec hl
      simp only [Node.exec]
      rw [← hname, hm ft hmem]
  | _ => rfl

/-- Apply `frozenScanApply` across an entire DAG. -/
def frozenScanGraph (cat : FrozenCatalog) (maxRows : Nat := 64) : Graph → Graph
  | [] => []
  | n :: g => frozenScanApply cat maxRows n :: frozenScanGraph cat maxRows g

theorem frozenScanGraph_correct {cat : FrozenCatalog} {db : DB} (hm : cat.Matches db)
    (maxRows : Nat := 64) (g : Graph) :
    tables db (frozenScanGraph cat maxRows g) = tables db g := by
  induction g with
  | nil => rfl
  | cons n g ih =>
    simp only [frozenScanGraph, tables_cons, ih]
    exact congrArg (· :: tables db g) (frozenScanApply_sound hm maxRows (read (tables db g)) n)

theorem frozenScanGraph_eval {cat : FrozenCatalog} {db : DB} (hm : cat.Matches db)
    (maxRows : Nat := 64) (g : Graph) :
    eval db (frozenScanGraph cat maxRows g) = eval db g := by
  unfold eval
  rw [frozenScanGraph_correct hm maxRows g]

/-! ## 3. Lookup-key extraction from join predicates -/

private def conjoinPred : Pred → Pred → Pred
  | .const true, q => q
  | p, .const true => p
  | p, q => .and p q

private theorem test_conjoinPred (p q : Pred) (r : Row) :
    test (conjoinPred p q) r = (test p r && test q r) := by
  unfold conjoinPred
  split
  · simp [test, Pred.eval, Truth.accept]
  · simp [test, Pred.eval, Truth.accept]
  · exact test_and _ _ r

/-- Check if `p` is an equality between a left-side expression (`< wl`) and right key `wl + keyCol`. -/
def matchKeyEq (wl keyCol : Nat) : Pred → Option Expr
  | .eq (.col lk) (.col rk) =>
    if rk == wl + keyCol && decide (lk < wl) then some (.col lk)
    else if lk == wl + keyCol && decide (rk < wl) then some (.col rk)
    else none
  | .eq lhs (.col rk) =>
    if rk == wl + keyCol && exprColsBelow wl lhs then some lhs else none
  | .eq (.col lk) rhs =>
    if lk == wl + keyCol && exprColsBelow wl rhs then some rhs else none
  | _ => none

/-- Extract a single lookup-key equality `leftKey = .col (wl + keyCol)` plus the remaining
conjuncts from a join predicate `p`. -/
def extractKeyEq (wl keyCol : Nat) : Pred → Option (Expr × Pred)
  | .and p q =>
    match extractKeyEq wl keyCol p with
    | some (k, rest) => some (k, conjoinPred rest q)
    | none =>
      match extractKeyEq wl keyCol q with
      | some (k, rest) => some (k, conjoinPred p rest)
      | none => none
  | p => (matchKeyEq wl keyCol p).map (·, .const true)

private theorem eq_col_right_test (a b : Row) (wl keyCol : Nat) (keyExpr : Expr)
    (ha : a.length = wl) (hb : Row.atCol b keyCol ≠ .null) (hk : exprColsBelow wl keyExpr = true) :
    test (.eq keyExpr (.col (wl + keyCol))) (a ++ b) = decide (keyExpr.eval a = Row.atCol b keyCol) := by
  have hcol : (Expr.col (wl + keyCol)).eval (a ++ b) = Row.atCol b keyCol := by
    simp [Expr.eval, Row.atCol, List.getElem?_append_right (by omega : a.length ≤ wl + keyCol), ha]
  have hlhs : keyExpr.eval (a ++ b) = keyExpr.eval a :=
    expr_eval_append_left a b keyExpr (ha ▸ hk)
  simp only [test, Pred.eval, Cell.sqlEq, hcol, hlhs]
  by_cases hke : keyExpr.eval a = .null
  · simp [hke, hb.symm]
  · simp [hke, hb, Truth.accept]

private theorem eq_col_left_test (a b : Row) (wl keyCol : Nat) (keyExpr : Expr)
    (ha : a.length = wl) (hb : Row.atCol b keyCol ≠ .null) (hk : exprColsBelow wl keyExpr = true) :
    test (.eq (.col (wl + keyCol)) keyExpr) (a ++ b) = decide (keyExpr.eval a = Row.atCol b keyCol) := by
  have hcol : (Expr.col (wl + keyCol)).eval (a ++ b) = Row.atCol b keyCol := by
    simp [Expr.eval, Row.atCol, List.getElem?_append_right (by omega : a.length ≤ wl + keyCol), ha]
  have hrhs : keyExpr.eval (a ++ b) = keyExpr.eval a :=
    expr_eval_append_left a b keyExpr (ha ▸ hk)
  simp only [test, Pred.eval, Cell.sqlEq, hcol, hrhs]
  by_cases hke : keyExpr.eval a = .null
  · simp [hke, hb.symm]
  · simp [hke, hb, Truth.accept, eq_comm]

theorem matchKeyEq_sound {wl keyCol : Nat} {p : Pred} {keyExpr : Expr}
    (h : matchKeyEq wl keyCol p = some keyExpr) :
    exprColsBelow wl keyExpr = true ∧
    ∀ (a b : Row), a.length = wl → Row.atCol b keyCol ≠ .null →
      test p (a ++ b) = decide (keyExpr.eval a = Row.atCol b keyCol) := by
  cases p with
  | eq lhs rhs =>
    cases lhs <;> cases rhs <;> simp only [matchKeyEq] at h
    all_goals try cases h
    case col.col lk rk =>
      split at h
      · next hc =>
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
        obtain ⟨hrk, hlt⟩ := hc
        simp only [Option.some.injEq] at h
        subst h; subst hrk
        have hkb : exprColsBelow wl (.col lk) = true := by simp [exprColsBelow, hlt]
        exact ⟨hkb, fun a b ha hb => eq_col_right_test a b wl keyCol _ ha hb hkb⟩
      · split at h
        · next hc =>
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
          obtain ⟨hlk, hlt⟩ := hc
          simp only [Option.some.injEq] at h
          subst h; subst hlk
          have hkb : exprColsBelow wl (.col rk) = true := by simp [exprColsBelow, hlt]
          exact ⟨hkb, fun a b ha hb => eq_col_left_test a b wl keyCol _ ha hb hkb⟩
        · cases h
    case abs.col | lit.col | add.col | mul.col | call.col =>
      split at h
      · next hc =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨hrk, hkb⟩ := hc
        simp only [Option.some.injEq] at h
        subst h; subst hrk
        exact ⟨hkb, fun a b ha hb => eq_col_right_test a b wl keyCol _ ha hb hkb⟩
      · cases h
    case col.abs | col.lit | col.add | col.mul | col.call =>
      split at h
      · next hc =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨hlk, hkb⟩ := hc
        simp only [Option.some.injEq] at h
        subst h; subst hlk
        exact ⟨hkb, fun a b ha hb => eq_col_left_test a b wl keyCol _ ha hb hkb⟩
      · cases h
  | _ => cases h

theorem extractKeyEq_sound {wl keyCol : Nat} {p residual : Pred} {keyExpr : Expr}
    (h : extractKeyEq wl keyCol p = some (keyExpr, residual)) :
    exprColsBelow wl keyExpr = true ∧
    ∀ (a b : Row), a.length = wl → Row.atCol b keyCol ≠ .null →
      test p (a ++ b) = (decide (keyExpr.eval a = Row.atCol b keyCol) && test residual (a ++ b)) := by
  induction p generalizing residual with
  | and p q ihp ihq =>
    unfold extractKeyEq at h
    cases hp : extractKeyEq wl keyCol p with
    | some kr =>
      rw [hp] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨hk, hs⟩ := ihp hp
      refine ⟨hk, fun a b ha hb => ?_⟩
      rw [test_and, hs a b ha hb, test_conjoinPred, Bool.and_assoc]
    | none =>
      rw [hp] at h
      cases hq : extractKeyEq wl keyCol q with
      | none => rw [hq] at h; cases h
      | some kr =>
        rw [hq] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hk, hs⟩ := ihq hq
        refine ⟨hk, fun a b ha hb => ?_⟩
        rw [test_and, hs a b ha hb, test_conjoinPred, Bool.and_left_comm]
  | eq lhs rhs =>
    simp only [extractKeyEq] at h
    cases hm : matchKeyEq wl keyCol (.eq lhs rhs) with
    | none => simp [hm] at h
    | some ke =>
      simp [hm] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨hk, hs⟩ := matchKeyEq_sound hm
      refine ⟨hk, fun a b ha hb => ?_⟩
      have h := hs a b ha hb
      simp only [test, Pred.eval, Truth.accept] at h ⊢
      rw [h]; simp
  | const _ | unknown | isNull _ | notDistinct _ _ | gt _ _ | or _ _ | neg _ =>
    simp [extractKeyEq, matchKeyEq] at h

/-! ## 4. Key-membership filter builders (OR-chain and `Builtin.inArray`) -/

/-- Disjunctive equality filter `key = k₁ ∨ key = k₂ ∨ ...` (works for any `Cell` type). -/
def keyMembershipPred (keyExpr : Expr) : List Cell → Pred
  | [] => .const false
  | [k] => .eq keyExpr (.lit k)
  | k :: ks => .or (.eq keyExpr (.lit k)) (keyMembershipPred keyExpr ks)

private theorem test_or (p q : Pred) (r : Row) :
    test (.or p q) r = (test p r || test q r) := by
  simp only [test, Pred.eval]
  cases p.eval r <;> cases q.eval r <;> simp [Truth.or, Truth.accept]
  · rename_i b; cases b <;> rfl
  · rename_i b; cases b <;> rfl
  · rename_i b₁ b₂; cases b₁ <;> cases b₂ <;> rfl

theorem test_keyMembershipPred (keyExpr : Expr) (keys : List Cell) (r : Row)
    (hnn : ∀ k ∈ keys, k ≠ .null) :
    test (keyMembershipPred keyExpr keys) r = keys.contains (keyExpr.eval r) := by
  induction keys with
  | nil => simp [keyMembershipPred, test, Pred.eval, Truth.accept]
  | cons k ks ih =>
    have hk : k ≠ .null := hnn k (List.mem_cons_self ..)
    have hks : ∀ x ∈ ks, x ≠ .null := fun x hx => hnn x (List.mem_cons_of_mem k hx)
    have heq : test (.eq keyExpr (.lit k)) r = (keyExpr.eval r == k) := by
      simp only [test, Pred.eval, Expr.eval, Cell.sqlEq, hk, or_false]
      by_cases hn : keyExpr.eval r = .null
      · simp [hn, hk.symm]
      · simp only [hn, ↓reduceIte, Truth.accept, Option.getD_some]
        cases h1 : keyExpr.eval r == k <;> simp_all [beq_iff_eq]
    cases ks with
    | nil =>
      simp only [keyMembershipPred, heq, List.contains_cons, List.contains_nil, Bool.or_false]
    | cons k2 rest =>
      simp only [keyMembershipPred, test_or, heq, ih hks, List.contains_cons]

/-- Extract non-null scalar `Atom`s from a key list, failing closed if any key is non-scalar
or `.null`. -/
def extractScalarKeys : List Cell → Option (List Atom)
  | [] => some []
  | .scalar a :: rest =>
    if a == .null then none
    else (extractScalarKeys rest).map (a :: ·)
  | _ :: _ => none

theorem extractScalarKeys_spec {keys : List Cell} {atoms : List Atom}
    (h : extractScalarKeys keys = some atoms) :
    keys = atoms.map Cell.scalar ∧ .null ∉ atoms := by
  induction keys generalizing atoms with
  | nil =>
    simp [extractScalarKeys] at h; subst h; simp
  | cons k rest ih =>
    cases k with
    | scalar a =>
      simp only [extractScalarKeys] at h
      split at h
      · cases h
      · next ha =>
        cases hr : extractScalarKeys rest with
        | none => simp [hr] at h
        | some as =>
          simp [hr] at h; subst h
          obtain ⟨heq, hnot⟩ := ih hr
          refine ⟨by simp [heq], ?_⟩
          intro hmem
          rcases List.mem_cons.mp hmem with h0 | h1
          · exact ha (beq_iff_eq.mpr h0.symm)
          · exact hnot h1
    | _ => simp [extractScalarKeys] at h

/-- PostgreSQL-style `key IN ARRAY[...]` predicate using `Builtin.inArray`. -/
def keyInArrayPred (keyExpr : Expr) (atoms : List Atom) : Pred :=
  .eq (.call .inArray keyExpr (.lit (.array atoms))) (.lit (.scalar (.bool true)))

theorem test_keyInArrayPred (keyExpr : Expr) (atoms : List Atom) (r : Row)
    (hnn : .null ∉ atoms) :
    test (keyInArrayPred keyExpr atoms) r = (atoms.map Cell.scalar).contains (keyExpr.eval r) := by
  have hcheck : ∀ x : Cell, DataType.checked (.scalar .boolean) (Builtin.raw .inArray x (.array atoms)) =
      Builtin.raw .inArray x (.array atoms) := by
    intro x
    unfold DataType.checked Builtin.raw
    cases x with
    | scalar v =>
      dsimp only
      split
      · rfl
      · split
        · rfl
        · split
          · rfl
          · split <;> rfl
    | _ => rfl
  simp only [keyInArrayPred, test, Pred.eval, Expr.eval, Builtin.eval, Builtin.result, hcheck,
    Cell.sqlEq]
  cases hv : keyExpr.eval r with
  | scalar v =>
    unfold Builtin.raw
    dsimp only
    cases hatoms : atoms with
    | nil => simp [Truth.accept]; rfl
    | cons a as =>
      have hne_nil : (a :: as).isEmpty = false := rfl
      simp only [hne_nil, Bool.false_eq_true, ↓reduceIte]
      by_cases hvn : v = .null
      · subst hvn
        have hnot : (Cell.scalar .null) ∉ (a :: as).map Cell.scalar := by
          intro hmem
          rcases List.mem_map.mp hmem with ⟨x, hx, heq⟩
          cases heq
          exact hnn (hatoms ▸ hx)
        simp only [↓reduceIte, Cell.null, Truth.accept, Option.getD_none]
        exact (Bool.eq_false_iff.mpr fun hc => hnot (List.contains_iff_mem.mp hc)).symm
      · simp only [hvn, ↓reduceIte]
        have hnot_null : (a :: as).contains .null = false := by
          apply Bool.eq_false_iff.mpr
          intro hc
          exact hnn (hatoms ▸ List.contains_iff_mem.mp hc)
        by_cases hmem : (a :: as).contains v = true
        · have hsm : ((a :: as).map Cell.scalar).contains (.scalar v) = true :=
            List.contains_iff_mem.mpr (List.mem_map_of_mem (List.contains_iff_mem.mp hmem))
          simp only [hmem, ↓reduceIte, hsm, Truth.accept, Option.getD_some]
          rfl
        · have hmem_f : (a :: as).contains v = false := by
            cases hc : (a :: as).contains v <;> simp_all
          have hsm_f : ((a :: as).map Cell.scalar).contains (.scalar v) = false := by
            apply Bool.eq_false_iff.mpr
            intro hc
            rcases List.mem_map.mp (List.contains_iff_mem.mp hc) with ⟨x, hx, heq⟩
            cases heq
            exact hmem (List.contains_iff_mem.mpr hx)
          simp only [hmem_f, Bool.false_eq_true, ↓reduceIte, hnot_null, hsm_f, Truth.accept,
            Option.getD_some]
          rfl
  | array _ | record _ | map _ =>
    simp [Builtin.raw, Truth.accept]

/-- Choose the compact `IN ARRAY` predicate when all keys are non-null scalars, else the
universal OR-of-equalities filter. -/
def keyFilterPred (keyExpr : Expr) (keys : List Cell) : Pred :=
  match extractScalarKeys keys with
  | some atoms => keyInArrayPred keyExpr atoms
  | none => keyMembershipPred keyExpr keys

theorem test_keyFilterPred (keyExpr : Expr) (keys : List Cell) (r : Row)
    (hnn : ∀ k ∈ keys, k ≠ .null) :
    test (keyFilterPred keyExpr keys) r = keys.contains (keyExpr.eval r) := by
  unfold keyFilterPred
  cases h : extractScalarKeys keys with
  | some atoms =>
    obtain ⟨heq, hnot⟩ := extractScalarKeys_spec h
    rw [test_keyInArrayPred keyExpr atoms r hnot, heq]
  | none =>
    exact test_keyMembershipPred keyExpr keys r hnn

/-! ## 5. Guarded-CASE and `Builtin.lookup` projection specialization -/

/-- Direct `Builtin.lookup` expression replacing a right-side column `.col (wl + c)`. -/
def lookupColExpr (colType : DataType) (keyExpr : Expr) (keyCol valCol : Nat)
    (rows : Table) : Expr :=
  let branches := rows.map fun b => (Row.atCol b keyCol, Row.atCol b valCol)
  .call (.lookup colType branches) keyExpr (.lit .null)

private theorem find?_unique_key (rows : Table) (keyCol valCol : Nat)
    (hnodup : (rows.map (fun b => Row.atCol b keyCol)).Nodup)
    {b : Row} (hb : b ∈ rows) :
    (rows.map fun r => (Row.atCol r keyCol, Row.atCol r valCol)).find?
      (fun kv => kv.1 == Row.atCol b keyCol) = some (Row.atCol b keyCol, Row.atCol b valCol) := by
  induction rows with
  | nil => cases hb
  | cons r rs ih =>
    rcases List.nodup_cons.mp hnodup with ⟨hr_not, hrs_nd⟩
    simp only [List.map_cons, List.find?_cons]
    rcases List.mem_cons.mp hb with rfl | hb_rs
    · simp
    · have hne : (Row.atCol r keyCol == Row.atCol b keyCol) = false := by
        apply Bool.eq_false_iff.mpr
        intro heq
        have hkeq : Row.atCol r keyCol = Row.atCol b keyCol := eq_of_beq heq
        have hmem := List.mem_map_of_mem (f := fun x => Row.atCol x keyCol) hb_rs
        dsimp only at hmem
        exact hr_not (by simpa [hkeq] using hmem)
      simp only [hne]
      exact ih hrs_nd hb_rs

theorem eval_lookupColExpr (colType : DataType) (keyExpr : Expr) (keyCol valCol : Nat)
    (rows : Table) (a b : Row)
    (hnodup : (rows.map (fun r => Row.atCol r keyCol)).Nodup)
    (hb : b ∈ rows)
    (hnn : Row.atCol b keyCol ≠ .null)
    (htype : colType.accepts (Row.atCol b valCol) = true)
    (heq : keyExpr.eval a = Row.atCol b keyCol) :
    (lookupColExpr colType keyExpr keyCol valCol rows).eval a = Row.atCol b valCol := by
  unfold lookupColExpr
  have hcheck : DataType.checked colType (Row.atCol b valCol) = Row.atCol b valCol := by
    simp [DataType.checked, htype]
  have hfind := find?_unique_key rows keyCol valCol hnodup hb
  simp only [Expr.eval, Builtin.eval, Builtin.result, Builtin.raw, heq, hnn, ↓reduceIte, hfind]
  exact hcheck

/-- Boolean equality-chain expression `key = k₁ ∨ key = k₂ ∨ ...` for guarded `CASE`. -/
def keyMatchBoolExpr (keyExpr : Expr) : List Cell → Expr
  | [] => .lit (.scalar (.bool false))
  | [k] => .call .equals keyExpr (.lit k)
  | k :: ks => .call .boolOr (.call .equals keyExpr (.lit k)) (keyMatchBoolExpr keyExpr ks)

private theorem eval_keyMatchBoolExpr (keyExpr : Expr) (keys : List Cell) (r : Row)
    (hkr : keyExpr.eval r ≠ .null) (hnn : ∀ k ∈ keys, k ≠ .null) :
    (keyMatchBoolExpr keyExpr keys).eval r = .scalar (.bool (keys.contains (keyExpr.eval r))) := by
  have hchk : ∀ b : Bool,
      DataType.checked (.scalar .boolean) (.scalar (.bool b)) = .scalar (.bool b) := by
    intro b; cases b <;> rfl
  have heval_eq : ∀ k : Cell, k ≠ .null →
      (Expr.call .equals keyExpr (.lit k)).eval r = .scalar (.bool (k == keyExpr.eval r)) := by
    intro k hk
    simp only [Expr.eval, Builtin.eval, Builtin.result, Builtin.raw, Cell.sqlEq, hkr, hk,
      or_self, ↓reduceIte]
    cases h : k == keyExpr.eval r
    · have hne : keyExpr.eval r ≠ k := fun he => by rw [he] at h; simp at h
      simp only [hne, decide_false]; exact hchk false
    · have he : keyExpr.eval r = k := (eq_of_beq h).symm
      simp only [he, decide_true]; exact hchk true
  have heval_or : ∀ b1 b2 : Bool,
      Builtin.eval .boolOr (.scalar (.bool b1)) (.scalar (.bool b2)) =
        .scalar (.bool (b1 || b2)) := by
    intro b1 b2; cases b1 <;> cases b2 <;> rfl
  induction keys with
  | nil => simp [keyMatchBoolExpr, Expr.eval]
  | cons k ks ih =>
    have hk : k ≠ .null := hnn k (List.mem_cons_self ..)
    have hks : ∀ x ∈ ks, x ≠ .null := fun x hx => hnn x (List.mem_cons_of_mem k hx)
    cases ks with
    | nil =>
      simp only [keyMatchBoolExpr, heval_eq k hk, List.contains_cons, List.contains_nil, Bool.or_false]
      cases h1 : k == keyExpr.eval r <;> cases h2 : keyExpr.eval r == k <;> simp_all [beq_iff_eq]
    | cons k2 rest =>
      have heq_k : Builtin.eval .equals (keyExpr.eval r) k = .scalar (.bool (k == keyExpr.eval r)) :=
        heval_eq k hk
      have hcomm : (k == keyExpr.eval r) = (keyExpr.eval r == k) := by
        cases h1 : k == keyExpr.eval r <;> cases h2 : keyExpr.eval r == k <;> simp_all
      simp only [keyMatchBoolExpr, Expr.eval, heq_k, ih hks, heval_or, List.contains_cons, hcomm]

/-- Guarded `CASE` expression grouped by output value with a fallback literal. -/
def guardedCaseExpr (colType : DataType) (keyExpr : Expr) (fallback : Cell) :
    List (Cell × List Cell) → Expr
  | [] => .lit fallback
  | (v, ks) :: rest =>
    .call (.choose colType v) (keyMatchBoolExpr keyExpr ks)
      (guardedCaseExpr colType keyExpr fallback rest)

/-- One fold step for `groupByValue`: append key `k` to group `v`, creating one if absent. -/
private def groupByStep (acc : List (Cell × List Cell)) (kv : Cell × Cell) :
    List (Cell × List Cell) :=
  let (k, v) := kv
  match acc.find? (·.1 == v) with
  | some _ => acc.map fun (v', ks) => if v' == v then (v', k :: ks) else (v', ks)
  | none => (v, [k]) :: acc

/-- Group `(key, value)` pairs by value, returning `(fallback, rest)`. -/
def groupByValue (pairs : List (Cell × Cell)) : Option (Cell × List (Cell × List Cell)) :=
  let groups := pairs.foldl groupByStep []
  match groups.mergeSort (fun a b => decide (b.2.length ≤ a.2.length)) with
  | [] => none
  | (fallback, _) :: rest => some (fallback, rest)

private theorem eval_guardedCaseExpr_spec (colType : DataType) (keyExpr : Expr)
    (fallback : Cell) (groups : List (Cell × List Cell)) (r : Row) (target : Cell)
    (hkr : keyExpr.eval r ≠ .null)
    (hfb_type : colType.accepts fallback = true)
    (hg_type : ∀ g ∈ groups, colType.accepts g.1 = true)
    (hg_nn : ∀ g ∈ groups, ∀ k ∈ g.2, k ≠ .null)
    (hcover : (∀ g ∈ groups, keyExpr.eval r ∈ g.2 → g.1 = target) ∧
      ((∀ g ∈ groups, keyExpr.eval r ∉ g.2) → fallback = target)) :
    (guardedCaseExpr colType keyExpr fallback groups).eval r = target := by
  induction groups with
  | nil =>
    simp only [guardedCaseExpr, Expr.eval]
    exact hcover.2 (fun _ h => by cases h)
  | cons g rest ih =>
    rcases g with ⟨v, ks⟩
    have hv_t : colType.accepts v = true := hg_type (v, ks) (List.mem_cons_self ..)
    have hks_nn : ∀ k ∈ ks, k ≠ .null := hg_nn (v, ks) (List.mem_cons_self ..)
    simp only [guardedCaseExpr, Expr.eval, Builtin.eval, Builtin.result, Builtin.raw,
      eval_keyMatchBoolExpr keyExpr ks r hkr hks_nn]
    by_cases hmem : keyExpr.eval r ∈ ks
    · have hc : ks.contains (keyExpr.eval r) = true := List.contains_iff_mem.mpr hmem
      have hvt : v = target := hcover.1 (v, ks) (List.mem_cons_self ..) hmem
      subst hvt
      simp only [hc, ↓reduceIte, DataType.checked, hv_t]
    · have hc : ks.contains (keyExpr.eval r) = false := by
        cases hx : ks.contains (keyExpr.eval r)
        · rfl
        · exact absurd (List.contains_iff_mem.mp hx) hmem
      have hrest : (guardedCaseExpr colType keyExpr fallback rest).eval r = target :=
        ih (fun g hg => hg_type g (List.mem_cons_of_mem _ hg))
          (fun g hg => hg_nn g (List.mem_cons_of_mem _ hg))
          ⟨fun g hg hm => hcover.1 g (List.mem_cons_of_mem _ hg) hm,
           fun hnone => hcover.2 fun g hg => by
             rcases List.mem_cons.mp hg with rfl | hgr
             · exact hmem
             · exact hnone g hgr⟩
      have htt : colType.accepts target = true := by
        by_cases hsome : ∃ g ∈ rest, keyExpr.eval r ∈ g.2
        · rcases hsome with ⟨g, hg, hm⟩
          rw [← hcover.1 g (List.mem_cons_of_mem _ hg) hm]
          exact hg_type g (List.mem_cons_of_mem _ hg)
        · push_neg at hsome
          rw [← hcover.2 (fun g hg => by
            rcases List.mem_cons.mp hg with rfl | hgr
            · exact hmem
            · exact hsome g hgr)]
          exact hfb_type
      have hne : Cell.scalar (.bool false) ≠ Cell.scalar (.bool true) := by decide
      simp only [hc, Bool.false_eq_true, ↓reduceIte, hrest, hne, DataType.checked, htt]

private theorem groupByValue_foldl_inv (pairs : List (Cell × Cell)) :
    let acc := pairs.foldl groupByStep []
    (∀ g ∈ acc, ∀ k ∈ g.2, (k, g.1) ∈ pairs) ∧
    (∀ p ∈ pairs, ∃ g ∈ acc, g.1 = p.2 ∧ p.1 ∈ g.2) := by
  suffices h : ∀ (ps : List (Cell × Cell)) (init : List (Cell × List Cell)),
      let out := ps.foldl groupByStep init
      (∀ g ∈ out, ∀ k ∈ g.2, (k, g.1) ∈ ps ∨ ∃ g0 ∈ init, g0.1 = g.1 ∧ k ∈ g0.2) ∧
      (∀ p ∈ ps, ∃ g ∈ out, g.1 = p.2 ∧ p.1 ∈ g.2) ∧
      (∀ g0 ∈ init, ∀ k ∈ g0.2, ∃ g ∈ out, g.1 = g0.1 ∧ k ∈ g.2) by
    have h0 := h pairs []
    refine ⟨fun g hg k hk => ?_, h0.2.1⟩
    rcases h0.1 g hg k hk with hp | ⟨_, hg0, _⟩
    · exact hp
    · cases hg0
  intro ps init
  induction ps generalizing init with
  | nil =>
    refine ⟨fun g hg k hk => Or.inr ⟨g, hg, rfl, hk⟩,
      fun _ hp => False.elim (List.not_mem_nil hp),
      fun g0 hg0 k hk => ⟨g0, hg0, rfl, hk⟩⟩
  | cons p rest ih =>
    rcases p with ⟨kp, vp⟩
    have hstep_back : ∀ g ∈ groupByStep init (kp, vp), ∀ k ∈ g.2,
        (k, g.1) = (kp, vp) ∨ ∃ g0 ∈ init, g0.1 = g.1 ∧ k ∈ g0.2 := by
      intro g hg k hk
      unfold groupByStep at hg
      dsimp only at hg
      cases hf : init.find? (·.1 == vp) with
      | some found =>
        rw [hf] at hg
        rcases List.mem_map.mp hg with ⟨⟨v', ks⟩, hmem, rfl⟩
        by_cases hveq : v' == vp
        · simp only [hveq, ↓reduceIte] at hk ⊢
          rcases List.mem_cons.mp hk with rfl | hk'
          · exact Or.inl (by simp [eq_of_beq hveq])
          · exact Or.inr ⟨(v', ks), hmem, rfl, hk'⟩
        · simp only [hveq, Bool.false_eq_true, ↓reduceIte] at hk ⊢
          exact Or.inr ⟨(v', ks), hmem, rfl, hk⟩
      | none =>
        rw [hf] at hg
        rcases List.mem_cons.mp hg with rfl | hmem
        · simp only [List.mem_singleton] at hk; subst hk
          exact Or.inl rfl
        · exact Or.inr ⟨g, hmem, rfl, hk⟩
    have hstep_in : ∃ g ∈ groupByStep init (kp, vp), g.1 = vp ∧ kp ∈ g.2 := by
      unfold groupByStep
      dsimp only
      cases hf : init.find? (·.1 == vp) with
      | some found =>
        have hmem := List.mem_of_find?_eq_some hf
        have hveq : found.1 = vp := eq_of_beq (List.find?_some (p := fun (x : Cell × List Cell) => x.1 == vp) hf)
        refine ⟨(found.1, kp :: found.2), ?_, hveq, List.mem_cons_self ..⟩
        exact List.mem_map.mpr ⟨found, hmem, by simp [hveq]⟩
      | none =>
        exact ⟨(vp, [kp]), List.mem_cons_self .., rfl, List.mem_cons_self ..⟩
    have hstep_keep : ∀ g0 ∈ init, ∀ k ∈ g0.2, ∃ g ∈ groupByStep init (kp, vp), g.1 = g0.1 ∧ k ∈ g.2 := by
      intro g0 hg0 k hk
      unfold groupByStep
      dsimp only
      cases hf : init.find? (·.1 == vp) with
      | some found =>
        refine ⟨if g0.1 == vp then (g0.1, kp :: g0.2) else g0,
          List.mem_map.mpr ⟨g0, hg0, by split <;> rfl⟩, ?_, ?_⟩
        · split <;> rfl
        · split
          · exact List.mem_cons_of_mem kp hk
          · exact hk
      | none =>
        exact ⟨g0, List.mem_cons_of_mem _ hg0, rfl, hk⟩
    have hih := ih (groupByStep init (kp, vp))
    simp only [List.foldl_cons]
    refine ⟨?_, ?_, ?_⟩
    · intro g hg k hk
      rcases hih.1 g hg k hk with hr | ⟨gs, hgs, hge, hks⟩
      · exact Or.inl (List.mem_cons_of_mem _ hr)
      · rcases hstep_back gs hgs k hks with heq | ⟨g0, hg0, h0e, hk0⟩
        · exact Or.inl (List.mem_cons.mpr (Or.inl (by simpa [hge] using heq)))
        · exact Or.inr ⟨g0, hg0, h0e.trans hge, hk0⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hqr
      · obtain ⟨gs, hgs, hge, hks⟩ := hstep_in
        obtain ⟨go, hgo, hoe, hko⟩ := hih.2.2 gs hgs kp hks
        exact ⟨go, hgo, hoe.trans hge, hko⟩
      · exact hih.2.1 q hqr
    · intro g0 hg0 k hk
      obtain ⟨gs, hgs, hge, hks⟩ := hstep_keep g0 hg0 k hk
      obtain ⟨go, hgo, hoe, hko⟩ := hih.2.2 gs hgs k hks
      exact ⟨go, hgo, hoe.trans hge, hko⟩

private theorem groupByStep_nonempty (ps : List (Cell × Cell)) (init : List (Cell × List Cell))
    (hinit : ∀ g ∈ init, g.2 ≠ []) :
    ∀ g ∈ ps.foldl groupByStep init, g.2 ≠ [] := by
  induction ps generalizing init with
  | nil => exact hinit
  | cons p rs ih =>
    rcases p with ⟨k, v⟩
    apply ih
    intro g hg
    unfold groupByStep at hg
    dsimp only at hg
    cases hf : init.find? (·.1 == v) with
    | some _ =>
      rw [hf] at hg
      rcases List.mem_map.mp hg with ⟨⟨v', ks⟩, hmem, rfl⟩
      by_cases hveq : v' == v
      · simp [hveq]
      · simp [hveq]; exact hinit (v', ks) hmem
    | none =>
      rw [hf] at hg
      rcases List.mem_cons.mp hg with rfl | hmem
      · simp
      · exact hinit g hmem

/-- Specialize a single right-hand column into a compact constant, guarded `CASE`, or
`Builtin.lookup` expression. -/
def specializeColExpr (colType : DataType) (keyExpr : Expr) (keyCol valCol : Nat)
    (rows : Table) : Expr :=
  let pairs := rows.map fun r => (Row.atCol r keyCol, Row.atCol r valCol)
  match groupByValue pairs with
  | some (fallback, []) => .lit fallback
  | some (fallback, rest) =>
    if rest.length ≤ 4 && rest.all (fun g => decide (g.2.length ≤ 4)) then
      guardedCaseExpr colType keyExpr fallback rest
    else
      lookupColExpr colType keyExpr keyCol valCol rows
  | none => lookupColExpr colType keyExpr keyCol valCol rows

theorem eval_specializeColExpr (colType : DataType) (keyExpr : Expr) (keyCol valCol : Nat)
    (rows : Table) (a b : Row)
    (hnodup : (rows.map (fun r => Row.atCol r keyCol)).Nodup)
    (hnn_all : ∀ r ∈ rows, Row.atCol r keyCol ≠ .null)
    (htype_all : ∀ r ∈ rows, colType.accepts (Row.atCol r valCol) = true)
    (hb : b ∈ rows)
    (heq : keyExpr.eval a = Row.atCol b keyCol) :
    (specializeColExpr colType keyExpr keyCol valCol rows).eval a = Row.atCol b valCol := by
  let pairs := rows.map fun r => (Row.atCol r keyCol, Row.atCol r valCol)
  have huniq : ∀ r₁ ∈ rows, ∀ r₂ ∈ rows,
      Row.atCol r₁ keyCol = Row.atCol r₂ keyCol → r₁ = r₂ := by
    have haux : ∀ (rs : Table), (rs.map (fun r => Row.atCol r keyCol)).Nodup →
        ∀ r₁ ∈ rs, ∀ r₂ ∈ rs, Row.atCol r₁ keyCol = Row.atCol r₂ keyCol → r₁ = r₂ := by
      intro rs
      induction rs with
      | nil => intro _ _ h1; cases h1
      | cons x xs ih =>
        intro hnd r₁ h1 r₂ h2 he
        rcases List.nodup_cons.mp hnd with ⟨hnot, hxs⟩
        rcases List.mem_cons.mp h1 with rfl | h1' <;>
        rcases List.mem_cons.mp h2 with rfl | h2'
        · rfl
        · exact absurd (by simpa [he] using List.mem_map_of_mem (f := fun r => Row.atCol r keyCol) h2') hnot
        · exact absurd (by simpa [he] using List.mem_map_of_mem (f := fun r => Row.atCol r keyCol) h1') hnot
        · exact ih hxs r₁ h1' r₂ h2' he
    exact haux rows hnodup
  unfold specializeColExpr
  dsimp only
  cases hgv : groupByValue pairs with
  | none =>
    exact eval_lookupColExpr colType keyExpr keyCol valCol rows a b hnodup hb
      (hnn_all b hb) (htype_all b hb) heq
  | some fr =>
    rcases fr with ⟨fallback, rest⟩
    unfold groupByValue at hgv
    set rawGroups := pairs.foldl groupByStep []
    cases hms : rawGroups.mergeSort (fun a b => decide (b.2.length ≤ a.2.length)) with
    | nil =>
      dsimp only at hgv; rw [hms] at hgv; cases hgv
    | cons hd tl =>
      dsimp only at hgv; rw [hms] at hgv
      simp only [Option.some.injEq, Prod.mk.injEq] at hgv
      obtain ⟨rfl, rfl⟩ := hgv
      have hsort_perm := List.mergeSort_perm rawGroups (fun a b => decide (b.2.length ≤ a.2.length))
      obtain ⟨hinv_back, hinv_fwd⟩ := groupByValue_foldl_inv pairs
      have hhd_mem : hd ∈ rawGroups :=
        hsort_perm.subset (hms ▸ List.mem_cons_self ..)
      have hne_all : ∀ g ∈ rawGroups, g.2 ≠ [] :=
        groupByStep_nonempty pairs [] (fun _ h => by cases h)
      have hfb_type : colType.accepts hd.1 = true := by
        cases hks : hd.2 with
        | nil => exact absurd hks (hne_all hd hhd_mem)
        | cons k _ =>
          have hpair := hinv_back hd hhd_mem k (by simp [hks])
          rcases List.mem_map.mp hpair with ⟨r, hr, heq_pair⟩
          simp only [Prod.mk.injEq] at heq_pair
          rw [← heq_pair.2]
          exact htype_all r hr
      have hval_of_key : ∀ g ∈ hd :: tl, keyExpr.eval a ∈ g.2 → g.1 = Row.atCol b valCol := by
        intro g hg hkm
        have hgm := hsort_perm.subset (hms ▸ hg)
        have hpair := hinv_back g hgm (keyExpr.eval a) hkm
        rcases List.mem_map.mp hpair with ⟨r, hr, heq_pair⟩
        simp only [Prod.mk.injEq] at heq_pair
        have hrb : r = b := huniq r hr b hb (heq_pair.1.trans heq)
        subst hrb
        exact heq_pair.2.symm
      have hb_in : ∃ g ∈ hd :: tl, g.1 = Row.atCol b valCol ∧ keyExpr.eval a ∈ g.2 := by
        have hbp : (Row.atCol b keyCol, Row.atCol b valCol) ∈ pairs := List.mem_map_of_mem hb
        obtain ⟨g, hg, hgv', hgk⟩ := hinv_fwd _ hbp
        exact ⟨g, hms ▸ hsort_perm.mem_iff.mpr hg, hgv', by simpa [heq] using hgk⟩
      cases tl with
      | nil =>
        simp only [Expr.eval]
        rcases hb_in with ⟨g, hg, hgv', _⟩
        simp only [List.mem_singleton] at hg; subst hg
        exact hgv'
      | cons g2 rest2 =>
        dsimp only
        split
        · apply eval_guardedCaseExpr_spec colType keyExpr hd.1 (g2 :: rest2) a (Row.atCol b valCol)
            (heq ▸ hnn_all b hb) hfb_type
          · intro g hg
            have hgm := hsort_perm.subset (hms ▸ List.mem_cons_of_mem hd hg)
            cases hks : g.2 with
            | nil => exact absurd hks (hne_all g hgm)
            | cons k _ =>
              rcases List.mem_map.mp (hinv_back g hgm k (by simp [hks])) with ⟨r, hr, hp⟩
              simp only [Prod.mk.injEq] at hp
              rw [← hp.2]
              exact htype_all r hr
          · intro g hg k hk
            have hgm := hsort_perm.subset (hms ▸ List.mem_cons_of_mem hd hg)
            rcases List.mem_map.mp (hinv_back g hgm k hk) with ⟨r, hr, hp⟩
            simp only [Prod.mk.injEq] at hp
            rw [← hp.1]
            exact hnn_all r hr
          · refine ⟨fun g hg hkm => hval_of_key g (List.mem_cons_of_mem hd hg) hkm,
              fun hnone => ?_⟩
            rcases hb_in with ⟨g, hg, _, hkm⟩
            rcases List.mem_cons.mp hg with rfl | hgr
            · exact hval_of_key g (List.mem_cons_self ..) hkm
            · exact absurd hkm (hnone g hgr)
        · exact eval_lookupColExpr colType keyExpr keyCol valCol rows a b hnodup hb
            (hnn_all b hb) (htype_all b hb) heq

/-- Specialize an expression over `left ++ right` so all right-side column references
become lookup/CASE expressions over `keyExpr`. -/
def specializeExpr (wl : Nat) (schema : Schema) (keyExpr : Expr) (keyCol : Nat)
    (rows : Table) : Expr → Option Expr
  | .lit v => some (.lit v)
  | .col i =>
    if i < wl then some (.col i)
    else
      let c := i - wl
      if hc : c < schema.length then
        some (specializeColExpr (schema[c]'hc) keyExpr keyCol c rows)
      else none
  | .abs x => (specializeExpr wl schema keyExpr keyCol rows x).map .abs
  | .add x y => do
    let x' ← specializeExpr wl schema keyExpr keyCol rows x
    let y' ← specializeExpr wl schema keyExpr keyCol rows y
    return .add x' y'
  | .mul x y => do
    let x' ← specializeExpr wl schema keyExpr keyCol rows x
    let y' ← specializeExpr wl schema keyExpr keyCol rows y
    return .mul x' y'
  | .call op x y => do
    let x' ← specializeExpr wl schema keyExpr keyCol rows x
    let y' ← specializeExpr wl schema keyExpr keyCol rows y
    return .call op x' y'

theorem eval_specializeExpr (wl : Nat) (schema : Schema) (keyExpr : Expr) (keyCol : Nat)
    (rows : Table) (a b : Row)
    (ha : a.length = wl)
    (_hrows_len : ∀ r ∈ rows, r.length = schema.length)
    (hnodup : (rows.map (fun r => Row.atCol r keyCol)).Nodup)
    (hnn_all : ∀ r ∈ rows, Row.atCol r keyCol ≠ .null)
    (htype_all : ∀ r ∈ rows, ∀ c (hc : c < schema.length),
      (schema[c]'hc).accepts (Row.atCol r c) = true)
    (hb : b ∈ rows)
    (heq : keyExpr.eval a = Row.atCol b keyCol)
    (e e' : Expr)
    (hspec : specializeExpr wl schema keyExpr keyCol rows e = some e') :
    e'.eval a = e.eval (a ++ b) := by
  induction e generalizing e' with
  | lit v =>
    simp [specializeExpr] at hspec; subst hspec; rfl
  | col i =>
    simp only [specializeExpr] at hspec
    split at hspec
    · next hlt =>
      simp only [Option.some.injEq] at hspec; subst hspec
      simp [Expr.eval, Row.atCol, List.getElem?_append_left (ha ▸ hlt)]
    · next hnlt =>
      split at hspec
      · next hc =>
        simp only [Option.some.injEq] at hspec; subst hspec
        have hcol : (Expr.col i).eval (a ++ b) = Row.atCol b (i - wl) := by
          simp [Expr.eval, Row.atCol, List.getElem?_append_right (by omega : a.length ≤ i), ha]
        rw [hcol]
        exact eval_specializeColExpr (schema[i - wl]'hc) keyExpr keyCol (i - wl) rows a b
          hnodup hnn_all (fun r hr => htype_all r hr (i - wl) hc) hb heq
      · cases hspec
  | abs x ih =>
    simp only [specializeExpr] at hspec
    cases hx : specializeExpr wl schema keyExpr keyCol rows x with
    | none => simp [hx] at hspec
    | some x' =>
      simp [hx] at hspec; subst hspec
      simp [Expr.eval, ih x' hx]
  | add x y ihx ihy =>
    simp only [specializeExpr, Option.bind_eq_bind] at hspec
    cases hx : specializeExpr wl schema keyExpr keyCol rows x with
    | none => simp [hx] at hspec
    | some x' =>
      cases hy : specializeExpr wl schema keyExpr keyCol rows y with
      | none => simp [hx, hy] at hspec
      | some y' =>
        simp [hx, hy] at hspec; subst hspec
        simp [Expr.eval, ihx x' hx, ihy y' hy]
  | mul x y ihx ihy =>
    simp only [specializeExpr, Option.bind_eq_bind] at hspec
    cases hx : specializeExpr wl schema keyExpr keyCol rows x with
    | none => simp [hx] at hspec
    | some x' =>
      cases hy : specializeExpr wl schema keyExpr keyCol rows y with
      | none => simp [hx, hy] at hspec
      | some y' =>
        simp [hx, hy] at hspec; subst hspec
        simp [Expr.eval, ihx x' hx, ihy y' hy]
  | call op x y ihx ihy =>
    simp only [specializeExpr, Option.bind_eq_bind] at hspec
    cases hx : specializeExpr wl schema keyExpr keyCol rows x with
    | none => simp [hx] at hspec
    | some x' =>
      cases hy : specializeExpr wl schema keyExpr keyCol rows y with
      | none => simp [hx, hy] at hspec
      | some y' =>
        simp [hx, hy] at hspec; subst hspec
        simp [Expr.eval, ihx x' hx, ihy y' hy]

/-! ## 6. Core exact-equality inner-join specialization theorem -/

private theorem filter_unique_key_eq (sel : Table) (keyCol : Nat) (k : Cell)
    (hnodup : (sel.map (fun b => Row.atCol b keyCol)).Nodup) :
    (sel.filter fun b => decide (k = Row.atCol b keyCol)) =
      match sel.find? (fun b => decide (k = Row.atCol b keyCol)) with
      | some b => [b]
      | none => [] := by
  induction sel with
  | nil => rfl
  | cons b rest ih =>
    rcases List.nodup_cons.mp hnodup with ⟨hb_not, hrest_nd⟩
    simp only [List.filter_cons, List.find?_cons]
    by_cases hkb : k = Row.atCol b keyCol
    · have hnone : rest.filter (fun x => decide (k = Row.atCol x keyCol)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro x hx
        simp only [decide_eq_true_eq]
        intro hkx
        have heq : Row.atCol b keyCol = Row.atCol x keyCol := hkb.symm.trans hkx
        have hmem := List.mem_map_of_mem (f := fun r => Row.atCol r keyCol) hx
        dsimp only at hmem
        exact hb_not (by simpa [heq] using hmem)
      simp only [hkb, decide_true, ↓reduceIte]
      exact congrArg (b :: ·) (by simpa [hkb] using hnone)
    · simp only [hkb, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact ih hrest_nd

/-- Exact order-preserving specialization of `.project es (.join .inner p l ft.rows)` into
`.project es' (.filter filterPred l)`. Covers both left-only projection (join-to-filter/IN-list)
and arbitrary expressions referencing frozen dimension columns (guarded-CASE / `Builtin.lookup`). -/
theorem frozen_project_innerJoin_eq (ft : FrozenTable) (hv : ft.isValid = true)
    (wl : Nat) (p residual : Pred) (keyExpr : Expr) (l : Table) (es es' : List Expr)
    (hl : ∀ a ∈ l, a.length = wl)
    (hkey : extractKeyEq wl ft.keyCol p = some (keyExpr, residual))
    (hres : existPredColsFrom wl residual = true)
    (hspec : es.mapM (specializeExpr wl ft.schema keyExpr ft.keyCol
      (ft.rows.filter (test (existPredShiftDown wl residual)))) = some es') :
    let sel := ft.rows.filter (test (existPredShiftDown wl residual))
    let filterPred := keyFilterPred keyExpr (sel.map (fun b => Row.atCol b ft.keyCol))
    (joinRows .inner p l ft.rows none).map (SummonDB.project es) =
      (l.filter (test filterPred)).map (SummonDB.project es') := by
  intro sel filterPred
  obtain ⟨_, hp_eq⟩ := extractKeyEq_sound hkey
  have hsel_nd : (sel.map (fun b => Row.atCol b ft.keyCol)).Nodup :=
    List.Nodup.sublist (List.Sublist.map _ (List.filter_sublist)) (ft.valid_keys_nodup hv)
  have hsel_nn : ∀ b ∈ sel, Row.atCol b ft.keyCol ≠ .null :=
    fun b hb => ft.valid_key_nonNull hv (List.mem_filter.mp hb).1
  have hsel_nn_keys : ∀ k ∈ sel.map (fun b => Row.atCol b ft.keyCol), k ≠ .null := by
    intro k hk
    rcases List.mem_map.mp hk with ⟨b, hb, rfl⟩
    exact hsel_nn b hb
  have hsel_len : ∀ b ∈ sel, b.length = ft.schema.length :=
    fun b hb => ft.valid_row_length hv (List.mem_filter.mp hb).1
  have hsel_type : ∀ b ∈ sel, ∀ c (hc : c < ft.schema.length),
      (ft.schema[c]'hc).accepts (Row.atCol b c) = true :=
    fun b hb c hc => ft.valid_col_type hv (List.mem_filter.mp hb).1 hc
  have hinner : joinRows .inner p l ft.rows none =
      l.flatMap fun a => (ft.rows.filter fun b => test p (a ++ b)).map (a ++ ·) := by
    simp only [joinRows, List.filter_flatMap, List.filter_map]; rfl
  rw [hinner, List.map_flatMap]
  clear hinner
  have hproj_eq : ∀ a ∈ l, ∀ b ∈ sel, keyExpr.eval a = Row.atCol b ft.keyCol →
      SummonDB.project es (a ++ b) = SummonDB.project es' a := by
    intro a ha b hb heq
    have hmap : ∀ (xs ys : List Expr),
        xs.mapM (specializeExpr wl ft.schema keyExpr ft.keyCol sel) = some ys →
        xs.map (Expr.eval (a ++ b)) = ys.map (Expr.eval a) := by
      intro xs
      induction xs with
      | nil => intro ys h; simp at h; subst h; rfl
      | cons x xs ih =>
        intro ys h
        rw [List.mapM_cons] at h
        cases hx : specializeExpr wl ft.schema keyExpr ft.keyCol sel x with
        | none => simp [hx] at h
        | some x' =>
          cases hxs : xs.mapM (specializeExpr wl ft.schema keyExpr ft.keyCol sel) with
          | none => simp [hx, hxs] at h
          | some ys' =>
            simp [hx, hxs] at h; subst h
            simp only [List.map_cons]
            rw [eval_specializeExpr wl ft.schema keyExpr ft.keyCol sel a b (hl a ha) hsel_len
                hsel_nd hsel_nn hsel_type hb heq x x' hx,
              ih ys' hxs]
    exact hmap es es' hspec
  induction l with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.flatMap_cons, List.filter_cons]
    have halen : a.length = wl := hl a (List.mem_cons_self ..)
    have hfilt_eq : ft.rows.filter (fun b => test p (a ++ b)) =
        sel.filter (fun b => decide (keyExpr.eval a = Row.atCol b ft.keyCol)) := by
      simp only [sel, List.filter_filter]
      apply List.filter_congr
      intro b hb
      rw [hp_eq a b halen (ft.valid_key_nonNull hv hb)]
      have hres_eq : test residual (a ++ b) = test (existPredShiftDown wl residual) b := by
        simpa [halen] using (existPred_test_shiftDown a b residual (halen ▸ hres)).symm
      rw [hres_eq]
    rw [hfilt_eq, filter_unique_key_eq sel ft.keyCol (keyExpr.eval a) hsel_nd]
    have hih := ih (fun x hx => hl x (List.mem_cons_of_mem a hx))
      (fun x hx b hb heq => hproj_eq x (List.mem_cons_of_mem a hx) b hb heq)
    have htest_pred : test filterPred a =
        (sel.map (fun b => Row.atCol b ft.keyCol)).contains (keyExpr.eval a) :=
      test_keyFilterPred keyExpr _ a hsel_nn_keys
    rw [htest_pred]
    cases hfind : sel.find? (fun b => decide (keyExpr.eval a = Row.atCol b ft.keyCol)) with
    | none =>
      have hnot : (sel.map (fun b => Row.atCol b ft.keyCol)).contains (keyExpr.eval a) = false := by
        apply Bool.eq_false_iff.mpr
        intro hc
        rcases List.mem_map.mp (List.contains_iff_mem.mp hc) with ⟨b, hb, heq⟩
        have hsome := List.find?_eq_none.mp hfind b hb
        simp [heq.symm] at hsome
      simp only [List.map_nil, List.nil_append, hnot, Bool.false_eq_true, ↓reduceIte, hih]
    | some b =>
      have hb_sel : b ∈ sel := List.mem_of_find?_eq_some hfind
      have hkeq : keyExpr.eval a = Row.atCol b ft.keyCol := by
        simpa using List.find?_some hfind
      have hin : (sel.map (fun r => Row.atCol r ft.keyCol)).contains (keyExpr.eval a) = true :=
        List.contains_iff_mem.mpr (List.mem_map.mpr ⟨b, hb_sel, hkeq.symm⟩)
      simp only [List.map_cons, List.map_nil, List.singleton_append, hin, ↓reduceIte]
      rw [hproj_eq a (List.mem_cons_self ..) b hb_sel hkeq, hih]

/-! ## 7. Executable specialization plan, snapshot pass, and unconditional `values` rule -/

private def frozenWidthAt (g : Graph) (idx : Nat) : Option Nat :=
  read (tabulate rowWidthProperty.derive g) idx

/-- Attempt to specialize `.project es (.join .inner p i right)` against a validated
`FrozenTable`. -/
def trySpecializeJoin (ft : FrozenTable) (es : List Expr) (p : Pred) (i wl : Nat) :
    Option Replacement :=
  if ft.isValid then
    match extractKeyEq wl ft.keyCol p with
    | some (keyExpr, residual) =>
      if existPredColsFrom wl residual then
        let sel := ft.rows.filter (test (existPredShiftDown wl residual))
        match es.mapM (specializeExpr wl ft.schema keyExpr ft.keyCol sel) with
        | some es' =>
          let filterPred := keyFilterPred keyExpr (sel.map (fun b => Row.atCol b ft.keyCol))
          some ⟨[.project es' 0, .filter filterPred i], 0⟩
        | none => none
      else none
    | none => none
  else none

theorem trySpecializeJoin_sound (db : DB) (g : Graph) (ft : FrozenTable)
    (es : List Expr) (p : Pred) (i wl : Nat) (rep : Replacement)
    (hwl : frozenWidthAt g i = some wl)
    (htry : trySpecializeJoin ft es p i wl = some rep) :
    rep.result db g =
      (joinRows .inner p (read (tables db g) i) ft.rows none).map (SummonDB.project es) := by
  unfold trySpecializeJoin at htry
  split at htry
  · next hv =>
    cases hkey : extractKeyEq wl ft.keyCol p with
    | none => simp [hkey] at htry
    | some kr =>
      rcases kr with ⟨keyExpr, residual⟩
      simp only [hkey] at htry
      split at htry
      · next hres =>
        cases hspec : es.mapM (specializeExpr wl ft.schema keyExpr ft.keyCol
            (ft.rows.filter (test (existPredShiftDown wl residual)))) with
        | none => simp [hspec] at htry
        | some es' =>
          simp [hspec] at htry
          subst htry
          have hl := rowWidthProperty.correct db trivial g i wl hwl
          simp only [Replacement.result, List.cons_append, List.nil_append,
            tables_cons, read, Node.exec, Nat.add_comm]
          exact (frozen_project_innerJoin_eq ft hv wl p residual keyExpr _ es es'
            hl hkey hres hspec).symm
      · cases htry
  · cases htry

/-- Attempt to infer a valid `FrozenTable` from an inline `.values schema rows` node,
picking the first non-null unique column as the lookup key. -/
def inferFrozenValues (schema : Schema) (rows : Table) : Option FrozenTable :=
  (List.range schema.length).findSome? fun keyCol =>
    let ft : FrozenTable := ⟨"", schema, rows, keyCol, none⟩
    if ft.isValid then some ft else none

/-- Snapshot-bound specialization of `.project es (.join .inner p i child)` when `child`
is a scan matching `cat`. -/
def frozenJoinApply (cat : FrozenCatalog) (maxRows : Nat := 64) (g : Graph) (n : Node) :
    Replacement :=
  match n with
  | .project es idx =>
    match prior g idx with
    | .join .inner p i j =>
      match frozenWidthAt g i, prior g j with
      | some wl, .scan name =>
        match cat.lookup name maxRows with
        | some ft => (trySpecializeJoin ft es p i wl).getD (.keep n)
        | none => .keep n
      | some wl, .values schema rows =>
        match inferFrozenValues schema rows with
        | some ft => (trySpecializeJoin ft es p i wl).getD (.keep n)
        | none => .keep n
      | _, _ => .keep n
    | _ => .keep n
  | _ => .keep n

theorem frozenJoinApply_sound {cat : FrozenCatalog} {db : DB} (hm : cat.Matches db)
    (maxRows : Nat := 64) (g : Graph) (n : Node) :
    (frozenJoinApply cat maxRows g n).result db g = n.exec db (read (tables db g)) := by
  cases n with
  | project es idx =>
    dsimp only [frozenJoinApply]
    have hidx : read (tables db g) idx = (prior g idx).exec db (read (tables db g)) :=
      (prior_exec db g idx).symm
    cases hpi : prior g idx with
    | join k p i j =>
      rw [hpi] at hidx
      cases k with
      | inner =>
        dsimp only
        have hj : read (tables db g) j = (prior g j).exec db (read (tables db g)) :=
          (prior_exec db g j).symm
        cases hw : frozenWidthAt g i with
        | none => rfl
        | some wl =>
          cases hpj : prior g j with
          | scan name =>
            rw [hpj] at hj
            dsimp only
            cases hl : cat.lookup name maxRows with
            | none => rfl
            | some ft =>
              obtain ⟨hmem, hname, _, _⟩ := FrozenCatalog.lookup_spec hl
              dsimp only
              cases htry : trySpecializeJoin ft es p i wl with
              | none => rfl
              | some rep =>
                dsimp only [Option.getD]
                rw [trySpecializeJoin_sound db g ft es p i wl rep hw htry]
                change _ = (read (tables db g) idx).map (SummonDB.project es)
                rw [hidx]
                change _ = (joinRows .inner p (read (tables db g) i) (read (tables db g) j)).map (SummonDB.project es)
                rw [hj]
                simp only [Node.exec, ← hname, hm ft hmem]
          | values schema rows =>
            rw [hpj] at hj
            dsimp only
            cases hinf : inferFrozenValues schema rows with
            | none => rfl
            | some ft =>
              have hrows : ft.rows = rows := by
                unfold inferFrozenValues at hinf
                rcases List.exists_of_findSome?_eq_some hinf with ⟨c, _, hc⟩
                dsimp only at hc
                split at hc
                · simp at hc; subst hc; rfl
                · cases hc
              dsimp only
              cases htry : trySpecializeJoin ft es p i wl with
              | none => rfl
              | some rep =>
                simp only [Option.getD]
                rw [trySpecializeJoin_sound db g ft es p i wl rep hw htry]
                change _ = (read (tables db g) idx).map (SummonDB.project es)
                rw [hidx]
                change _ = (joinRows .inner p (read (tables db g) i) (read (tables db g) j)).map (SummonDB.project es)
                rw [hj]
                simp only [Node.exec, hrows]
          | _ => rfl
      | _ => rfl
    | _ => rfl
  | _ => rfl

/-- Rebuild a DAG using snapshot-bound frozen join specialization (`db name = frozen.rows`). -/
def frozenJoinRebuild (cat : FrozenCatalog) (maxRows : Nat := 64) : Graph → Rebuild
  | [] => ⟨[], id⟩
  | n :: g =>
    let b := frozenJoinRebuild cat maxRows g
    let node := n.mapRefs b.translate
    b.prepend (frozenJoinApply cat maxRows b.graph node)

theorem frozenJoinRebuild_correct {cat : FrozenCatalog} {db : DB} (hm : cat.Matches db)
    (maxRows : Nat := 64) (g : Graph) (i : Nat) :
    let b := frozenJoinRebuild cat maxRows g
    read (tables db b.graph) (b.translate i) = read (tables db g) i := by
  induction g generalizing i with
  | nil => rfl
  | cons n g ih =>
    let b := frozenJoinRebuild cat maxRows g
    let node := n.mapRefs b.translate
    let a := frozenJoinApply cat maxRows b.graph node
    cases i with
    | succ i =>
      change read (tables db (a.nodes ++ b.graph)) (b.translate i + a.nodes.length) =
        read (tables db g) i
      rw [read_append db a.nodes b.graph (b.translate i)]
      exact ih i
    | zero =>
      change a.result db b.graph = n.exec db (read (tables db g))
      rw [frozenJoinApply_sound hm maxRows b.graph node, mapRefs_exec]
      exact exec_congr db n _ _ (fun j _ => ih j)

/-- Full snapshot-bound frozen dimension pass (join specialization + scan expansion). -/
def frozenSpecialize (cat : FrozenCatalog) (maxRows : Nat := 64) (g : Graph) : Graph :=
  let b := frozenJoinRebuild cat maxRows g
  frozenScanGraph cat maxRows (b.graph.drop (b.translate 0))

theorem frozenSpecialize_sound {cat : FrozenCatalog} {db : DB} (hm : cat.Matches db)
    (maxRows : Nat := 64) (g : Graph) :
    eval db (frozenSpecialize cat maxRows g) = eval db g := by
  unfold frozenSpecialize
  dsimp only
  rw [frozenScanGraph_eval hm maxRows, read_drop]
  exact frozenJoinRebuild_correct hm maxRows g 0

/-- Unconditional `Expansion` specializing `.project es (.join .inner p i (.values s rows))`
into filter / IN-list + guarded-CASE / `Builtin.lookup` with zero database assumptions. -/
def valuesJoinSpecializeExpansion : Expansion where
  apply g n := match n with
    | .project es idx =>
      match prior g idx with
      | .join .inner p i j =>
        match frozenWidthAt g i, prior g j with
        | some wl, .values schema rows =>
          match inferFrozenValues schema rows with
          | some ft => (trySpecializeJoin ft es p i wl).getD (.keep n)
          | none => .keep n
        | _, _ => .keep n
      | _ => .keep n
    | _ => .keep n
  sound := by
    intro db g n
    cases n with
    | project es idx =>
      dsimp only
      have hidx : read (tables db g) idx = (prior g idx).exec db (read (tables db g)) :=
        (prior_exec db g idx).symm
      cases hpi : prior g idx with
      | join k p i j =>
        rw [hpi] at hidx
        cases k with
        | inner =>
          dsimp only
          have hj : read (tables db g) j = (prior g j).exec db (read (tables db g)) :=
            (prior_exec db g j).symm
          cases hw : frozenWidthAt g i with
          | none => rfl
          | some wl =>
            cases hpj : prior g j with
            | values schema rows =>
              rw [hpj] at hj
              dsimp only
              cases hinf : inferFrozenValues schema rows with
              | none => rfl
              | some ft =>
                have hrows : ft.rows = rows := by
                  unfold inferFrozenValues at hinf
                  rcases List.exists_of_findSome?_eq_some hinf with ⟨c, _, hc⟩
                  dsimp only at hc
                  split at hc
                  · simp at hc; subst hc; rfl
                  · cases hc
                dsimp only
                cases htry : trySpecializeJoin ft es p i wl with
                | none => rfl
                | some rep =>
                  simp only [Option.getD]
                  rw [trySpecializeJoin_sound db g ft es p i wl rep hw htry]
                  change _ = (read (tables db g) idx).map (SummonDB.project es)
                  rw [hidx]
                  change _ = (joinRows .inner p (read (tables db g) i) (read (tables db g) j)).map (SummonDB.project es)
                  rw [hj]
                  simp only [Node.exec, hrows]
            | _ => rfl
        | _ => rfl
      | _ => rfl
    | _ => rfl

def valuesJoinSpecializePass : Pass :=
  valuesJoinSpecializeExpansion.toPass "access.frozen-values"

/-- Unconditional optimizer rule for inline `values` dimension specialization. -/
def valuesJoinSpecializeRule : Rule :=
  Rule.ofExpansion
    ⟨"access.frozen-values", "access", cleanupPhases, 39,
     fun | .project .. => true | _ => false⟩
    valuesJoinSpecializeExpansion

end SummonDB.DAG
