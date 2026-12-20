import SummonDB.Stream.Updates
import SummonDB.Physical.Join.EquiIndex
import SummonDB.Metadata.Ordering.TopK

namespace SummonDB.Stream.Serving
open Physical

namespace CountVM

inductive Op where
  | predicate (p : Pred)
  | loadWeight
  | addIfTrue

structure Registers where
  selected : Bool := false
  weight : Int := 0
  total : Int := 0

def execute (row : Change) (reg : Registers) : Op → Registers
  | .predicate p => {reg with selected := test p row.row}
  | .loadWeight => {reg with weight := row.weight}
  | .addIfTrue => {reg with total := reg.total + if reg.selected then reg.weight else 0}

def compile (p : Pred) : List Op := [.predicate p, .loadWeight, .addIfTrue]

def applyBatch (code : List Op) (start : Int) (batch : Delta) : Int :=
  batch.foldl (fun acc row => (code.foldl (execute row) {total := acc}).total) start

theorem applyBatch_eq (p : Pred) (start : Int) (batch : Delta) :
    applyBatch (compile p) start batch = start + Delta.aggCount p batch := by
  induction batch generalizing start with
  | nil => simp [applyBatch, Delta.aggCount]
  | cons x xs ih =>
    change applyBatch (compile p) (start + if test p x.row then x.weight else 0) xs = _
    rw [ih]
    simp [Delta.aggCount, add_assoc]

end CountVM

structure BranchCounts where
  left : Table
  right : Table
  pred : Pred
  first : Nat
  second : Nat
  first_eq : first = (left.filter (test pred)).length
  second_eq : second = (right.filter (test pred)).length

def BranchCounts.build (left right : Table) (pred : Pred) : BranchCounts :=
  ⟨left, right, pred, (left.filter (test pred)).length, (right.filter (test pred)).length, rfl, rfl⟩

def BranchCounts.result (s : BranchCounts) (p : Pred) (t : Table) :
    Option {x : Cell // x = (AggCall.mk .count false p []).run t} :=
  if h : p = s.pred ∧ t = s.left ++ s.right then
    some ⟨.num (s.first + s.second : Nat), by
      rw [h.1, h.2, s.first_eq, s.second_eq]
      simp [AggCall.run, Aggregate.eval, orderRows, count, List.filter_append]⟩
  else none

inductive ChildStorage where
  | single (r : Row)
  | packed (rows : Array Row)
  | flat (rows : Table)

def ChildStorage.read : ChildStorage → Table
  | .single r => [r]
  | .packed rows => rows.toList
  | .flat rows => rows

def pack (limit : Nat) (t : Table) : ChildStorage :=
  match t with
  | [r] => .single r
  | other => if other.length ≤ limit then .packed other.toArray else .flat other

theorem read_pack (limit : Nat) (t : Table) : (pack limit t).read = t := by
  cases t with
  | nil => simp [pack, ChildStorage.read]
  | cons r rs =>
    cases rs with
    | nil => rfl
    | cons x xs =>
      simp only [pack]
      split <;> simp [ChildStorage.read]

def byKey (col : Nat) (r : Row) := some (Row.atCol r col)

structure Parents where
  rows : Table
  col : Nat
  get : Cell → ChildStorage
  valid : ∀ k, (get k).read = rows.filter (fun r => Row.atCol r col == k)

private def layouts (index : HashIndex Cell) (limit : Nat) :
    List Cell → (k : Cell) → {store : ChildStorage // store.read = index.lookup k}
  | [] => fun k => ⟨.flat (index.lookup k), rfl⟩
  | key :: rest =>
    let next := layouts index limit rest
    let store := pack limit (index.lookup key)
    fun k => if h : key = k then
      ⟨store, (read_pack limit (index.lookup key)).trans (congrArg index.lookup h)⟩
    else next k

def Parents.build (col limit : Nat) (t : Table) : Parents :=
  let index := HashIndex.build (byKey col) t
  let groups := layouts index limit (t.map (fun r => Row.atCol r col)).eraseDups
  ⟨t, col, fun k => (groups k).val, by
    intro k
    rw [(groups k).property]
    have hx : index.Matches (byKey col) t := HashIndex.build_matches _ _
    rw [hx k]
    apply List.filter_congr
    intro r _
    apply Bool.eq_iff_iff.mpr
    simp [byKey]⟩

def Parents.select (s : Parents) (p : Pred) (t : Table) :
    Option {out : Table // out = t.filter (test p)} :=
  match p with
  | .eq (.col i) (.lit k) =>
    if h : i = s.col ∧ t = s.rows ∧ k ≠ Cell.null then
      some ⟨(s.get k).read, by
        rw [s.valid, h.1, h.2.1]
        apply List.filter_congr
        intro r _
        by_cases hr : Row.atCol r s.col = Cell.null
        · simp [test, Pred.eval, Expr.eval, Cell.sqlEq, Truth.accept, hr, Ne.symm h.2.2]
        · simp [test, Pred.eval, Expr.eval, Cell.sqlEq, Truth.accept, hr, h.2.2, beq_eq_decide]⟩
    else none
  | _ => none


def parentEq : Pred := .eq (.col 0) (.col 1)

def Parents.children (s : Parents) (a : Row) :=
  let key := Row.atCol a 0
  if key = .null then [] else (s.get key).read

theorem Parents.children_eq (s : Parents) (a : Row) (hc : s.col = 0)
    (ha : a = [Row.atCol a 0]) :
    s.children a = s.rows.filter (fun b => test parentEq (a ++ b)) := by
  let k := Row.atCol a 0
  change (if k = .null then [] else (s.get k).read) = _
  conv => rhs; rw [ha]
  change _ = s.rows.filter (fun b => Truth.accept (Cell.sqlEq k (Row.atCol b 0)))
  by_cases hn : k = .null
  · simp [hn, Cell.sqlEq, Truth.accept]
  rw [if_neg hn, s.valid, hc]
  apply List.filter_congr
  intro r _
  by_cases hr : Row.atCol r 0 = .null
  · simp [Cell.sqlEq, Truth.accept, hr, Ne.symm hn, hn]
  · simp [Cell.sqlEq, Truth.accept, hn, hr, beq_eq_decide, eq_comm]

def Parents.correlated (s : Parents) (kind : JoinKind) (p : Pred) (l r : Table) :
    Option {out : Table // out = joinRows kind p l r} :=
  if h : p = parentEq ∧ r = s.rows ∧ s.col = 0 ∧ ∀ a ∈ l, a = [Row.atCol a 0] then
    match kind with
    | .semi =>
      some ⟨l.filter (fun a => !(s.children a).isEmpty), by
        rw [h.1, h.2.1]
        apply List.filter_congr
        intro a ha
        rw [s.children_eq a h.2.2.1 (h.2.2.2 a ha)]; rfl⟩
    | .anti =>
      some ⟨l.filter (fun a => (s.children a).isEmpty), by
        rw [h.1, h.2.1]
        apply List.filter_congr
        intro a ha
        rw [s.children_eq a h.2.2.1 (h.2.2.2 a ha)]; rfl⟩
    | _ => none
  else none

def Parents.fk (s : Parents) (p : Pred) (l r : Table) :
    Option {out : Table // out = joinRows .inner p l r} :=
  if h : p = parentEq ∧ r = s.rows ∧ s.col = 0 ∧
      ∀ a ∈ l, a = [Row.atCol a 0] ∧ s.children a = [a] then
    some ⟨l.map (fun a => a ++ a), by
      rw [h.1, h.2.1, ← nestedLoopInnerJoin_eq_joinRows]
      have he : ∀ a ∈ l, (s.rows.filter (fun b => test parentEq (a ++ b))) = [a] := by
        intro a ha
        rw [← s.children_eq a h.2.2.1 (h.2.2.2 a ha).1]
        exact (h.2.2.2 a ha).2
      unfold nestedLoopInnerJoin
      clear h
      induction l with
      | nil => rfl
      | cons a xs ih =>
        rw [List.map_cons, List.flatMap_cons, he a (by simp), ← ih (fun x hx => he x (by simp [hx]))]; rfl⟩
  else none

def simplifyEdge (key target different : Expr) : Pred :=
  .and (.eq key target) (.or (.neg (.eq key different)) (.neg (.eq key target)))

theorem dropDead (a b d : Expr) (r : Row) :
    test (simplifyEdge a b d) r =
    test (.and (.eq a b) (.neg (.eq a d))) r := by
  simp only [simplifyEdge, test_and]
  unfold test
  simp only [Pred.eval]
  rcases (a.eval r).sqlEq (b.eval r) with _ | (_ | _) <;>
    rcases (a.eval r).sqlEq (d.eval r) with _ | (_ | _) <;> decide

theorem sameParam (a b : Expr) (k : Cell) (r : Row) :
    test (.and (.eq a (.lit k)) (.eq b (.lit k))) r =
      test (.and (.eq a (.lit k)) (.eq a b)) r := by
  simp only [test_and]
  by_cases ha : a.eval r = k
  · rw [test_eq_comm a b r]
    simp only [test, Pred.eval, Expr.eval, ha]
  · have he : test (.eq a (.lit k)) r = false := by
      simp only [test, Pred.eval, Expr.eval, Cell.sqlEq]
      split <;> simp [Truth.accept, ha]
    simp [he]

def rewrite (p : Pred) : Option {q : Pred // ∀ r, test q r = test p r} :=
  match p with
  | .and (.eq a (.lit k)) (.eq b (.lit j)) =>
    if h : j = k then some ⟨.and (.eq a (.lit k)) (.eq a b),
      fun r => by rw [h]; exact (sameParam a b k r).symm⟩
    else none
  | .and (.eq a b) (.or (.neg (.eq x d)) (.neg (.eq y z))) =>
    if h : x = a ∧ y = a ∧ z = b then
      some ⟨.and (.eq a b) (.neg (.eq a d)), fun r => by
        rw [h.1, h.2.1, h.2.2]
        exact (dropDead a b d r).symm⟩
    else none
  | _ => none

def indexedRewrite (schema : Schema) (p : Pred) (l r : Table) :
    Option {out : Table // out = joinRows .inner p l r} := do
  let q ← rewrite p
  if h : l.all schema.accepts then
    some ⟨indexedEquiInnerJoin (extractEquiSpec schema.length q.val) l r, by
      rw [indexedEquiInnerJoin_extract_eq_joinRows schema.length q.val l r
        (schema_accepts_length _ _ h)]
      apply List.filter_congr
      exact fun row _ => q.property row⟩
  else none



def calcChanges (p : Pred) (es : List Expr) (d : Delta) : Table :=
  (Delta.project es (Delta.filterPred p d)).flatMap Change.replicateRow

private theorem replicate_calc (p : Pred) (es : List Expr) (r : Row) (n : Nat) :
    (((List.replicate n r).filter (test p)).map (project es)) =
      if test p r then List.replicate n (project es r) else [] := by
  induction n with
  | zero => simp
  | succ n ih =>
    cases h : test p r <;>
      simp only [List.replicate_succ, List.filter_cons, h, Bool.false_eq_true, ↓reduceIte,
        List.map_cons, ih]

theorem calcChanges_eq (p : Pred) (es : List Expr) (d : Delta) :
    calcChanges p es d =
      (((d.flatMap Change.replicateRow).filter (test p)).map (project es)) := by
  induction d with
  | nil => rfl
  | cons x xs ih =>
    have hc : calcChanges p es (x :: xs) =
        (if test p x.row then List.replicate x.weight.toNat (project es x.row) else []) ++
          calcChanges p es xs := by
      cases h : test p x.row <;>
        simp [calcChanges, Delta.project, Delta.filterPred, h, Change.replicateRow]
    rw [hc, ih, List.flatMap_cons, List.filter_append, List.map_append]
    exact congrArg (fun a => a ++ ((xs.flatMap Change.replicateRow).filter (test p)).map (project es))
      (replicate_calc p es x.row x.weight.toNat).symm

structure Materialized where
  left : Table
  right : Table
  pred : Pred
  rows : Table
  valid : rows = joinRows .inner pred left right

def Materialized.build (p : Pred) (l r : Table) : Materialized :=
  ⟨l, r, p, joinRows .inner p l r, rfl⟩

def Materialized.choose (p : Pred) (l r : Table) (consumers updateRate : Nat)
    (volatileLookup : Bool) (upsertKeys : List Expr) : Option Materialized :=
  if (volatileLookup && upsertKeys.isEmpty) ||
      (consumers > 1 && consumers * l.length * r.length >
        (l.length + r.length) * updateRate + l.length * r.length) then
    some (Materialized.build p l r)
  else none

def Materialized.serve (s : Materialized) (p : Pred) (l r : Table) :
    Option {out : Table // out = joinRows .inner p l r} := do
  if h : l = s.left ∧ r = s.right then
    if hp : p = s.pred then
      some ⟨s.rows, by rw [h.1, h.2, hp]; exact s.valid⟩
    else
      match p with
      | .and base extra =>
        if hb : base = s.pred then
          some ⟨s.rows.filter (test extra), by
            rw [s.valid, h.1, h.2, hb]
            simp only [joinRows, List.filter_filter]
            apply List.filter_congr
            intro x _
            simp [test_and, Bool.and_comm]⟩
        else none
      | _ => none
  else none

private theorem appendJoin (p : Pred) (a b r : Table) :
    joinRows .inner p (a ++ b) r = joinRows .inner p a r ++ joinRows .inner p b r := by
  simp [joinRows, List.flatMap_append, List.filter_append]

def Materialized.append (s : Materialized) (schema : Schema) (delta : Table)
    (idx : EquiIndex) (hi : idx.Matches s.right) : Materialized :=
  let spec := extractEquiSpec schema.length s.pred
  let ready := !spec.rightCols.isEmpty && delta.length + idx.bucketCount < delta.length * s.right.length
  if h : ready ∧ idx.cols = spec.rightCols ∧ delta.all schema.accepts then
    ⟨s.left ++ delta, s.right, s.pred, s.rows ++ idx.probeInner spec delta, by
      rw [appendJoin, s.valid, idx.probeInner_extract_eq_joinRows schema.length s.pred
        delta s.right h.2.1 hi (schema_accepts_length _ _ h.2.2)]⟩
  else
    ⟨s.left ++ delta, s.right, s.pred, s.rows ++ joinRows .inner s.pred delta s.right,
      by rw [appendJoin, s.valid]⟩

end SummonDB.Stream.Serving
