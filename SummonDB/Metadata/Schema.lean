import SummonDB.DAG.MultiRoot
import SummonDB.DAG.Traversal

namespace SummonDB

private def atomType (xs : List Atom) : Option ScalarType := do
  let t := (xs.find? (· != .null)).map Atom.kind |>.getD .null
  guard (xs.all t.accepts)
  return t

def Cell.type? : Cell → Option DataType
  | .scalar x => some (.scalar x.kind)
  | .array xs => (atomType xs).map DataType.array
  | .record fs => some (.record (fs.map fun (n,x) => (n,x.kind)))
  | .map es => do return .map (← atomType (es.map Prod.fst)) (← atomType (es.map Prod.snd))

def Expr.type? (s : Schema) : Expr → Option DataType
  | .col i => s[i]?
  | .lit x => x.type?
  | .abs a => do
    guard ((← a.type? s).compatible .number)
    return .number
  | .add a b | .mul a b => do
    guard ((← a.type? s).compatible .number && (← b.type? s).compatible .number)
    return .number

def Pred.validFor (s : Schema) : Pred → Bool
  | .const _ | .unknown => true
  | .isNull x => (x.type? s).isSome
  | .neg p => p.validFor s
  | .and p q | .or p q => p.validFor s && q.validFor s
  | .eq a b | .notDistinct a b => (a.type? s).any fun t => (b.type? s).any t.compatible
  | .gt a b => (a.type? s).any fun t =>
    (b.type? s).any fun u => t.compatible u && t.ordered && u.ordered

def Schema.sortable (s : Schema) (keys : List SortKey) :=
  keys.all fun k => s[k.col]?.any DataType.ordered

def AggCall.validFor (s : Schema) (a : AggCall) : Bool :=
  a.filter.validFor s && s.sortable a.order && match a.fn with
  | .count => !a.distinct
  | .countExpr e => (e.type? s).isSome
  | .min e | .max e | .sum e | .avg e => (e.type? s).any (·.compatible .number)

private def orderedBounds {α : Type} [LE α] [DecidableLE α] (a b : Option α) :=
  a.all fun x => b.all fun y => decide (x ≤ y)

def WindowFn.type? (s : Schema) (order : List SortKey) : WindowFn → Option DataType
  | .lag c _ x | .lead c _ x => do
    let t ← s[c]?
    guard (t.accepts x)
    return t
  | .rowNumber | .rank | .denseRank => some .number
  | .aggregate call frame => do
    guard (call.validFor s)
    match frame with
    | .rows a b => guard (orderedBounds a b)
    | .range a b =>
      guard (orderedBounds a b)
      if a.any (· != 0) || b.any (· != 0) then
        guard (order.length == 1 && order.all (fun k => s[k.col]? == some .number))
    return .number

def JoinKind.output? (l r : Schema) (k : JoinKind) (p : Pred) : Option Schema := do
  guard (p.validFor (l ++ r))
  match k with
  | .semi | .anti => return l
  | .left w => guard (w == r.length)
  | .right w => guard (w == l.length)
  | .full a b => guard (a == l.length && b == r.length)
  | .inner => pure ()
  return l ++ r

def Distribution.validFor (s : Schema) : Distribution → Bool
  | .hash cols => s.inBounds cols
  | _ => true

namespace DAG

set_option maxHeartbeats 1000000 in
def Node.schema (sources : Schemas) (get : Nat → Option Schema) : Node → Option Schema
  | .scan name => sources name
  | .values s t => do guard (t.all s.accepts); return s
  | .tableFunctionScan (.series _ _ step) => do guard (step != 0); return [.number]
  | .project es i => do es.mapM (Expr.type? (← get i))
  | .calc p es i => do
    let s ← get i
    guard (p.validFor s)
    es.mapM (Expr.type? s)
  | .filter p i => do
    let s ← get i
    guard (p.validFor s)
    return s
  | .join k p i j => do k.output? (← get i) (← get j) p
  | .correlate k p _ i j => do
    match k with
    | .right _ | .full _ _ => none
    | _ => k.output? (← get i) (← get j) p
  | .window w i => do
    let s ← get i
    guard (s.inBounds w.partitionBy && s.sortable w.order)
    return s ++ (← w.functions.mapM (WindowFn.type? s w.order))
  | .aggregate a i => do
    let s ← get i
    let keys ← a.keys.mapM (Expr.type? s)
    guard (a.sets.all (fun sets => sets.all (Schema.inBounds keys)) && a.calls.all (AggCall.validFor s))
    return keys ++ List.replicate a.calls.length .number
  | .sort ks _ _ i => do
    let s ← get i
    guard (s.sortable ks)
    return s
  | .exchange d i => do
    let s ← get i
    guard (d.validFor s)
    return s
  | .sortExchange d ks i => do
    let s ← get i
    guard (d.validFor s && s.sortable ks)
    return s
  | .union _ i j | .minus _ i j | .intersect _ i j => do
    let s ← get i
    guard (s == (← get j))
    return s
  | .uncollect c ord i => do
    let typ ← (← get i)[c]?
    let extra := if ord then [DataType.number] else []
    match typ with
    | .map k v => return [.scalar k, .scalar v] ++ extra
    | .array k => return [.scalar k] ++ extra
    | _ => none
  | .snapshot a b t i => do
    let s ← get i
    let k ← s[a]?
    guard (k.ordered && k.accepts t && s[b]? == some k && t != .null)
    return s
  | .tableSpool i => get i
  | .matchRows ps i => do
    let s ← get i
    guard (!ps.isEmpty && ps.all (Pred.validFor s))
    return (List.replicate ps.length s).flatten
  | .repeatUnion spec i j => do
    let s ← get i
    let both := s ++ (← get j)
    guard (spec.condition.validFor both && spec.project.mapM (Expr.type? both) == some s)
    return s
  | .asofJoin spec i j => do
    let l ← get i
    let r ← get j
    let t ← l[spec.leftTime]?
    guard (spec.condition.validFor (l ++ r) && t.ordered && r[spec.rightTime]? == some t)
    guard (spec.rightWidth.all (· == r.length))
    return l ++ r
  | .tableModify name op i => do
    let s ← sources name
    guard (s == (← get i))
    match op with
    | .update p es => guard (p.validFor s && es.mapM (Expr.type? s) == some s)
    | _ => pure ()
    return s

@[simp] def checkedSchemasFrom (g : Graph) (schemas : List (Option Schema)) :
    Option (List (Option Schema)) := do
  guard (valid g)
  guard (schemas.all Option.isSome)
  return schemas

def checkedSchemas (sources : Schemas) (g : Graph) : Option (List (Option Schema)) :=
  checkedSchemasFrom g (tabulate (Node.schema sources) g)

def validate (sources : Schemas) (g : Graph) : Option Schema := do
  read (← checkedSchemas sources g) 0

theorem validate_valid (s : Schemas) (g : Graph) (t : Schema) (h : validate s g = some t) :
    valid g := by
  cases hv : valid g
  · unfold validate checkedSchemas checkedSchemasFrom at h
    rw [hv] at h
    contradiction
  · rfl

namespace MultiRoot

def validate (sources : Schemas) (m : MultiRoot) : Option (List Schema) := do
  let schemas ← checkedSchemas sources m.graph
  m.roots.mapM (read schemas)

theorem validate_valid {sources : Schemas} {m : MultiRoot} {ss : List Schema}
    (h : m.validate sources = some ss) : m.valid := by
  unfold validate checkedSchemas checkedSchemasFrom at h
  cases hv : DAG.valid m.graph <;> cases hs : (tabulate (Node.schema sources) m.graph).all Option.isSome <;>
    simp [hv, hs, guard, failure, -List.all_eq_true] at h
  simp only [valid, hv, Bool.true_and, List.all_eq_true, decide_eq_true_eq]
  intro i hi
  generalize he : tabulate (Node.schema sources) m.graph = ts at h
  have hm : ∀ rs : List Nat, ∀ ys, rs.mapM (read ts) = some ys → i ∈ rs → i < ts.length := by
    intro rs
    induction rs with
    | nil => simp
    | cons j rs ih =>
      intro ys hy hi
      cases hj : read ts j with
      | none => simp [List.mapM_cons, hj] at hy
      | some a =>
        rcases List.mem_cons.mp hi with rfl | hi
        · by_contra! hbad
          simp [read, List.getElem?_eq_none hbad] at hj
        · cases ht : rs.mapM (read ts) with
          | none => simp [List.mapM_cons, hj, ht] at hy
          | some b => exact ih _ ht hi
  have ht := hm m.roots ss h hi
  rw [← he, tabulate_length] at ht
  exact ht

end MultiRoot
end DAG
end SummonDB
