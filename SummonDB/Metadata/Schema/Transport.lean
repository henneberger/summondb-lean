import SummonDB.Metadata.Schema
import SummonDB.Metadata.Lineage.Projection

namespace SummonDB

/-!
# Certified Schema Transport

Provides reusable schema-transport theorems for rewrite infrastructure (owner 06) and
projection/predicate rules (owner 08):
1. Expression and predicate type/validity transport through `Lineage.projection` (`Expr.substCols`).
   Note: out-of-bounds `col i` maps to `.lit .null` under `Expr.substCols` (which has type
   `some (.scalar .null)` rather than `none`), so the exact soundness direction transports
   well-typed expressions (`e.type? s' = some t`) and valid predicates (`p.validFor s' = true`).
2. Local congruence of `Node.schema` over `Node.refs`.
-/

private theorem mapM_getElem?_some {α β : Type} {f : α → Option β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys →
      ∀ {i : Nat}, (xs[i]?.bind f) = ys[i]?
  | [], ys, h, i => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; simp
  | x :: xs, ys, h, i => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def] at h
    cases hx : f x with
    | none => simp [hx] at h
    | some y =>
      cases hxs : xs.mapM f with
      | none => simp [hx, hxs] at h
      | some rest =>
        rw [hx, hxs] at h; cases h
        cases i with
        | zero => simp [hx]
        | succ k => exact mapM_getElem?_some hxs

/-- Substituting a well-typed projection `es` (with output schema `s'`) into a well-typed
expression `e` preserves its inferred `DataType`. -/
theorem Expr.type?_substCols {s s' : Schema} {es : List Expr}
    (ht : es.mapM (Expr.type? s) = some s') {e : Expr} {t : DataType}
    (he : e.type? s' = some t) :
    (e.substCols es).type? s = some t := by
  induction e generalizing t with
  | lit v => exact he
  | col i =>
    simp only [Expr.type?] at he
    have hget := mapM_getElem?_some ht (i := i)
    rw [he] at hget
    cases hes : es[i]? with
    | none => simp [hes] at hget
    | some e' =>
      simp only [hes, Option.bind_some] at hget
      simpa [Expr.substCols, hes] using hget
  | abs a ih =>
    simp only [Expr.type?, Option.bind_eq_bind] at he
    cases ha : a.type? s' with
    | none => simp [ha] at he
    | some ta =>
      rw [ha] at he
      simp only [Expr.substCols, Expr.type?, ih ha]
      exact he
  | add a b iha ihb =>
    simp only [Expr.type?, Option.bind_eq_bind] at he
    cases ha : a.type? s' with
    | none => simp [ha] at he
    | some ta =>
      cases hb : b.type? s' with
      | none => simp [ha, hb] at he
      | some tb =>
        rw [ha, hb] at he
        simp only [Expr.substCols, Expr.type?, iha ha, ihb hb]
        exact he
  | call builtin a b iha ihb =>
    simp only [Expr.type?, Option.bind_eq_bind] at he
    cases ha : a.type? s' with
    | none => simp [ha] at he
    | some ta =>
      cases hb : b.type? s' with
      | none => simp [ha, hb] at he
      | some tb =>
        rw [ha, hb] at he
        simp only [Expr.substCols, Expr.type?, iha ha, ihb hb]
        exact he
  | mul a b iha ihb =>
    simp only [Expr.type?, Option.bind_eq_bind] at he
    cases ha : a.type? s' with
    | none => simp [ha] at he
    | some ta =>
      cases hb : b.type? s' with
      | none => simp [ha, hb] at he
      | some tb =>
        rw [ha, hb] at he
        simp only [Expr.substCols, Expr.type?, iha ha, ihb hb]
        exact he

/-- Transporting a valid predicate backwards through a well-typed projection preserves validity. -/
theorem Pred.validFor_substCols {s s' : Schema} {es : List Expr}
    (ht : es.mapM (Expr.type? s) = some s') {p : Pred}
    (hp : p.validFor s' = true) :
    (p.mapExpr (Expr.substCols es)).validFor s = true := by
  induction p with
  | const _ | unknown => rfl
  | isNull a =>
    simp only [Pred.validFor, Option.isSome_iff_exists] at hp
    rcases hp with ⟨t, ht'⟩
    simp [Pred.mapExpr, Pred.validFor, Expr.type?_substCols ht ht']
  | neg p ih => exact ih hp
  | and p q ihp ihq | or p q ihp ihq =>
    simp only [Pred.validFor, Bool.and_eq_true] at hp
    simp [Pred.mapExpr, Pred.validFor, ihp hp.1, ihq hp.2]
  | eq a b | notDistinct a b =>
    simp only [Pred.validFor] at hp
    cases ha : a.type? s' with
    | none => simp [ha] at hp
    | some ta =>
      cases hb : b.type? s' with
      | none => simp [ha, hb] at hp
      | some tb =>
        simp only [ha, hb, Option.any_some] at hp
        simp [Pred.mapExpr, Pred.validFor, Expr.type?_substCols ht ha, Expr.type?_substCols ht hb, hp]
  | gt a b =>
    simp only [Pred.validFor] at hp
    cases ha : a.type? s' with
    | none => simp [ha] at hp
    | some ta =>
      cases hb : b.type? s' with
      | none => simp [ha, hb] at hp
      | some tb =>
        simp only [ha, hb, Option.any_some] at hp
        simp [Pred.mapExpr, Pred.validFor, Expr.type?_substCols ht ha, Expr.type?_substCols ht hb, hp]

/-- Schema transport directly over `Lineage.projection`: pulling a predicate `p` through a
well-typed projection `es` preserves `Pred.validFor`. -/
theorem Lineage.projection_validFor {s s' : Schema} {es : List Expr}
    (ht : es.mapM (Expr.type? s) = some s') {p : Pred}
    (hp : p.validFor s' = true) :
    ((Lineage.projection es).predicate p).validFor s = true :=
  Pred.validFor_substCols ht hp

namespace DAG

/-- Local congruence of `Node.schema`: node schema inference depends only on `n.refs`. -/
theorem Node.schema_congr (sources : Schemas) (n : Node) (a b : Nat → Option Schema)
    (h : ∀ i ∈ n.refs, a i = b i) :
    n.schema sources a = n.schema sources b := by
  cases n with
  | scan _ | values _ _ => rfl
  | tableFunctionScan fn => cases fn <;> rfl
  | filter _ i | project _ i | «calc» _ _ i | aggregate _ i | sort _ _ _ i
  | window _ i | exchange _ i | sortExchange _ _ i | uncollect _ _ i
  | snapshot _ _ _ i | tableSpool i | matchRows _ i | tableModify _ _ i =>
    dsimp only [Node.schema]
    rw [h i (.head _)]
  | join _ _ i j | union _ i j | intersect _ i j | minus _ i j
  | correlate _ _ _ i j | repeatUnion _ i j | asofJoin _ i j =>
    dsimp only [Node.schema]
    rw [h i (.head _), h j (.tail _ (.head _))]

end DAG
end SummonDB
