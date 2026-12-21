import SummonDB.Rewrite.Registry.Core
import SummonDB.Metadata.Lineage.Projection

namespace SummonDB

/-- Structural AST size of a scalar expression, used by growth guards and measurements. -/
def Expr.size : Expr → Nat
  | .lit _ | .col _ => 1
  | .abs x => 1 + x.size
  | .add a b | .mul a b | .call _ a b => 1 + a.size + b.size

/-- Structural AST size of a predicate, used by growth guards and measurements. -/
def Pred.size : Pred → Nat
  | .const _ | .unknown => 1
  | .isNull a => 1 + a.size
  | .notDistinct a b | .gt a b | .eq a b => 1 + a.size + b.size
  | .and a b | .or a b => 1 + a.size + b.size
  | .neg p => 1 + p.size

/-- Total AST size of a list of projection expressions. -/
def exprListSize (es : List Expr) : Nat :=
  es.foldl (fun acc e => acc + e.size) 0

/-- Growth guard bounding composed expression/predicate AST size to prevent blowup
when a projection duplicates references to large upstream expressions. -/
structure GrowthGuard where
  maxTotalSize : Nat := 64
  maxFactor : Nat := 2
  slack : Nat := 4
  deriving Repr, DecidableEq

def GrowthGuard.allows (g : GrowthGuard) (beforeSize afterSize : Nat) : Bool :=
  decide (afterSize ≤ g.maxTotalSize) && decide (afterSize ≤ beforeSize * g.maxFactor + g.slack)

namespace ProjectionCompose

/-! ## Certified Lineage Composition Lemmas -/

/-- Exact value substitution through a projection, including repeated, reordered,
constant, and non-injective column mappings. -/
theorem substitute_eval (es : List Expr) (r : Row) (e : Expr) :
    ((Lineage.projection es).substitute e).eval r = e.eval (project es r) :=
  (Lineage.projection es).correct r e

/-- Exact predicate acceptance through a projection, including repeated, reordered,
and non-injective column mappings. -/
theorem predicate_test (es : List Expr) (p : Pred) (r : Row) :
    test ((Lineage.projection es).predicate p) r = test p (project es r) :=
  congrFun ((Lineage.projection es).test_predicate p) r

/-- Exact 3-valued truth preservation for predicate substitution through a projection. -/
theorem predicate_eval (es : List Expr) (p : Pred) (r : Row) :
    ((Lineage.projection es).predicate p).eval r = p.eval (project es r) :=
  Pred.map_eval (Lineage.projection es).substitute r (project es r)
    ((Lineage.projection es).correct r) p

/-- Composing two projections using `Lineage.projection` agrees with sequential projection. -/
theorem project_over_project (es₁ es₂ : List Expr) (t : Table) :
    (t.map (project es₁)).map (project es₂) =
      t.map (project (es₂.map (Lineage.projection es₁).substitute)) :=
  ProjectionLaws.project_comp es₁ es₂ t

/-- Composing an outer projection over an inner calc preserves both filtering and projection. -/
theorem project_over_calc (p₁ : Pred) (es₁ es₂ : List Expr) (t : Table) :
    ((t.filter (test p₁)).map (project es₁)).map (project es₂) =
      (t.filter (test p₁)).map (project (es₂.map (Lineage.projection es₁).substitute)) :=
  ProjectionLaws.project_comp es₁ es₂ (t.filter (test p₁))

/-- Composing an outer calc over an inner projection pulls back the outer predicate
via certified lineage and fuses the projections. -/
theorem calc_over_project (p₂ : Pred) (es₁ es₂ : List Expr) (t : Table) :
    ((t.map (project es₁)).filter (test p₂)).map (project es₂) =
      (t.filter (test ((Lineage.projection es₁).predicate p₂))).map
        (project (es₂.map (Lineage.projection es₁).substitute)) := by
  have hp : test ((Lineage.projection es₁).predicate p₂) = test p₂ ∘ project es₁ :=
    (Lineage.projection es₁).test_predicate p₂
  rw [List.filter_map, ← hp, ProjectionLaws.project_comp]
  rfl

/-- Composing two adjacent calcs conjoins the inner predicate with the lineage-pulled-back
outer predicate and fuses the projections. -/
theorem calc_over_calc (p₁ p₂ : Pred) (es₁ es₂ : List Expr) (t : Table) :
    ((((t.filter (test p₁)).map (project es₁)).filter (test p₂)).map (project es₂)) =
      (t.filter (test (.and p₁ ((Lineage.projection es₁).predicate p₂)))).map
        (project (es₂.map (Lineage.projection es₁).substitute)) := by
  have hp : test ((Lineage.projection es₁).predicate p₂) = test p₂ ∘ project es₁ :=
    (Lineage.projection es₁).test_predicate p₂
  rw [List.filter_map, ← hp, List.filter_filter, ProjectionLaws.project_comp]
  congr 1
  apply List.filter_congr
  intro r _
  simp [test_and, Bool.and_comm]

/-- Chained composition of two projections via `Lineage.compose`. -/
theorem lineage_compose_two (es₁ es₂ : List Expr) (r : Row) (e : Expr) :
    (((Lineage.projection es₁).compose (Lineage.projection es₂)).substitute e).eval r =
      e.eval (project es₂ (project es₁ r)) :=
  ((Lineage.projection es₁).compose (Lineage.projection es₂)).correct r e

end ProjectionCompose

namespace DAG

/-- Removing a projection saves one output slot per inner expression.
    Do not spend those savings duplicating a previously factored computation. -/
def preservesScalarWork (inner outer combined : List Expr)
    (beforePred afterPred : Nat := 0) : Bool :=
  decide (exprListSize combined + afterPred + inner.length ≤
    exprListSize inner + exprListSize outer + beforePred)

/-- Composed replacement for a `.project` or `.calc` node when its immediate child is
another `.project` or `.calc`, guarded by `GrowthGuard`. -/
def composeProjectNode (guard : GrowthGuard) (n child : Node) : Option Node :=
  match n, child with
  | .project es₂ _, .project es₁ j =>
    let es' := es₂.map (Lineage.projection es₁).substitute
    if preservesScalarWork es₁ es₂ es' &&
        guard.allows (exprListSize es₁ + exprListSize es₂) (exprListSize es') then
      some (.project es' j)
    else none
  | .project es₂ _, .calc p₁ es₁ j =>
    let es' := es₂.map (Lineage.projection es₁).substitute
    if preservesScalarWork es₁ es₂ es' &&
        guard.allows (exprListSize es₁ + exprListSize es₂) (exprListSize es') then
      some (.calc p₁ es' j)
    else none
  | .calc p₂ es₂ _, .project es₁ j =>
    let lin := Lineage.projection es₁
    let p' := lin.predicate p₂
    let es' := es₂.map lin.substitute
    if preservesScalarWork es₁ es₂ es' p₂.size p'.size &&
        guard.allows (exprListSize es₁ + exprListSize es₂ + p₂.size)
        (exprListSize es' + p'.size) then
      some (.calc p' es' j)
    else none
  | .calc p₂ es₂ _, .calc p₁ es₁ j =>
    let lin := Lineage.projection es₁
    let p' := .and p₁ (lin.predicate p₂)
    let es' := es₂.map lin.substitute
    if preservesScalarWork es₁ es₂ es' (1 + p₁.size + p₂.size) p'.size &&
        guard.allows (exprListSize es₁ + exprListSize es₂ + p₁.size + p₂.size)
        (exprListSize es' + p'.size) then
      some (.calc p' es' j)
    else none
  | _, _ => none

private theorem composeProjectNode_exec (guard : GrowthGuard) (db : DB) (g : Graph)
    (n child n' : Node) (i : Nat)
    (hchild : child.exec db (read (tables db g)) = read (tables db g) i)
    (hmatch : composeProjectNode guard n child = some n')
    (hi : n.refs = [i]) :
    n'.exec db (read (tables db g)) = n.exec db (read (tables db g)) := by
  cases n <;> simp [Node.refs] at hi
  case project es₂ i' =>
    subst i'
    cases child with
    | project es₁ j =>
      simp only [composeProjectNode] at hmatch
      split at hmatch
      · cases hmatch
        change (read (tables db g) j).map
            (project (es₂.map (Lineage.projection es₁).substitute)) =
          (read (tables db g) i).map (project es₂)
        rw [← hchild]
        exact (ProjectionCompose.project_over_project es₁ es₂ (read (tables db g) j)).symm
      · cases hmatch
    | «calc» p₁ es₁ j =>
      simp only [composeProjectNode] at hmatch
      split at hmatch
      · cases hmatch
        change ((read (tables db g) j).filter (test p₁)).map
            (project (es₂.map (Lineage.projection es₁).substitute)) =
          (read (tables db g) i).map (project es₂)
        rw [← hchild]
        exact (ProjectionCompose.project_over_calc p₁ es₁ es₂ (read (tables db g) j)).symm
      · cases hmatch
    | _ => simp [composeProjectNode] at hmatch
  case «calc» p₂ es₂ i' =>
    subst i'
    cases child with
    | project es₁ j =>
      simp only [composeProjectNode] at hmatch
      split at hmatch
      · cases hmatch
        change ((read (tables db g) j).filter (test ((Lineage.projection es₁).predicate p₂))).map
            (project (es₂.map (Lineage.projection es₁).substitute)) =
          ((read (tables db g) i).filter (test p₂)).map (project es₂)
        rw [← hchild]
        exact (ProjectionCompose.calc_over_project p₂ es₁ es₂ (read (tables db g) j)).symm
      · cases hmatch
    | «calc» p₁ es₁ j =>
      simp only [composeProjectNode] at hmatch
      split at hmatch
      · cases hmatch
        change ((read (tables db g) j).filter
            (test (.and p₁ ((Lineage.projection es₁).predicate p₂)))).map
            (project (es₂.map (Lineage.projection es₁).substitute)) =
          ((read (tables db g) i).filter (test p₂)).map (project es₂)
        rw [← hchild]
        exact (ProjectionCompose.calc_over_calc p₁ p₂ es₁ es₂ (read (tables db g) j)).symm
      · cases hmatch
    | _ => simp [composeProjectNode] at hmatch
  all_goals simp [composeProjectNode] at hmatch

/-- Certified projection-composition `Expansion` with configurable `GrowthGuard`. -/
def projectionComposeExpansion (guard : GrowthGuard := {}) : Expansion where
  apply g n := match n with
    | .project _ i | .calc _ _ i =>
      match composeProjectNode guard n (prior g i) with
      | some n' => .keep n'
      | none => .keep n
    | _ => .keep n
  sound := by
    intro db g n
    cases n with
    | project es₂ i =>
      dsimp only
      cases hm : composeProjectNode guard (.project es₂ i) (prior g i) with
      | none => rfl
      | some n' => exact composeProjectNode_exec guard db g _ _ n' i (prior_exec db g i) hm rfl
    | «calc» p₂ es₂ i =>
      dsimp only
      cases hm : composeProjectNode guard (.calc p₂ es₂ i) (prior g i) with
      | none => rfl
      | some n' => exact composeProjectNode_exec guard db g _ _ n' i (prior_exec db g i) hm rfl
    | _ => rfl

/-- Certified pass composing adjacent `.project` and `.calc` nodes under `guard`. -/
def projectionCompose (guard : GrowthGuard := {}) : Pass :=
  (projectionComposeExpansion guard).toPass "projectionCompose"

/-- Lift a projection above a `sort` slice when sort keys remap cleanly through the
projection (late materialization for `SORT ... LIMIT` over `PROJECT`). -/
def liftProjectAboveSortExpansion : Expansion where
  apply g n := match n with
    | .sort keys offset fetch i =>
      match prior g i with
      | .project es j =>
        match ProjectionLaws.remapSortKeys es keys with
        | some keys' => ⟨[.project es 0, .sort keys' offset fetch j], 0⟩
        | none => .keep n
      | _ => .keep n
    | _ => .keep n
  sound := by
    intro db g n
    cases n with
    | sort keys offset fetch i =>
      dsimp only
      have hchild : (prior g i).exec db (read (tables db g)) = read (tables db g) i :=
        prior_exec db g i
      cases hpr : prior g i with
      | project es j =>
        dsimp only
        cases hremap : ProjectionLaws.remapSortKeys es keys with
        | none => rfl
        | some keys' =>
          change (limitRows fetch ((orderRows keys' (read (tables db g) j)).drop offset)).map
              (project es) =
            limitRows fetch ((orderRows keys (read (tables db g) i)).drop offset)
          rw [← hchild, hpr]
          exact ProjectionLaws.project_sortSlice_comm es keys keys' hremap offset fetch
            (read (tables db g) j)
      | _ => rfl
    | _ => rfl

/-- Certified `Rule` for projection/calc composition, usable directly with `Rule.offer`. -/
def projectionComposeRule (guard : GrowthGuard := {}) : Rule :=
  .ofExpansion
    ⟨"proj.compose", "projection", cleanupPhases, 15,
      fun | .project .. | .calc .. => true | _ => false⟩
    (projectionComposeExpansion guard)

/-- Certified `Rule` lifting a projection above a `sort` slice when keys remap cleanly. -/
def liftProjectAboveSortRule : Rule :=
  .ofExpansion
    ⟨"proj.lift-above-sort", "projection", [.explore], 25,
      fun | .sort .. => true | _ => false⟩
    liftProjectAboveSortExpansion

/-- Family registry fragment for projection rules (prepared for coordinator 00 to enable). -/
def projectionRules : List Rule :=
  [projectionComposeRule {}, liftProjectAboveSortRule]

end DAG
end SummonDB
