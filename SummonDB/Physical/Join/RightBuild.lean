import SummonDB.Cost.Operators.Resources
import SummonDB.Physical.Policy
import SummonDB.Physical.Join.Keys
import SummonDB.Semantics.Joins
import SummonDB.Semantics.Observation
import SummonDB.Semantics.Substitution
import SummonDB.Statistics.Cardinality
import SummonDB.DAG.Traversal

namespace SummonDB.Physical

/-!
## RIGHT_SEMI / RIGHT_ANTI Physical Hash-Join Build-Side Selection

When executing a logical `SEMI` or `ANTI` hash join where the left input is estimated
strictly smaller than the right input, building the hash table on the left input and
probing with the right input (`RIGHT_SEMI` / `RIGHT_ANTI`) avoids hashing the larger
side while preserving exact logical row output.
-/

/-- Which logical input side of a hash join is used to build the hash table. -/
inductive JoinBuildSide where
  | buildRight
  | buildLeft
  deriving Repr, DecidableEq, Hashable

/-- Physical build-side plan for a semi/anti hash join, including the column-swapped
    join predicate used when building on the left input (`RIGHT_SEMI` / `RIGHT_ANTI`). -/
structure RightSemiAntiPlan where
  useRightBuild : Bool
  swappedPred : Pred
  deriving Repr, DecidableEq, Hashable

/-- Map a `RightSemiAntiPlan` decision to its corresponding `JoinBuildSide`. -/
def RightSemiAntiPlan.buildSide (plan : RightSemiAntiPlan) : JoinBuildSide :=
  if plan.useRightBuild then .buildLeft else .buildRight

/-- Remap column indices in an expression from `(a ++ b)` of widths `(lw, rw)` to
    `(b ++ a)`: indices `< lw` shift by `+ rw`, indices in `[lw, lw + rw)` shift by
    `- lw`, and out-of-bounds indices `≥ lw + rw` stay out-of-bounds. -/
def swapJoinExpr (lw rw : Nat) : Expr → Expr
  | .abs x => .abs (swapJoinExpr lw rw x)
  | .lit v => .lit v
  | .col c =>
    if c < lw then .col (c + rw)
    else if c < lw + rw then .col (c - lw)
    else .col c
  | .add a b => .add (swapJoinExpr lw rw a) (swapJoinExpr lw rw b)
  | .mul a b => .mul (swapJoinExpr lw rw a) (swapJoinExpr lw rw b)
  | .call op a b => .call op (swapJoinExpr lw rw a) (swapJoinExpr lw rw b)

/-- Swap left and right column references in a join predicate for input widths `(lw, rw)`
    so that evaluating `swapJoinPred lw rw p` on `(b ++ a)` equals evaluating `p` on
    `(a ++ b)`. -/
def swapJoinPred (lw rw : Nat) (p : Pred) : Pred :=
  p.mapExpr (swapJoinExpr lw rw)

theorem swapJoinExpr_eval (lw rw : Nat) (a b : Row)
    (ha : a.length = lw) (hb : b.length = rw) (e : Expr) :
    (swapJoinExpr lw rw e).eval (b ++ a) = e.eval (a ++ b) := by
  induction e with
  | lit v => rfl
  | abs x ih => simp [swapJoinExpr, Expr.eval, ih]
  | add x y ihx ihy => simp [swapJoinExpr, Expr.eval, ihx, ihy]
  | mul x y ihx ihy => simp [swapJoinExpr, Expr.eval, ihx, ihy]
  | call op x y ihx ihy => simp [swapJoinExpr, Expr.eval, ihx, ihy]
  | col c =>
    unfold swapJoinExpr
    by_cases hc1 : c < lw
    · simp only [hc1, ↓reduceIte, Expr.eval, Row.atCol]
      have hge : b.length ≤ c + rw := by omega
      have hlt : c < a.length := by omega
      rw [List.getElem?_append_right hge, List.getElem?_append_left hlt]
      have hidx : c + rw - b.length = c := by omega
      rw [hidx]
    · by_cases hc2 : c < lw + rw
      · simp only [hc1, hc2, ↓reduceIte, Expr.eval, Row.atCol]
        have hlt : c - lw < b.length := by omega
        have hge : a.length ≤ c := by omega
        rw [List.getElem?_append_left hlt, List.getElem?_append_right hge]
        have hidx : c - a.length = c - lw := by omega
        rw [hidx]
      · simp only [hc1, hc2, ↓reduceIte, Expr.eval, Row.atCol]
        have hba : (b ++ a).length ≤ c := by simp [ha, hb]; omega
        have hab : (a ++ b).length ≤ c := by simp [ha, hb]; omega
        rw [List.getElem?_eq_none hba, List.getElem?_eq_none hab]

theorem swapJoinPred_eval (lw rw : Nat) (a b : Row)
    (ha : a.length = lw) (hb : b.length = rw) (p : Pred) :
    (swapJoinPred lw rw p).eval (b ++ a) = p.eval (a ++ b) :=
  Pred.map_eval (swapJoinExpr lw rw) (b ++ a) (a ++ b)
    (swapJoinExpr_eval lw rw a b ha hb) p

theorem test_swapJoinPred (lw rw : Nat) (a b : Row)
    (ha : a.length = lw) (hb : b.length = rw) (p : Pred) :
    test (swapJoinPred lw rw p) (b ++ a) = test p (a ++ b) := by
  simp only [test, swapJoinPred_eval lw rw a b ha hb p]

theorem swapJoinExpr_involutive (lw rw : Nat) (e : Expr) :
    swapJoinExpr rw lw (swapJoinExpr lw rw e) = e := by
  induction e with
  | lit v => rfl
  | abs x ih => simp [swapJoinExpr, ih]
  | add x y ihx ihy => simp [swapJoinExpr, ihx, ihy]
  | mul x y ihx ihy => simp [swapJoinExpr, ihx, ihy]
  | call op x y ihx ihy => simp [swapJoinExpr, ihx, ihy]
  | col c =>
    by_cases hc1 : c < lw
    · have h1 : ¬ (c + rw < rw) := by omega
      have h2 : c + rw < rw + lw := by omega
      have h3 : c + rw - rw = c := by omega
      simp [swapJoinExpr, hc1, h1, h2, h3]
    · by_cases hc2 : c < lw + rw
      · have h1 : c - lw < rw := by omega
        have h2 : c - lw + lw = c := by omega
        simp [swapJoinExpr, hc1, hc2, h1, h2]
      · have h1 : ¬ (c < rw) := by omega
        have h2 : ¬ (c < rw + lw) := by omega
        simp [swapJoinExpr, hc1, hc2, h1, h2]

theorem swapJoinPred_involutive (lw rw : Nat) (p : Pred) :
    swapJoinPred rw lw (swapJoinPred lw rw p) = p := by
  induction p with
  | const _ | unknown => rfl
  | isNull a => simp [swapJoinPred, Pred.mapExpr, swapJoinExpr_involutive]
  | notDistinct a b | gt a b | eq a b =>
    simp [swapJoinPred, Pred.mapExpr, swapJoinExpr_involutive]
  | and a b iha ihb | or a b iha ihb =>
    simp [swapJoinPred, Pred.mapExpr] at iha ihb ⊢
    exact ⟨iha, ihb⟩
  | neg a iha =>
    simp [swapJoinPred, Pred.mapExpr] at iha ⊢
    exact iha

/-- `RIGHT_SEMI` physical join semantics: build on `build`, probe with `probe`, and emit
    every row `b ∈ build` matching at least one `x ∈ probe` under `test p (x ++ b)`. -/
def rightSemiRows (p : Pred) (probe build : Table) : Table :=
  build.filter fun b => probe.any fun x => test p (x ++ b)

/-- `RIGHT_ANTI` physical join semantics: build on `build`, probe with `probe`, and emit
    every row `b ∈ build` matching no `x ∈ probe` under `test p (x ++ b)`. -/
def rightAntiRows (p : Pred) (probe build : Table) : Table :=
  build.filter fun b => !(probe.any fun x => test p (x ++ b))

private theorem filter_isEmpty_eq_not_any {α : Type} (f : α → Bool) (xs : List α) :
    (xs.filter f).isEmpty = !xs.any f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases hf : f x <;> simp [List.filter_cons, List.any_cons, hf, ih]

private theorem list_any_congr {α : Type} {xs : List α} {f g : α → Bool}
    (h : ∀ x ∈ xs, f x = g x) : xs.any f = xs.any g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.any_cons, h x List.mem_cons_self,
      ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

/-- Exact equality of `RIGHT_SEMI` on swapped inputs `(R, L)` with `swapJoinPred lw rw p`
    against logical `joinRows .semi p L R`. -/
theorem rightSemiRows_eq_semi (lw rw : Nat) (p : Pred) (L R : Table)
    (hL : ∀ a ∈ L, a.length = lw) (hR : ∀ b ∈ R, b.length = rw) :
    rightSemiRows (swapJoinPred lw rw p) R L = joinRows .semi p L R := by
  unfold rightSemiRows joinRows
  simp only [limitRows]
  apply List.filter_congr
  intro a ha
  rw [filter_isEmpty_eq_not_any, Bool.not_not]
  exact list_any_congr fun b hb =>
    test_swapJoinPred lw rw a b (hL a ha) (hR b hb) p

/-- Exact equality of `RIGHT_ANTI` on swapped inputs `(R, L)` with `swapJoinPred lw rw p`
    against logical `joinRows .anti p L R`. -/
theorem rightAntiRows_eq_anti (lw rw : Nat) (p : Pred) (L R : Table)
    (hL : ∀ a ∈ L, a.length = lw) (hR : ∀ b ∈ R, b.length = rw) :
    rightAntiRows (swapJoinPred lw rw p) R L = joinRows .anti p L R := by
  unfold rightAntiRows joinRows
  simp only [limitRows]
  apply List.filter_congr
  intro a ha
  rw [filter_isEmpty_eq_not_any]
  congr 1
  exact list_any_congr fun b hb =>
    test_swapJoinPred lw rw a b (hL a ha) (hR b hb) p

/-- Lookup tabulated `PlanStats` at node `idx` in `g`. -/
def planStatsAt (stats : Stats) (g : DAG.Graph) (idx : Nat) : PlanStats :=
  DAG.read (DAG.tabulate (DAG.Node.planStats stats) g) idx

def smallerBuild (l r : PlanStats) : Prop :=
  let sizes := Cost.RowSizing.buildSizes {} l r
  sizes.1 < sizes.2

instance (l r : PlanStats) : Decidable (smallerBuild l r) := by
  unfold smallerBuild
  infer_instance

/-- Decide whether a semi/anti hash join at `joinNode` should execute via `RIGHT_SEMI` /
    `RIGHT_ANTI` (building on the smaller left input and probing with the larger right input).

    Returns `true` iff:
    - `g[joinNode]? = some (.join kind p l r)` with `kind ∈ {.semi, .anti}`,
    - `policy.widthAt joinNode = some lw`,
    - `(extractEquiSpec lw p).keys` is non-empty, and
    - `smallerBuild (planStatsAt stats g (joinNode + 1 + l)) (planStatsAt stats g (joinNode + 1 + r))`. -/
def planRightBuildSemiAnti (stats : Stats) (g : DAG.Graph) (policy : Policy) (joinNode : Nat) :
    Bool :=
  match g[joinNode]?, policy.widthAt joinNode with
  | some (.join kind p l r), some lw =>
    match kind with
    | .semi | .anti =>
      if (extractEquiSpec lw p).keys.isEmpty then
        false
      else
        let statsTable := DAG.tabulate (DAG.Node.planStats stats) g
        decide (smallerBuild (DAG.read statsTable (joinNode + 1 + l))
          (DAG.read statsTable (joinNode + 1 + r)))
    | _ => false
  | _, _ => false

/-- Construct a `RightSemiAntiPlan` for `joinNode` given right-input width `rw`. -/
def planRightSemiAntiWithWidth (stats : Stats) (g : DAG.Graph) (policy : Policy)
    (joinNode rw : Nat) : Option RightSemiAntiPlan :=
  match g[joinNode]?, policy.widthAt joinNode with
  | some (.join kind p _ _), some lw =>
    match kind with
    | .semi | .anti =>
      let useRight := planRightBuildSemiAnti stats g policy joinNode
      some {
        useRightBuild := useRight
        swappedPred := if useRight then swapJoinPred lw rw p else p
      }
    | _ => none
  | _, _ => none

/-- Exact characterization of `planRightBuildSemiAnti`. -/
theorem planRightBuildSemiAnti_iff (stats : Stats) (g : DAG.Graph) (policy : Policy)
    (joinNode : Nat) :
    planRightBuildSemiAnti stats g policy joinNode = true ↔
      ∃ kind p l r lw,
        g[joinNode]? = some (.join kind p l r) ∧
        (kind = .semi ∨ kind = .anti) ∧
        policy.widthAt joinNode = some lw ∧
        (extractEquiSpec lw p).keys ≠ [] ∧
        smallerBuild (planStatsAt stats g (joinNode + 1 + l))
          (planStatsAt stats g (joinNode + 1 + r)) := by
  unfold planRightBuildSemiAnti planStatsAt
  constructor
  · intro h
    cases hg : g[joinNode]? with
    | none => simp [hg] at h
    | some n =>
      rw [hg] at h
      cases hw : policy.widthAt joinNode with
      | none => simp [hw] at h
      | some lw =>
        rw [hw] at h
        cases n with
        | join kind p l r =>
          dsimp only at h
          cases kind with
          | semi | anti =>
            dsimp only at h
            cases hkeys : (extractEquiSpec lw p).keys.isEmpty with
            | true => simp [hkeys] at h
            | false =>
              simp only [hkeys, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at h
              refine ⟨_, p, l, r, lw, rfl, ?_, rfl, ?_, h⟩
              · first | exact .inl rfl | exact .inr rfl
              · intro hemp
                simp [hemp] at hkeys
          | _ => simp at h
        | _ => simp at h
  · rintro ⟨kind, p, l, r, lw, hg, hkind, hw, hkeys, hrows⟩
    rw [hg, hw]
    have hne : (extractEquiSpec lw p).keys.isEmpty = false := by
      cases hk : (extractEquiSpec lw p).keys with
      | nil => exact False.elim (hkeys hk)
      | cons _ _ => rfl
    rcases hkind with rfl | rfl <;>
      simp [hne, hrows]

/-- Soundness of `planRightBuildSemiAnti`: whenever `true` is returned, the node is a
    `.semi` or `.anti` join with non-empty equi-join keys and strictly smaller estimated
    left input, and executing `rightSemiRows`/`rightAntiRows` on the swapped inputs with
    `swapJoinPred` produces the exact same rows as `joinRows kind p L R`. -/
theorem planRightBuildSemiAnti_sound (stats : Stats) (g : DAG.Graph) (policy : Policy)
    (joinNode : Nat)
    (h : planRightBuildSemiAnti stats g policy joinNode = true) :
    ∃ kind p l r lw,
      g[joinNode]? = some (.join kind p l r) ∧
      (kind = .semi ∨ kind = .anti) ∧
      policy.widthAt joinNode = some lw ∧
      (extractEquiSpec lw p).keys ≠ [] ∧
      smallerBuild (planStatsAt stats g (joinNode + 1 + l))
        (planStatsAt stats g (joinNode + 1 + r)) ∧
      ∀ (rw : Nat) (L R : Table),
        (∀ a ∈ L, a.length = lw) →
        (∀ b ∈ R, b.length = rw) →
        (kind = .semi → rightSemiRows (swapJoinPred lw rw p) R L = joinRows kind p L R) ∧
        (kind = .anti → rightAntiRows (swapJoinPred lw rw p) R L = joinRows kind p L R) := by
  obtain ⟨kind, p, l, r, lw, hg, hkind, hw, hkeys, hrows⟩ :=
    (planRightBuildSemiAnti_iff stats g policy joinNode).mp h
  refine ⟨kind, p, l, r, lw, hg, hkind, hw, hkeys, hrows, ?_⟩
  intro rw L R hL hR
  constructor
  · rintro rfl
    exact rightSemiRows_eq_semi lw rw p L R hL hR
  · rintro rfl
    exact rightAntiRows_eq_anti lw rw p L R hL hR

/-- Physical inner hash-join execution when building on the left input (`build = L`) and
    probing with the right input (`probe = R`), restoring `(L ++ R)` column order. -/
def buildLeftInnerRows (lw rw : Nat) (p : Pred) (probe build : Table) : Table :=
  (joinRows .inner (swapJoinPred lw rw p) probe build).map (fun r => r.drop rw ++ r.take rw)

private theorem map_filter_eq_filter_map {α β : Type} (f : α → β) (p : α → Bool) (q : β → Bool)
    (xs : List α) (h : ∀ x ∈ xs, p x = q (f x)) :
    (xs.filter p).map f = (xs.map f).filter q := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx : p x = q (f x) := h x List.mem_cons_self
    have hxs : ∀ y ∈ xs, p y = q (f y) := fun y hy => h y (List.mem_cons_of_mem x hy)
    simp only [List.filter_cons, List.map_cons, hx]
    cases q (f x) <;> simp [ih hxs]

private theorem flatMap_cons_perm {α β : Type} (g : α → β) (h : α → List β) (ys : List α) :
    (ys.flatMap fun b => g b :: h b).Perm (ys.map g ++ ys.flatMap h) := by
  induction ys with
  | nil => exact List.Perm.refl []
  | cons y ys ih =>
    simp only [List.flatMap_cons, List.map_cons, List.cons_append]
    apply List.Perm.cons
    have h1 : (h y ++ ys.flatMap fun b => g b :: h b).Perm
        (h y ++ (ys.map g ++ ys.flatMap h)) :=
      List.Perm.append_left (h y) ih
    have h2 : (h y ++ (ys.map g ++ ys.flatMap h)).Perm
        (ys.map g ++ (h y ++ ys.flatMap h)) := by
      rw [← List.append_assoc, ← List.append_assoc]
      exact List.Perm.append_right (ys.flatMap h) List.perm_append_comm
    exact h1.trans h2

private theorem list_flatMap_congr {α β : Type} {xs : List α} {f g : α → List β}
    (h : ∀ x ∈ xs, f x = g x) : xs.flatMap f = xs.flatMap g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, h x List.mem_cons_self,
      ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

private theorem flatMap_map_comm_perm {α β γ : Type} (f : α → β → γ)
    (xs : List α) (ys : List β) :
    (ys.flatMap fun b => xs.map fun a => f a b).Perm
      (xs.flatMap fun a => ys.map fun b => f a b) := by
  induction xs with
  | nil =>
    have hnil : (ys.flatMap fun _ => ([] : List γ)) = [] := by
      induction ys with
      | nil => rfl
      | cons _ _ ih => simp [ih]
    simp [hnil]
  | cons x xs ih =>
    simp only [List.map_cons, List.flatMap_cons]
    exact (flatMap_cons_perm (f x) (fun b => xs.map fun a => f a b) ys).trans
      (List.Perm.append_left (ys.map (f x)) ih)

/-- Building on `L` and probing with `R` using `swapJoinPred lw rw p`, then restoring
    `L ++ R` columns, is bag-equivalent to logical `joinRows .inner p L R`. -/
theorem buildLeftInnerRows_bagEq (lw rw : Nat) (p : Pred) (L R : Table)
    (hL : ∀ a ∈ L, a.length = lw) (hR : ∀ b ∈ R, b.length = rw) :
    BagEq (buildLeftInnerRows lw rw p R L) (joinRows .inner p L R) := by
  unfold buildLeftInnerRows joinRows
  dsimp only
  have hswap : ∀ x ∈ R.flatMap (fun b => L.map (b ++ ·)),
      test (swapJoinPred lw rw p) x = test p (x.drop rw ++ x.take rw) := by
    intro x hx
    simp only [List.mem_flatMap, List.mem_map] at hx
    rcases hx with ⟨b, hb, a, ha, rfl⟩
    have hblen : b.length = rw := hR b hb
    have hrest : (b ++ a).drop rw ++ (b ++ a).take rw = a ++ b := by
      rw [← hblen, List.drop_left, List.take_left]
    rw [hrest]
    exact test_swapJoinPred lw rw a b (hL a ha) hblen p
  rw [map_filter_eq_filter_map (fun r => r.drop rw ++ r.take rw)
    (test (swapJoinPred lw rw p)) (test p) _ hswap]
  have hmap : (R.flatMap (fun b => L.map (b ++ ·))).map (fun r => r.drop rw ++ r.take rw) =
      R.flatMap (fun b => L.map (· ++ b)) := by
    rw [List.map_flatMap]
    apply list_flatMap_congr
    intro b hb
    rw [List.map_map]
    apply List.map_congr_left
    intro a _
    have hblen : b.length = rw := hR b hb
    simp only [Function.comp_def]
    rw [← hblen, List.drop_left, List.take_left]
  rw [hmap]
  exact BagEq.filter (test p) (flatMap_map_comm_perm (· ++ ·) L R)

/-- Decide whether an inner hash join at `joinNode` should build on the smaller left input
    and probe with the larger right input.

    Returns `true` iff:
    - `g[joinNode]? = some (.join .inner p l r)`,
    - `policy.widthAt joinNode = some lw`,
    - `(extractEquiSpec lw p).keys` is non-empty, and
    - `(planStatsAt stats g (joinNode + 1 + l)).rows < (planStatsAt stats g (joinNode + 1 + r)).rows`. -/
def planBuildLeftInner (stats : Stats) (g : DAG.Graph) (policy : Policy) (joinNode : Nat) :
    Bool :=
  match g[joinNode]?, policy.widthAt joinNode with
  | some (.join .inner p l r), some lw =>
    if (extractEquiSpec lw p).keys.isEmpty then
      false
    else
      let statsTable := DAG.tabulate (DAG.Node.planStats stats) g
      decide ((DAG.read statsTable (joinNode + 1 + l)).rows <
        (DAG.read statsTable (joinNode + 1 + r)).rows)
  | _, _ => false

/-- Exact characterization of `planBuildLeftInner`. -/
theorem planBuildLeftInner_iff (stats : Stats) (g : DAG.Graph) (policy : Policy)
    (joinNode : Nat) :
    planBuildLeftInner stats g policy joinNode = true ↔
      ∃ p l r lw,
        g[joinNode]? = some (.join .inner p l r) ∧
        policy.widthAt joinNode = some lw ∧
        (extractEquiSpec lw p).keys ≠ [] ∧
        (planStatsAt stats g (joinNode + 1 + l)).rows <
          (planStatsAt stats g (joinNode + 1 + r)).rows := by
  unfold planBuildLeftInner planStatsAt
  constructor
  · intro h
    cases hg : g[joinNode]? with
    | none => simp [hg] at h
    | some n =>
      rw [hg] at h
      cases hw : policy.widthAt joinNode with
      | none => simp [hw] at h
      | some lw =>
        rw [hw] at h
        cases n with
        | join kind p l r =>
          dsimp only at h
          cases kind with
          | inner =>
            dsimp only at h
            cases hkeys : (extractEquiSpec lw p).keys.isEmpty with
            | true => simp [hkeys] at h
            | false =>
              simp only [hkeys, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at h
              refine ⟨p, l, r, lw, rfl, rfl, ?_, h⟩
              intro hemp
              simp [hemp] at hkeys
          | _ => simp at h
        | _ => simp at h
  · rintro ⟨p, l, r, lw, hg, hw, hkeys, hrows⟩
    rw [hg, hw]
    have hne : (extractEquiSpec lw p).keys.isEmpty = false := by
      cases hk : (extractEquiSpec lw p).keys with
      | nil => exact False.elim (hkeys hk)
      | cons _ _ => rfl
    simp [hne, hrows]

/-- Soundness of `planBuildLeftInner`: whenever `true` is returned, the node is an `.inner`
    join with non-empty equi-join keys and strictly smaller estimated left input, and
    executing `buildLeftInnerRows` on `(R, L)` is bag-equivalent to `joinRows .inner p L R`. -/
theorem planBuildLeftInner_sound (stats : Stats) (g : DAG.Graph) (policy : Policy)
    (joinNode : Nat)
    (h : planBuildLeftInner stats g policy joinNode = true) :
    ∃ p l r lw,
      g[joinNode]? = some (.join .inner p l r) ∧
      policy.widthAt joinNode = some lw ∧
      (extractEquiSpec lw p).keys ≠ [] ∧
      (planStatsAt stats g (joinNode + 1 + l)).rows <
        (planStatsAt stats g (joinNode + 1 + r)).rows ∧
      ∀ (rw : Nat) (L R : Table),
        (∀ a ∈ L, a.length = lw) →
        (∀ b ∈ R, b.length = rw) →
        BagEq (buildLeftInnerRows lw rw p R L) (joinRows .inner p L R) := by
  obtain ⟨p, l, r, lw, hg, hw, hkeys, hrows⟩ :=
    (planBuildLeftInner_iff stats g policy joinNode).mp h
  refine ⟨p, l, r, lw, hg, hw, hkeys, hrows, ?_⟩
  intro rw L R hL hR
  exact buildLeftInnerRows_bagEq lw rw p L R hL hR

end SummonDB.Physical
