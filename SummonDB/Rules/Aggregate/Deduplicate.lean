import SummonDB.Metadata.Properties.NonNull
import SummonDB.Rules.Aggregate.Simplify

namespace SummonDB.DAG

/-!
# Certified Non-Null `COUNT(col) → COUNT(*)`

Uses unconditionally certified `nonNullProperty TableConstraints.none` facts derived from
upstream operators (e.g., `FILTER` with `col > lit` or `col = lit`, `VALUES`, `COUNT`, etc.)
to rewrite `COUNT(col)` (with `distinct := false`) to `COUNT(*)`.
-/

/-- When column `c` is non-null on every row of `t`, `COUNT(col c)` equals `COUNT(*)`. -/
theorem countExpr_eq_count_of_nonNull (c : Nat) (t : Table) (h : NonNullOn t c) :
    (Aggregate.countExpr (.col c)).eval t = Aggregate.count.eval t := by
  simp only [Aggregate.eval]
  have hpres : present (.col c) t = t :=
    List.filter_eq_self.mpr fun r hr => bne_iff_ne.mpr (h r hr)
  rw [hpres]

/-- Rewrite non-distinct `COUNT(col c)` to `COUNT(*)` when `c ∈ nn`. -/
def rewriteNonNullCountCall (nn : NonNullCols) (call : AggCall) : AggCall :=
  match call.fn with
  | .countExpr (.col c) =>
    if !call.distinct && nn.contains c then
      { call with fn := .count }
    else call
  | _ => call

theorem rewriteNonNullCountCall_sound (nn : NonNullCols) (call : AggCall) (t : Table)
    (hnn : nn.holds t) :
    (rewriteNonNullCountCall nn call).run t = call.run t := by
  cases hfn : call.fn with
  | countExpr e =>
    cases e with
    | col c =>
      simp only [rewriteNonNullCountCall, hfn]
      split
      · next hcond =>
        simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_iff_mem] at hcond
        rcases hcond with ⟨hd, hmem⟩
        unfold AggCall.run
        simp only [hd, Bool.false_eq_true, ↓reduceIte, hfn]
        have hrows : NonNullOn (orderRows call.order (t.filter (test call.filter))) c := by
          intro r hr
          have hr' := (orderRows_perm call.order (t.filter (test call.filter))).subset hr
          exact hnn c hmem r (List.mem_filter.mp hr').1
        rw [countExpr_eq_count_of_nonNull c _ hrows]
      · rfl
    | abs _ | lit _ | add _ _ | mul _ _ | call _ _ _ => simp [rewriteNonNullCountCall, hfn]
  | count | sum _ | avg _ | min _ | max _ => simp [rewriteNonNullCountCall, hfn]

/-- Rewrite all eligible `COUNT(col)` calls in a `Grouping` using certified non-null columns `nn`. -/
def rewriteNonNullCountGrouping (nn : NonNullCols) (spec : Grouping) : Grouping :=
  { spec with calls := spec.calls.map (rewriteNonNullCountCall nn) }

theorem rewriteNonNullCountGrouping_sound (nn : NonNullCols) (spec : Grouping) (t : Table)
    (hnn : nn.holds t) :
    (rewriteNonNullCountGrouping nn spec).run t = spec.run t := by
  unfold Grouping.run rewriteNonNullCountGrouping
  dsimp only
  apply List.flatMap_congr
  intro indices _
  apply List.map_congr_left
  intro k _
  congr 1
  rw [List.map_map]
  apply List.map_congr_left
  intro call _
  apply rewriteNonNullCountCall_sound nn call
  intro c hc r hr
  exact hnn c hc r (List.mem_filter.mp hr).1

/-- Certified `Expansion` rewriting non-distinct `COUNT(col c)` to `COUNT(*)` whenever
    `nonNullProperty TableConstraints.none` certifies `c` non-null on the aggregate input. -/
def nonNullCountToStarRule : Expansion where
  apply g n := match n with
    | .aggregate spec i =>
      let nn := read (tabulate (nonNullProperty TableConstraints.none).derive g) i
      let spec' := rewriteNonNullCountGrouping nn spec
      if spec' == spec then .keep n else .keep (.aggregate spec' i)
    | _ => .keep n
  sound := by
    intro db g n
    cases n with
    | aggregate spec i =>
      dsimp only
      split
      · rfl
      · have hnn : (read (tabulate (nonNullProperty TableConstraints.none).derive g) i).holds
            (read (tables db g) i) :=
          (nonNullProperty TableConstraints.none).correct db (TableConstraints.holds_none db) g i
        exact rewriteNonNullCountGrouping_sound _ spec _ hnn
    | _ => rfl

end SummonDB.DAG
