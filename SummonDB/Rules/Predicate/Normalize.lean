import SummonDB.Rules.Predicate.Filter

namespace SummonDB

/-! ## Level 3: DAG Local Rules & Single Schedule-Ready Proved Pass -/

namespace DAG

private theorem filterNormalize_test_fun (p : Pred) :
    test p.normalizeFilter = test p :=
  funext (Pred.normalizeFilter_test p)

private def filterAggCall (a : AggCall) : AggCall :=
  { a with filter := a.filter.normalizeFilter }

private theorem filterAggCall_sound (a : AggCall) (t : Table) :
    (filterAggCall a).run t = a.run t := by
  simp [filterAggCall, AggCall.run, filterNormalize_test_fun]

private def filterGrouping (g : Grouping) : Grouping :=
  { g with calls := g.calls.map filterAggCall }

private theorem filterGrouping_sound (g : Grouping) (t : Table) :
    (filterGrouping g).run t = g.run t := by
  simp [filterGrouping, Grouping.run, List.map_map, Function.comp_def, filterAggCall_sound]

private def filterWindowFn : WindowFn → WindowFn
  | .aggregate a frame => .aggregate (filterAggCall a) frame
  | x => x

private theorem filterWindowFn_sound (ks : List SortKey) (t : Table) (r : Row) (i : Nat)
    (x : WindowFn) : (filterWindowFn x).run ks t r i = x.run ks t r i := by
  cases x <;> simp [filterWindowFn, WindowFn.run, filterAggCall_sound]

private def filterWindow (w : Window) : Window :=
  { w with functions := w.functions.map filterWindowFn }

private theorem filterWindow_sound (w : Window) (t : Table) :
    (filterWindow w).run t = w.run t := by
  simp [filterWindow, Window.run, List.map_map, Function.comp_def, filterWindowFn_sound]

private def filterModification : Modification → Modification
  | .update p es => .update p.normalizeFilter es
  | op => op

private theorem filterModification_sound (op : Modification) (old input : Table) :
    (filterModification op).run old input = op.run old input := by
  cases op <;> simp [filterModification, Modification.run, filterNormalize_test_fun]

private theorem filterPattern_sound (ps : List Pred) (t : Table) :
    matchSequence (ps.map Pred.normalizeFilter) t = matchSequence ps t := by
  simp [matchSequence, List.map_map, Function.comp_def, filterNormalize_test_fun]

private theorem filterJoin_sound (k : JoinKind) (p : Pred) (l r : Table) (limit : Option Nat) :
    joinRows k p.normalizeFilter l r limit = joinRows k p l r limit := by
  simp only [joinRows, filterNormalize_test_fun]

/-- Local DAG rule applying `Pred.normalizeFilter` to every predicate slot of every node. -/
def filterNormalizeRule : Local where
  apply _ n := match n with
    | .filter p i => .filter p.normalizeFilter i
    | .calc p es i => .calc p.normalizeFilter es i
    | .join k p i j => .join k p.normalizeFilter i j
    | .correlate k p fetch i j => .correlate k p.normalizeFilter fetch i j
    | .aggregate a i => .aggregate (filterGrouping a) i
    | .window w i => .window (filterWindow w) i
    | .matchRows ps i => .matchRows (ps.map Pred.normalizeFilter) i
    | .asofJoin a i j => .asofJoin { a with condition := a.condition.normalizeFilter } i j
    | .repeatUnion a i j => .repeatUnion { a with condition := a.condition.normalizeFilter } i j
    | .tableModify name op i => .tableModify name (filterModification op) i
    | .scan _ | .values _ _ | .tableFunctionScan _ | .project _ _
    | .sort _ _ _ _ | .exchange _ _ | .sortExchange _ _ _ | .uncollect _ _ _
    | .snapshot _ _ _ _ | .union _ _ _ | .minus _ _ _ | .intersect _ _ _
    | .tableSpool _ => n
  sound := by
    intro db g n
    cases n <;> simp only [Node.exec, filterNormalize_test_fun, filterJoin_sound,
      filterGrouping_sound, filterWindow_sound, filterPattern_sound, filterModification_sound,
      AsOf.run, Iteration.run]

/-- Combined local scalar normalization rule (expression + 3-valued predicate + filter-context). -/
def scalarNormalizeLocal : Local :=
  Local.batch [scalarReduction.localRule, filterNormalizeRule]

/-- Single schedule-ready proved `Pass` combining NULL-safe expression, 3-valued Boolean
absorption/factoring, and filter-context propagation/implication/contradiction rewrites. -/
def scalarNormalize : Pass :=
  scalarNormalizeLocal.toPass "scalarNormalize"

end DAG

end SummonDB
