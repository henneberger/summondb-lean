import SummonDB.Rewrite.Traversal.Walk

namespace SummonDB.DAG.Scalar

def measure (f : Scalar) : Aggregate → Aggregate
  | .count => .count
  | .countExpr e => .countExpr (f.walk e)
  | .sum e => .sum (f.walk e)
  | .avg e => .avg (f.walk e)
  | .min e => .min (f.walk e)
  | .max e => .max (f.walk e)

theorem measure_sound (f : Scalar) (a : Aggregate) (t : Table) :
    (f.measure a).eval t = a.eval t := by
  cases a <;> simp [measure, Aggregate.eval, numbers, present, avg, f.walk_sound]

def call (f : Scalar) (a : AggCall) :=
  {a with fn := f.measure a.fn, filter := f.condition a.filter}

theorem call_sound (f : Scalar) (a : AggCall) (t : Table) : (f.call a).run t = a.run t := by
  simp only [call, AggCall.run, f.condition_sound, f.measure_sound]
  cases a with
  | mk fn d p o => cases fn <;> simp [measure, Aggregate.argument, f.walk_sound]

def group (f : Scalar) (a : Grouping) :=
  {a with keys := a.keys.map f.walk, calls := a.calls.map f.call}

theorem group_sound (f : Scalar) (a : Grouping) (t : Table) :
    (f.group a).run t = a.run t := by
  simp [group, Grouping.run, f.project_sound, List.map_map, Function.comp_def, f.call_sound]

def winFn (f : Scalar) : WindowFn → WindowFn
  | .aggregate a frame => .aggregate (f.call a) frame
  | x => x

theorem winFn_sound (f : Scalar) (ks : List SortKey) (t : Table) (r : Row) (i : Nat) (x : WindowFn) :
    (f.winFn x).run ks t r i = x.run ks t r i := by
  cases x <;> simp [winFn, WindowFn.run, f.call_sound]

def window (f : Scalar) (w : Window) := {w with functions := w.functions.map f.winFn}

theorem window_sound (f : Scalar) (w : Window) (t : Table) : (f.window w).run t = w.run t := by
  simp [window, Window.run, List.map_map, Function.comp_def, f.winFn_sound]

end SummonDB.DAG.Scalar
