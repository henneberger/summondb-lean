import SummonDB.Rewrite.Traversal.Aggregates

namespace SummonDB.DAG.Scalar

def modification (f : Scalar) : Modification → Modification
  | .update p es => .update (f.condition p) (es.map f.walk)
  | op => op

theorem modification_sound (f : Scalar) (op : Modification) (old input : Table) :
    (f.modification op).run old input = op.run old input := by
  cases op <;> simp [modification, Modification.run, f.condition_sound, f.project_sound]

theorem pattern_sound (f : Scalar) (ps : List Pred) (t : Table) :
    matchSequence (ps.map f.condition) t = matchSequence ps t := by
  simp [matchSequence, List.map_map, Function.comp_def, f.condition_sound]

def localRule (f : Scalar) : Local where
  apply _ n := match n with
    | .filter p i => .filter (f.condition p) i
    | .project es i => .project (es.map f.walk) i
    | .join k p i j => .join k (f.condition p) i j
    | .correlate k p fetch i j => .correlate k (f.condition p) fetch i j
    | .calc p es i => .calc (f.condition p) (es.map f.walk) i
    | .aggregate a i => .aggregate (f.group a) i
    | .window w i => .window (f.window w) i
    | .matchRows ps i => .matchRows (ps.map f.condition) i
    | .asofJoin a i j => .asofJoin {a with condition := f.condition a.condition} i j
    | .repeatUnion a i j => .repeatUnion
        {a with condition := f.condition a.condition, project := a.project.map f.walk} i j
    | .tableModify name op i => .tableModify name (f.modification op) i
    | .scan _ | .values _ _ | .tableFunctionScan _ | .sort _ _ _ _
    | .exchange _ _ | .sortExchange _ _ _ | .uncollect _ _ _ | .snapshot _ _ _ _
    | .union _ _ _ | .minus _ _ _ | .intersect _ _ _ | .tableSpool _ => n
  sound := by
    intro db g n
    cases n <;> simp only [Node.exec, f.condition_sound, f.project_sound, f.join_sound, f.group_sound,
      f.window_sound, f.pattern_sound, f.modification_sound, AsOf.run, Iteration.run]

end SummonDB.DAG.Scalar
