import SummonDB.Rewrite.Registry.Core

namespace SummonDB.DAG

theorem singletonPattern (p : Pred) (rows : Table) :
    matchSequence [p] rows = rows.filter (test p) := by
  let select := fun (rs : Table) (i : Nat) =>
    let group := (rs.drop i).take 1
    if (!([test p].isEmpty) && group.length == 1 &&
        ([test p].zip group).all (fun (f, r) => f r))
    then some group.flatten else none
  change (List.range rows.length).filterMap (select rows) = _
  induction rows with
  | nil => rfl
  | cons a rs ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.filterMap_cons,
        List.filterMap_map, List.filter_cons]
    have h : (select (a :: rs) ∘ Nat.succ) = select rs := by
      funext i
      simp [select, List.drop_succ_cons]
    rw [h, ih]
    cases hp : test p a <;> simp [select, hp]

/-- Row-pattern optimization for `MATCH_RECOGNIZE` compiled patterns: every single-row
    pattern `matchRows [p] i` is exactly the row-wise selection `filter p i`, so the
    pattern-automaton node is replaced by a plain filter.  Multi-row patterns are left
    untouched: their leftmost-longest greedy/reluctant semantics has no `filter`
    equivalent, and `DEFINE`/`MEASURES`/`ALL ROWS PER MATCH` bindings are not weakened. -/
def rowPatternShape : Expansion where
  apply g n := match n with
    | .matchRows [p] i => .keep (.filter p i)
    | _ => .keep n
  sound db g n := by
    cases n with
    | matchRows ps i =>
      cases ps with
      | nil => rfl
      | cons p rest =>
        cases rest with
        | nil =>
          change (matchSequence [p] (read (tables db g) i)) = _
          exact (singletonPattern p (read (tables db g) i)).symm
        | cons _ _ => rfl
    | _ => rfl

/-- The single-row pattern recognition rule, also exposed as a bare `Pass` so that callers
    can check all-db preservation of the exact pass before it enters a registry. -/
def singleRowPatternPass : Pass := rowPatternShape.toPass "win.row-pattern-optimize"

/-- Production rule `win.row-pattern-optimize`: registers the single-row pattern
    recognition reduction as an expansion rule over the shared scheduling contract.

    The reduction is the unique non-identity branch of `rowPatternShape`: a `matchRows`
    node whose pattern is a singleton list is replaced by the selection `filter p i`.
    This is the whole single-row scope of `MATCH_RECOGNIZE` pattern compilation; all
    multi-row patterns (greedy/reluctant leftmost-longest, `DEFINE` bindings, `MEASURES`
    and `ALL ROWS PER MATCH` output) are left untouched, so no pattern semantics or
    column projection is weakened. -/
def singleRowPattern : Rule :=
  .ofExpansion ⟨"win.row-pattern-optimize", "window", cleanupPhases, 35,
    fun | .matchRows [_] _ => true | _ => false⟩ rowPatternShape

end SummonDB.DAG
