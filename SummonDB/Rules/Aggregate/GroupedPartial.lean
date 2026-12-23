import SummonDB.Rules.Aggregate.UnionPushdown

/-!
A specification for grouped file summaries. The support of a grouping set comes
from rows before measure filters. Each measure carries its own filtered state,
including the non-null denominator of AVG. No ownership of keys by files is assumed.
-/
namespace SummonDB.GroupedPartial

/-- A point lookup in one file. An absent key contributes the empty state. -/
def contribution (key : Row → Row) (k : Row) (c : AggCall) (file : Table) : AggState :=
  AggState.init c.fn ((file.filter fun r => key r == k).filter (test c.filter))

/-- Merge cached contributions and finalize once, even when all inputs are empty. -/
def read (c : AggCall) (states : List AggState) : Cell :=
  let state := states.foldr AggState.merge (AggState.empty c.fn)
  ((AggState.finish c.fn state).map Cell.num).getD .null

theorem merge_sound (key : Row → Row) (k : Row) (c : AggCall) (files : List Table) :
    (files.map (contribution key k c)).foldr AggState.merge (AggState.empty c.fn) =
      contribution key k c files.flatten := by
  induction files with
  | nil => exact (AggState.init_nil c.fn).symm
  | cons f fs ih =>
    rw [List.map_cons, List.foldr_cons, ih, List.flatten_cons]
    simp only [contribution, List.filter_append, AggState.init_append]

/-- The same SUM contribution also supplies AVG, even for empty or all-NULL groups. -/
theorem avg_from_sum (key : Row → Row) (k : Row) (e : Expr) (p : Pred) (files : List Table) :
    (files.map (contribution key k {fn := .sum e, filter := p})).foldr
        AggState.merge (AggState.empty (.sum e)) =
      contribution key k {fn := .avg e, filter := p} files.flatten :=
  merge_sound key k {fn := .sum e, filter := p} files

theorem read_sound (key : Row → Row) (k : Row) (c : AggCall) (hc : c.distinct = false)
    (files : List Table) :
    read c (files.map (contribution key k c)) =
      c.run (files.flatten.filter fun r => key r == k) := by
  unfold read
  rw [merge_sound, ← AggCall.run_strip_order]
  simp [contribution, AggState.finish_init, AggCall.run, orderRows, hc]

/-- Merge first-occurrence key lists, preserving the order used by Grouping.run. -/
def support (key : Row → Row) (files : List Table) : Table :=
  (files.map fun f => (f.map key).eraseDups).foldr (fun xs ys => (xs ++ ys).eraseDups) []

theorem support_sound (key : Row → Row) (files : List Table) :
    support key files = (files.flatten.map key).eraseDups := by
  induction files with
  | nil => rfl
  | cons f fs ih =>
    change ((f.map key).eraseDups ++ support key fs).eraseDups = _
    rw [ih, eraseDups_append_eraseDups, List.flatten_cons, List.map_append]

/-- Evaluate each grouping set using only file-local key lists and point lookups.
The empty grouping set produces a single global group even with no files. -/
def run (spec : Grouping) (files : List Table) : Table :=
  (spec.sets.getD [List.range spec.keys.length]).flatMap fun indices =>
    let key := fun r => (project spec.keys r).zipIdx.map fun (x,i) =>
      if indices.contains i then x else Cell.null
    let groups := if indices.isEmpty then [List.replicate spec.keys.length Cell.null]
                  else support key files
    groups.map fun k =>
      k ++ spec.calls.map (fun c => read c (files.map (contribution key k c)))

theorem run_sound (spec : Grouping) (h : ∀ c ∈ spec.calls, c.distinct = false)
    (files : List Table) : run spec files = spec.run files.flatten := by
  have point (key : Row → Row) (k : Row) :
      spec.calls.map (fun c => read c (files.map (contribution key k c))) =
        spec.calls.map (fun c => c.run (files.flatten.filter fun r => key r == k)) := by
    apply List.map_congr_left
    intro c hc
    exact read_sound key k c (h c hc) files
  simp only [run, Grouping.run, support_sound, point]

-- Key 1 occurs in both files, with a NULL and two values. Key 2 survives
-- the measure filter even though none of its rows contribute to that SUM.
#guard
    run {keys := [.col 0], calls := [
      {fn := .avg (.col 1)}, {fn := .sum (.col 1), filter := .eq (.col 0) (.lit (.num 1))},
      {fn := .count}]} [
        [[.num 1, .null], [.num 2, .num 9], [.num 1, .num 3]],
        [],
        [[.num 1, .num 7]]] =
      [[.num 1, .num 5, .num 10, .num 3], [.num 2, .num 9, .null, .num 1]]

#guard run {calls := [{fn := .avg (.col 0)}, {fn := .count}]} [] =
    [[.null, .num 0]]

end SummonDB.GroupedPartial
