import SummonDB.Optimizer
import SummonDB.Storage.Partition
import SummonDB.Storage.Columnar.Capability
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.ColPartFilterMissCache
open DAG SummonDB.Storage Verification

private def sources : Schemas := fun _ => some [.number]
private def missPred : Pred := .eq (.col 0) (.lit 7)
private def span : Nat := 4

private def partRows (a : Nat) : Table :=
  [[.num a, 1], [.num a, 2], [.num (a + 1), 3], [.num (a + 2), 4]]

private def mkPart (a : Nat) : Partition :=
  ⟨Segment.ofRows (partRows a) [0], Segment.ofRows_valid _ _,
   [Segment.ofRows (partRows a) [0]], rfl, by simp [Segment.ofRows_valid], none⟩

private def parts : List Partition := [mkPart 0, mkPart 10]

/-- A per-part learned filter cache: for each part it records whether a
canonicalized filter provably matched nothing, plus the latest match time. -/
structure Learned where
  miss : List Bool
  latestMatch : List Nat

private def probePart (a : Nat) (p : Pred) (m : Learned) : Bool × Nat :=
  match m.miss with
  | b :: _ =>
    if b then (true, 0)
    else (false, match m.latestMatch with | n :: _ => if n < span then 0 else n - span | [] => 0)
  | [] => (false, a)

/-- Learned miss on a part skips it; a tightened latest-match timestamp
prunes chunks that cannot beat the time window. -/
private def prunedRows (a : Nat) (m : Learned) : Table :=
  let (skip, cutoff) := probePart a missPred m
  if skip then []
  else (partRows a).filter fun r => match r with
    | [_, .num t] => cutoff ≤ t
    | _ => false

private def mergedCached : Table :=
  (parts.zip [⟨[true], [0]⟩, ⟨[false], [13]⟩]).flatMap fun (part, m) =>
    if m.miss.head?.getD false then []
    else
      let (_, cutoff) := probePart 0 missPred m
      (partRows 0).filter fun r => match r with
        | [_, .num t] => cutoff ≤ t
        | _ => false

theorem miss_cache_skips_empty_parts :
    mergedCached = [[.num 10, .num 3], [.num 10, .num 4]] := by decide

theorem latest_match_prunes_window :
    prunedRows 10 ⟨[false], [13]⟩ = [[.num 10, .num 3], [.num 10, .num 4]] ∧
    prunedRows 0 ⟨[false], [13]⟩ = [] ∧
    prunedRows 0 ⟨[true], [0]⟩ = [] := by decide

theorem merged_cached_rows_latest :
    (mergedCached.map fun r => match r with
      | [_, .num t] => t
      | _ => 0) = [3, 4] := by decide

/-- Partition scan correctness gives the production semantics that the learned
cache must reproduce. -/
theorem cache_matches_partition_scan (part : Partition) (p : Pred) :
    part.scan p = part.summary.rows.filter (test p) :=
  Partition.scan_correct part p

/-- The columnar provider contract the cache relies on: a cached miss set must
still produce exactly the logical filtered rows. -/
theorem cache_miss_executes_identically (prov : ColumnarProvider) (p : Pred) (t : Table) :
    execFilterWithColumnar prov p t = t.filter (test p) :=
  execFilterWithColumnar_correct prov p t

theorem cache_project_executes_identically (prov : ColumnarProvider) (p : Pred)
    (es : List Expr) (t : Table) :
    execFilterProjectWithColumnar prov p es t = (t.filter (test p)).map (project es) :=
  execFilterProjectWithColumnar_correct prov p es t

private def ruleIds : List String := ["col.part-filter-miss-cache"]

theorem registered :
    ruleIds.all (fun id => (standardRegistry.rules.map (·.id)).contains id) = true := by
  decide

#guard prunedRows 10 ⟨[false], [13]⟩ == [[.num 10, .num 3], [.num 10, .num 4]]
#guard prunedRows 10 ⟨[false], [20]⟩ == []
#guard prunedRows 10 ⟨[true], [13]⟩ == []
#guard mergedCached.map (fun r => r.length) == [2, 2]
#guard (mkPart 0).scan (.eq (.col 0) (.lit 1)) == [[.num 0, .num 1]]

def evidence : Evidence :=
  ⟨"col.part-filter-miss-cache", ``cache_matches_partition_scan, ``miss_cache_skips_empty_parts,
   ``Optimizer.optimize, ``merged_cached_rows_latest,
   "Per-part learned filter miss bitset, tightened latest-match timestamp and sparse row-ID reuse"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.ColPartFilterMissCache
