import SummonDB.Tests.Integration.Harness
import SummonDB.Stream.Maintenance

namespace SummonDB.Tests.Integration
open DAG SummonDB.Stream

namespace DeltaCases

private def exercise (m : Maintenance) (g : Graph) (l r expected : Table)
    (hit := true) : Bool := Id.run do
  let db : DB := fun s => if s == "items" then l else r
  let plan : MultiRoot := ⟨g, [0, 0]⟩
  let opt : Optimizer := {stats := {rows := fun _ => 100}}
  let some out := opt.optimize {plan, sources := fun _ => some [.number], strategy := .hep 1}
    | return false
  let some root := out.plan.roots.head? | return false
  let n :: tail := out.plan.graph.drop root | return false
  let fast := m.offer db (read (tables db tail)) n
  return fast.isSome == hit && out.execute db {stream := some m} == [expected, expected] &&
    out.execute db == [expected, expected] && plan.eval db == [expected, expected]

private def source := Node.scan "items"
private def other := Node.scan "history"
private def old := Snapshot.ofTable [[1],[2]]
private def mix : Commit :=
  {base := old, batches := [⟨1, Delta.upsert [1] [1]⟩, ⟨2, Delta.insert [3]⟩]}
private def replay : Commit :=
  {base := old, delivery := .atLeastOnce, batches := [⟨1, Delta.insert [3]⟩, ⟨1, Delta.insert [3]⟩]}
private def cancel : Commit :=
  {base := old, batches := [⟨1, Delta.insert [3]⟩, ⟨2, Delta.delete [3]⟩]}
private def edit : Commit := {base := old, batches := [⟨1, Delta.upsert [1] [3]⟩]}
private def underflow : Commit := {base := old, batches := [⟨1, Delta.delete [9]⟩]}
private def byKey : List Expr := [.col 0]

private def scan (c : Commit) (t : Table) (hit := true) :=
  exercise {commit := some c, keys := byKey} [source] t [] t hit

#guard mix.mode byKey == .append && mix.changes == Delta.insert [3]
#guard scan mix ([[2],[1],[3]])
#guard scan mix [[2],[1]] false
#guard replay.fresh.length == 1 && scan replay [[2],[1],[3]]
#guard scan {replay with delivery := .exactlyOnce} [[2],[1],[3]] false
#guard cancel.changes == [] && scan cancel [[2],[1]]
#guard scan cancel [[2],[1],[3]] false
#guard edit.mode byKey == .upsert && edit.mode [] == .retract && scan edit [[3],[2]]
#guard ({edit with batches := [⟨1, Delta.upsert [1] [2]⟩]} : Commit).mode byKey == .retract
#guard scan underflow [] false

private def split : Maintenance :=
  {batchSize := 2, hotRows := 3, extraShards := 2, distinctEstimate := 4}
private def input : Table := [[1],[2],[1],[3],[.null],[1]]
private def grouped : Node := .aggregate
  {keys := [.col 0], calls := [{fn := .count}, {fn := .countExpr (.col 0), distinct := true}]} 0

#guard ((countPartitions 3 [[1],[1],[1],[1]]).map List.length) == [2,1,1]
#guard split.distinctBuckets input == 3 && ({split with distinctEstimate := 0} : Maintenance).distinctBuckets input == 1
#guard split.salt [[1],[2]] == 1 && split.salt [[1],[1],[1]] == 3
#guard exercise split [grouped, source] input [] [[1,3,1],[2,1,1],[3,1,1],[.null,1,0]]
#guard exercise {split with distinctEstimate := 0, hotRows := 100}
  [grouped, source] input [] [[1,3,1],[2,1,1],[3,1,1],[.null,1,0]]

private def summary : Node := .aggregate {calls := [
  {fn := .count, filter := .gt (.col 0) (.lit 1)}, {fn := .min (.col 0)},
  {fn := .countExpr (.col 0), distinct := true}]} 0

#guard exercise split [summary, source] input [] [[2,1,3]]
#guard exercise {split with commit := some mix} [summary, source] mix.current.toTable [] [[2,1,3]]
#guard exercise {split with commit := some edit} [summary, source] edit.current.toTable [] [[2,2,2]]
#guard exercise {split with commit := some underflow} [summary, source] [] [] [[0,.null,0]]
#guard exercise {split with commit := some edit} [summary, source] [[1],[1]] [] [[0,1,1]]

private def keepKeys : Graph :=
  [.aggregate {keys := [.col 0], calls := []} 0, source]
#guard exercise split keepKeys input [] [[1],[2],[3],[.null]]
#guard exercise split keepKeys [] [] []
#guard exercise split [.union true 0 1, source, other] [[1]] [[1]] [[1],[1]] false

private def unionPlan : Graph := [.union false 0 1, source, other]
#guard exercise split unionPlan [[1],[1],[2]] [[2],[.null],[.null]] [[1],[2],[.null]]
#guard exercise split unionPlan [[1],[2]] [[3]] [[1],[2],[3]]
#guard exercise split unionPlan [[1]] [[1]] [[1]]

#guard exercise split [summary, source] [[5],[6],[1]] [] [[2,1,3]]
#guard exercise split [summary, source] [[.null],[.null]] [] [[0,.null,0]]

private def eq : Pred := .eq (.col 0) (.col 1)
private def joinPlan : Graph := [.join .inner eq 0 1, source, other]
private def dims : Table := [[1],[2],[.null]]
private def joined : Table := [[1,1],[2,2],[1,1],[1,1]]
private def cached : Maintenance := {split with lookup := some (Lookup.build [0] dims)}
#guard exercise split joinPlan input dims joined
#guard exercise {split with hotRows := 10} joinPlan input dims joined
#guard (cached.probe eq input dims).isSome && exercise cached joinPlan input dims joined
#guard (cached.probe eq input [[2]]).isNone && exercise cached joinPlan input [[2]] [[2,2]]

private def antiPlan : Graph := [.join .anti eq 0 1, source, other]
#guard exercise {commit := some edit} antiPlan dims edit.current.toTable [[1],[.null]]
#guard exercise {commit := some edit} antiPlan dims [[1]] [[2],[.null]] false

private def latest : Graph := [.asofJoin {leftTime := 0, rightTime := 0, condition := .const true, rightWidth := some 1} 0 1, source, other]
private def history : Table := [[2],[1],[4]]
private def lookupAt (rows : Table) : Maintenance := {versions := some (.build 0 rows)}
#guard exercise (lookupAt history) latest [[3],[0]] history [[3,2],[0,.null]]
#guard exercise (lookupAt ([9] :: history)) latest [[3],[0]] ([9] :: history) [[3,2],[0,.null]]
#guard exercise (lookupAt history) latest [[3]] ([3] :: history) [[3,3]] false

private def top : Graph := [.sort [{col := 0, descending := true}] 0 (some 2) 0, source]
#guard exercise split top [[1],[2],[3],[2]] [] [[3],[2]]
#guard exercise {split with schema := [.number,.number]} top [[1],[2]] [] [[2],[1]] false

end DeltaCases

def deltaTopics : List (String × String) :=
  [("stream.changelog-infer", "Select append, keyed upsert or retract from consolidated changes and snapshot keys"),
   ("stream.upsert-key", "Validate candidate non-null keys on both snapshots before keyed replacement"),
   ("stream.append-only-promotion", "Promote a CDC commit with only net insertions to append"),
   ("stream.noop-update-filter", "Consolidate equal before and after images before sink dispatch"),
   ("stream.signed-union-cancel", "Cancel two opposite change batches before consolidation"),
   ("stream.duplicate-changes", "Use delivery mode to suppress replayed batch IDs within a commit"),
   ("stream.minibatch", "Consolidate signed batches before one filtered count update"),
   ("stream.local-global", "Merge local counts from two input partitions per group"),
   ("stream.skew-agg-split", "Separate hot and cold groups by observed size for partial counts"),
   ("stream.skew-salted-agg", "Sum salted local counts per hot group"),
   ("stream.skew-salted-minibatch", "Combine salted partial counts across the batch boundary"),
   ("stream.skew-salted-join", "Replicate the right input across salt buckets for large left inputs"),
   ("stream.split-distinct", "Merge per-bucket counts of distinct non-null expression values"),
   ("stream.skew-salted-distinct", "Hash non-null distinct values within hot groups"),
   ("stream.stat-distinct-strategy", "Choose single or multiple distinct buckets by cardinality estimate and group size"),
   ("stream.incremental", "Maintain filtered counts and anti-join matches from signed deltas"),
   ("stream.filtered-agg-pushdown", "Evaluate aggregate filters directly on weighted before and change records"),
   ("stream.monotonic-agg-collapse", "Carry one minimum across an append boundary per group"),
   ("stream.anti-join-zero-count", "Filter left rows by updated right match count including NULL semantics"),
   ("stream.dedup", "Keep the first occurrence of projected group keys across batches"),
   ("stream.dedup-append-fast", "Extend existing unique rows with unseen append rows"),
   ("stream.union-distinct-dedup", "Execute UNION DISTINCT by prefix-stable keep-first state"),
   ("stream.threshold-elision", "Skip distinct thresholding for a duplicate-free combined input"),
   ("stream.temporal-join", "Reuse a descending time index for latest eligible as-of matches"),
   ("stream.temporal-versioned-join", "Rebuild version state on future inserts and reject stale version indexes"),
   ("stream.async-lookup", "Probe cached equijoin buckets asynchronously on the first batch while processing the rest"),
   ("stream.topn", "Bound the ordered buffer for a typed stream with stable ties and a finite fetch")]

end SummonDB.Tests.Integration
