import DuckDBTest.Bound
import DuckDBTest.Physical
import SummonDB.Factorization.SumRollupRule
import SummonDB.Rules.Stream.JoinWidth
import SummonDB.Statistics.Provider
import SummonDB.Optimizer.Pipeline.Optimize
import SummonDB.Optimizer.Standard
import SummonDB.Optimizer.Evidence
import SummonDB.Optimizer.Result.Conditional
import SummonDB.DAG.Compaction.Dense
import SummonDB.Physical.Access.ScanFilter
import SummonDB.Physical.Access.ScanLayout
import SummonDB.Physical.Access.ScanColumns
import SummonDB.Physical.Join.DynamicFilter
import SummonDB.Physical.Join.RightBuild
import SummonDB.Physical.Join.OrientInner
import SummonDB.Physical.CTE.Schedule
import SummonDB.Physical.Aggregate.PerfectHash
import DuckDBTest.Inventory

open SummonDB

namespace DuckDBTest

open DuckDBTest.IR

open Catalog (countProductSupported splitDecimal scaleSupported)

#guard scaleSupported
#guard splitDecimal
#guard countProductSupported

/-- Only export a representation that decodes to the optimizer's selected reachable DAG.
    The certificate applies to every optimizer, request, rule set and ordered set of roots. -/
def checkedExport {α : Type} {o : Optimizer} {q : OptimizationRequest}
    (r : OptimizationResult o q) (compact : DAG.Compacted)
    (hc : r.plan.compactChecked = some compact) (encode : DAG.MultiRoot → Option α) (decode : α → DAG.MultiRoot) :
    Option {x : α // DAG.Refines (fun db => db.Conforms q.sources) .bag (decode x) q.plan ∧
      (decode x).validate q.sources = q.plan.validate q.sources} := do
  let selected := compact.plan
  let x ← encode selected
  if he : decode x = selected then
    if ht : (decode x).validate q.sources = r.plan.validate q.sources then
      return ⟨x, by
        have eq : r.plan.compact = selected := by simp [DAG.MultiRoot.compact, hc, selected]
        rw [he, ← eq]
        exact (DAG.Refines.of_equivalent r.plan.compact_equivalent).trans r.sound, ht.trans r.typed⟩
    else none
  else none

private def emitExpr : Expr → Option Code
  | .col i => some [0,i]
  | .lit .null => some [14]
  | .lit (.scalar (.num q)) => do
    if q.den == 1 then return [if q.num < 0 then 4 else 1, q.num.natAbs]
    let scale ← (List.range 19).find? fun i => (q * 10^i).den == 1
    let n := (q * 10^scale).num
    guard (n.natAbs < 10^18)
    return [13,18,scale,(decide (n < 0)).toNat,n.natAbs]
  | .lit (.scalar (.date d)) => some [12,(decide (d < 0)).toNat,d.natAbs]
  | .call .like a b => do
    let args := (← emitExpr a) ++ (← emitExpr b)
    -- Two nonempty literal runs bracketed by wildcards are exactly ordered,
    -- nonoverlapping containment. Anchored patterns still need the residual.
    if let .col _ := a then
      if let .lit (.scalar (.text pattern)) := b then
        if !pattern.contains '_' && !pattern.contains '\\' then
          let simple := match pattern.splitOn "%" with
            | ["", s, ""] => some (41, s)
            | [s, ""] => some (42, s)
            | ["", s] => some (43, s)
            | _ => none
          if let some (tag, literal) := simple then
            if !literal.isEmpty then
              let bytes := literal.toUTF8.data.toList
              return [tag,7,bytes.length] ++ bytes.map UInt8.toNat ++ args
        if let [pre, first, second, post] := pattern.splitOn "%" then
          if !pattern.contains '_' && !pattern.contains '\\' && !first.isEmpty && !second.isEmpty then
            if pre.isEmpty && post.isEmpty then
              let x := first.toUTF8.data.toList
              let y := second.toUTF8.data.toList
              return [44] ++ (← emitExpr a) ++ [7,x.length] ++ x.map UInt8.toNat ++
                [7,y.length] ++ y.map UInt8.toNat
            let literal := if first.length > second.length then first else second
            let bytes := literal.toUTF8.data.toList
            return [40,7,bytes.length] ++ bytes.map UInt8.toNat ++ args
    return 15 :: args
  | .call .year a _ => do return 16 :: (← emitExpr a)
  | .call .subtract a b => do return 17 :: (← emitExpr a) ++ (← emitExpr b)
  | .call .divide a b => do return 18 :: (← emitExpr a) ++ (← emitExpr b)
  | .call .equals a b => do return 19 :: (← emitExpr a) ++ (← emitExpr b)
  | .call .boolOr a b => do return 20 :: (← emitExpr a) ++ (← emitExpr b)
  | .call .boolAnd a b => do return 21 :: (← emitExpr a) ++ (← emitExpr b)
  | .call .boolNot a _ => do return 22 :: (← emitExpr a)
  | .call (.coalesce .number) (.call (.guardNum true) c t) (.call (.guardNum false) c' f) => do
    guard (c == c')
    return 23 :: (← emitExpr c) ++ (← emitExpr t) ++ (← emitExpr f)
  | .call (.coalesce .number) (.col i) (.lit (.scalar (.num q))) => do
    guard (q == 0)
    return [23,19,0,i,0,i,0,i,1,0]
  | .call (.slice start len) a _ => do return [24,start,len] ++ (← emitExpr a)
  | .lit (.scalar (.text s)) =>
    let bytes := s.toUTF8.data.toList
    some (7 :: bytes.length :: bytes.map UInt8.toNat)
  | .lit (.scalar (.bool b)) => some [11,b.toNat]
  | .call .startsWith a b => do return 10 :: (← emitExpr a) ++ (← emitExpr b)
  | .call op@(.mapChars _) a _ => do
    let tag ← if op == lower then some 8 else if op == upper then some 9 else none
    return tag :: (← emitExpr a)
  | .call .charLength a _ => do return 5 :: (← emitExpr a)
  | .call (.cast .number) a (.lit (.scalar (.num typ))) => do
    if typ == 0 then return 6 :: (← emitExpr a)
    if typ == 1 then return 25 :: (← emitExpr a)
    return [26,typ.num.natAbs / 100, typ.num.natAbs % 100] ++ (← emitExpr a)
  | .add a b => do return 2 :: (← emitExpr a) ++ (← emitExpr b)
  | .mul a b => do return 3 :: (← emitExpr a) ++ (← emitExpr b)
  | _ => none

-- Preserve the exact right-associated disjunction on round trip. Native IN
-- evaluates the common substring vector once for all literal comparisons.
private def stringMembership (p : Pred) : Option Code := do
  let branches := DAG.splitDisjuncts p
  let some (.eq lhs@(.call (.slice ..) ..) _) := branches.head? | none
  guard (disjunction branches == p)
  let values ← branches.mapM fun branch => do
    let .eq x rhs@(.lit (.scalar (.text _))) := branch | none
    guard (x == lhs)
    emitExpr rhs
  return [12] ++ (← emitExpr lhs) ++ [values.length] ++ values.flatten

private def emitPred : Pred → Option Code
  | .const b => some [b.toNat]
  | .eq e@(.call .like ..) (.lit (.scalar (.bool true))) => do return 13 :: (← emitExpr e)
  | .eq e@(.call .boolNot ..) (.lit (.scalar (.bool true))) => do return 13 :: (← emitExpr e)
  | .eq a b => do return 2 :: (← emitExpr a) ++ (← emitExpr b)
  | .gt a b => do return 3 :: (← emitExpr a) ++ (← emitExpr b)
  | .notDistinct a b => do return 4 :: (← emitExpr a) ++ (← emitExpr b)
  | .isNull a => do return 5 :: (← emitExpr a)
  | .neg p => do return 6 :: (← emitPred p)
  | .and a b => do return 7 :: (← emitPred a) ++ (← emitPred b)
  | .or a b => do
    if let some code := stringMembership (.or a b) then return code
    return 8 :: (← emitPred a) ++ (← emitPred b)
  | .unknown => some [11]

private def emitKind : JoinKind → Code
  | .left w => [1,w] | .right w => [2,w] | .inner => [3]
  | .full l r => [4,l,r] | .semi => [5] | .anti => [6]

private def emitExprs (es : List Expr) : Option Code := do
  return es.length :: (← es.mapM emitExpr).flatten

private def emitAggCall (c : AggCall) : Option Code := do
  let (tag, argCode) ← match c.fn with
    | .count => some (0, [])
    | .countExpr e => (emitExpr e).map (1, ·)
    | .sum e => (emitExpr e).map (2, ·)
    | .min e => (emitExpr e).map (3, ·)
    | .max e => (emitExpr e).map (4, ·)
    | .avg e => (emitExpr e).map (5, ·)
  return [c.distinct.toNat, tag] ++ argCode ++ (← emitPred c.filter)

-- Reuse DuckDB's bound aggregate functions only for the identical grouping specification.
private def emit (input : List Code) : DAG.Node → Option Code
  | .scan s => do return [0, ← s.toNat?]
  | .project es i => do return [1,i] ++ (← emitExprs es)
  | .filter p i => do return [2,i] ++ (← emitPred p)
  | .join k p i j => do return [3,i,j] ++ emitKind k ++ (← emitPred p)
  | .sort keys off fetch i => some ([4,i,off,fetch.map Nat.succ |>.getD 0,keys.length] ++
      keys.flatMap fun k => [k.col,k.descending.toNat,k.nullsFirst.toNat])
  | .aggregate g i => do
    match input.find? fun c => match parseNode c with
      | some (.aggregate g' _) => g == g'
      | _ => false with
    | some code => return [5,i] ++ code.drop 2
    | none =>
      guard (g.sets.isNone && g.calls.all (·.order.isEmpty))
      return [5,i] ++ (← emitExprs g.keys) ++ [g.calls.length] ++
        (← g.calls.mapM emitAggCall).flatten
  | .window w i => do
    match input.find? fun c => match parseNode c with
      | some (.window w' _) => w == w'
      | _ => false with
    | some code => return [9,i] ++ code.drop 2
    | none =>
      let fns ← w.functions.mapM fun
        | .aggregate call (.rows none none) => do
          guard call.order.isEmpty
          match call.fn with
          | .avg _ => none
          | _ => return 3 :: (← emitAggCall call)
        | _ => none
      let ordCode := w.order.flatMap fun k => [k.col, k.descending.toNat, k.nullsFirst.toNat]
      return [9, i, w.partitionBy.length] ++ w.partitionBy ++
        [w.order.length] ++ ordCode ++ [fns.length] ++ fns.flatten
  | .union all i j => some [6,i,j,all.toNat,0]
  | .intersect all i j => some [6,i,j,all.toNat,1]
  | .minus all i j => some [6,i,j,all.toNat,2]
  | .calc p es i => do return [7,i] ++ (← emitPred p) ++ (← emitExprs es)
  | .values s [] => do
    let ts ← s.mapM fun
      | .scalar .number => some 0
      | .scalar .text => some 1
      | .scalar .boolean => some 2
      | .scalar .date => some 3
      | _ => none
    return [8,ts.length] ++ ts
  | .values s rows => do
    let ts ← s.mapM fun
      | .scalar .number => some 0
      | .scalar .text => some 1
      | .scalar .boolean => some 2
      | .scalar .date => some 3
      | _ => none
    let encodedRows ← rows.mapM fun row => do
      guard (row.length == s.length)
      let cells ← row.mapM fun cell => emitExpr (.lit cell)
      return cells.flatten
    return [10, ts.length] ++ ts ++ [rows.length] ++ encodedRows.flatten
  | _ => none

private def decode (codes : List Code) : DAG.MultiRoot :=
  match codes.mapM parseNode with
  | some g => ⟨g,[0]⟩
  | none => .empty

open SummonDB.Statistics

-- Match only layouts certified to be complete scans of the same native table.
-- Prefer the widest covering layout so subsets and permutations agree on a
-- source ID. Each occurrence still has its own physical scan unless shared.
private def coveringScan (layouts : List Code) (sources : Schemas) (name : String)
    (ts : Schema) : Option (String × List Expr) := do
  let id ← name.toNat?
  let some (94 :: _ :: table :: cols) := layouts.find? (fun row => row[1]? == some id) | none
  guard (!cols.isEmpty && cols.length == ts.length)
  let candidates := layouts.filterMap fun
    | 94 :: src :: t :: fields =>
      if t == table && cols.all fields.contains then some (src, fields) else none
    | _ => none
  let first :: rest := candidates | none
  let (src, fields) := rest.foldl (fun best c =>
    if best.2.length < c.2.length then c else best) first
  let schema ← sources (toString src)
  let positions := cols.map fun col => fields.idxOf col
  guard (schema.length == fields.length && positions.mapM (fun k => schema[k]?) == some ts)
  return (toString src, positions.map Expr.col)

-- A bound table GET returns a fixed sequence of requested columns. Expose
-- that projection to the existing structural width analysis.
private def bindColumns (g : DAG.Graph) (sources : Schemas) (projects : String → Bool)
    (layouts : List Code) : DAG.Graph :=
  let result := g.foldr (fun n (tail : DAG.Rebuild) =>
    match n with
    | .scan name =>
      match sources name with
      | some ts =>
        if projects name then
          let (src, es) := (coveringScan layouts sources name ts).getD (name, DAG.identityExprs ts.length)
          tail.prepend ⟨[.project es 0, .scan src],0⟩
        else tail.prepend (.keep n)
      | none => tail.prepend (.keep n)
    | _ => tail.prepend (.keep (n.mapRefs tail.translate))) ⟨[],id⟩
  result.graph

theorem bindColumns_row (r : Row) (schema : Schema) (width : r.length = schema.length) :
    project (DAG.identityExprs schema.length) r = r := by
  rw [← width, DAG.project_identityExprs]

private def parseEvidenceRecord : Code → Option BaseScanEvidence
  | [96, id, hasExact, totalRecords, snapId, fmtVer, delFiles, eqDel, posDel] =>
    let deletedPos := if delFiles == 0 && eqDel == 0 && posDel == 0 then some 0 else none
    some {
      source := toString id
      binding := {
        tableUuid := toString id
        snapshotId := snapId
        formatVersion := fmtVer
        deleteFiles := delFiles
        equalityDeletes := eqDel
        positionDeletes := posDel
      }
      bound := resolveVisibleBound totalRecords deletedPos (eqDel > 0)
      exactCount := if hasExact == 1 then some totalRecords else none
    }
  | _ => none

/-- Pick dependent grouping positions using certified FDs on the final input.
    Keep at least one key, including for a constant relation with no rows.
    Recheck the entire set against the retained columns to exclude cycles. -/
private def dependentKeys (g : Grouping) (fds : DAG.FDSet) : List Nat := Id.run do
  if g.sets.isSome || g.calls.isEmpty || g.keys.length < 2 || fds.isEmpty then return []
  let cols := g.keys.filterMap fun | .col i => some i | _ => none
  if cols.length != g.keys.length || cols.eraseDups.length != cols.length then return []
  let closure := fun ks => Rules.Aggregate.DimJoinPushdown.fdClosure fds ks (fds.length + 1)
  let mut keep := cols
  for c in cols.reverse do
    if keep.length == 1 then break
    let others := keep.erase c
    if (closure others).contains c then keep := others
  let known := closure keep
  if !cols.all known.contains then return []
  return cols.zipIdx.filterMap fun (c,i) => if keep.contains c then none else some i

-- Follow renames down to the input of a computed grouping key.
private def yearSource (graph : DAG.Graph) : Nat → Nat → Nat → Option (Nat × Nat)
  | 0, _, _ => none
  | fuel+1, node, col => do
    match graph[node]? with
    | some (.project es c) | some (.calc _ es c) =>
      match es[col]? with
      | some (.col k) => yearSource graph fuel (node+1+c) k
      | some (.call .year (.col k) _) => Physical.traceProbeColToScan graph (node+1+c) k
      | _ => none
    | some (.filter _ c) => yearSource graph fuel (node+1+c) col
    | _ => none

-- A partial SUM state is opaque. Only pass it through single-use
-- renames and inner joins whose predicates never read the state slot.
private def partialSumSource (graph : DAG.Graph) (widths : List (Option Nat))
    (uses : List Nat) : Nat → Nat → Nat → Option Nat
  | 0, _, _ => none
  | fuel+1, i, col => do
    guard (uses.count i == 1)
    match graph[i]? with
    | some (.aggregate spec _) =>
      let [call] := spec.calls | none
      let .sum _ := call.fn | none
      guard (spec.sets.isNone && !spec.keys.isEmpty && col == spec.keys.length &&
        call == {fn := call.fn})
      return i
    | some (.project es c) =>
      let some (.col k) := es[col]? | none
      guard (es.zipIdx.all fun (e,j) => j == col || exprColsSat (· != k) e)
      partialSumSource graph widths uses fuel (i+1+c) k
    | some (.join .inner p l r) =>
      guard (predColsSat (· != col) p)
      let w ← DAG.read widths (i+1+l)
      if col < w then partialSumSource graph widths uses fuel (i+1+l) col
      else partialSumSource graph widths uses fuel (i+1+r) (col-w)
    | _ => none

private def scanLayoutProfile (scan width : Nat) (record : Code) : Option Physical.ScanLayout := do
  let 89 :: id :: layout :: cols :: groups :: words := record | none
  guard (id == scan && cols == width && cols > 0 && groups > 0)
  let data := words.toArray
  guard (data.size == 3 * cols * groups)
  return ⟨layout, Array.ofFn fun (i : Fin groups) =>
    Array.ofFn fun (j : Fin cols) =>
      let k := 3 * (i.val * cols + j.val)
      ⟨data[k]!, data[k+1]!, data[k+2]!⟩⟩

-- Fuse two inner equijoins over aligned file ranges. The certificate
-- guarantees unique dimension keys and unique bridge key pairs.
private def alignedMerge (graph : DAG.Graph) (uses : List Nat) (profiles : List Code)
    (i : Nat) (layout : Option (List Nat)) : Option Code := do
  guard (layout == some [0,2,3,4,5,8])
  let single := fun (j : Nat) => do
    guard (uses.count j == 1)
    graph[j]?
  let scan := fun (j role : Nat) => do
    let .scan name ← single j | none
    let id ← name.toNat?
    guard (profiles.contains [87,id,role])
    return id
  let projected := fun (j role : Nat) (cols : List Nat) => do
    let .project es c ← single j | none
    guard (es == cols.map Expr.col)
    scan (j+1+c) role
  let some (.join .inner pred l r) := graph[i]? | none
  let keys := Physical.extractEquiSpec 6 pred
  guard (keys.residual == .const true &&
    (keys.keys == [⟨2,1⟩,⟨1,0⟩] || keys.keys == [⟨1,0⟩,⟨2,1⟩]))
  let fact ← projected (i+1+l) 0 [0,1,2,4,5,6]
  let j := i+1+r
  let .project es c ← single j | none
  guard (es == DAG.prefixCols 3)
  let k := j+1+c
  let .join .inner bridgePred bl br ← single k | none
  let onKey := Physical.extractEquiSpec 3 bridgePred
  guard (onKey.residual == .const true && onKey.keys == [⟨0,0⟩])
  let bridge ← projected (k+1+bl) 1 [0,1,3]
  let p := k+1+br
  let .project [.col 0] pc ← single p | none
  let f := p+1+pc
  let .filter test fc ← single f | none
  let dim ← scan (f+1+fc) 2
  let .eq (.call .like (.col 1) (.lit (.text _))) (.lit (.scalar (.bool true))) := test | none
  return [23,fact,bridge,dim] ++ (← emitPred test)

private def finishExport (input decimals integers keyRanges profiles : List Code) (constraints : DAG.TableConstraints) (sources : Schemas)
    (projects : String → Bool) (storage : Stats)
    {o : Optimizer} {q : OptimizationRequest} (r : OptimizationResult o q) :
    Option (List Code) := do
  let stats := o.stats
  let ⟨compact, hc⟩ ← r.plan.compactChecked.attach
  let _ ← checkedExport r compact hc (fun m => m.graph.mapM (emit input)) decode
  guard (r.policy.decisions.all fun (pos,d) =>
    match d with
    | .hashJoin _ => (compact.mapOffset pos).isSome
    | _ => false)
  let compactPolicy : Physical.Policy := {
    decisions := r.policy.decisions.filterMap fun (pos, d) =>
      (compact.mapOffset pos).map (·, d)
  }
  -- After join enumeration, reconsider rollup when most of the hash entry
  -- consists of dimension keys. Charge both passes over the partial groups.
  let base := compact.plan
  let inputStats := DAG.tabulate (DAG.Node.planStats stats) base.graph
  -- A late semi-join move can expose the same grouping used to select
  -- eligible keys. Score the complete rewrite by remaining scan volume.
  let reuse : Option (DAG.Graph × Physical.Policy × List PlanStats) := do
    guard (base.graph.any fun | .join .semi .. => true | _ => false)
    guard (base.graph.countP Factorization.SumRollupRule.equijoinSumRollupAccepts ≥ 2)
    let pushed := base.rebuild DAG.semiBelowInnerExpansion none
    let checked ← DAG.CertifiedPlan.check sources pushed.trim.prune
    let alternatives := DAG.reuseGroupedResultsRule.generate checked.val
    -- A shared scan is cloned at execution for independent consumers.
    -- Count each incoming edge, even when the DAG has one scan node.
    let volume : DAG.MultiRoot → Nat := fun m =>
      let visits := DAG.tabulate (fun (get : Nat → Nat) (n : DAG.Node) =>
        match n with
        | .scan name => stats.rows name
        | _ => (n.refs.map get).sum) m.graph
      (m.roots.map (DAG.read visits)).sum
    let best := alternatives.foldl (fun best a =>
      if volume a.output.dag ≤ volume best then a.output.dag else best) base
    let cleaned ← best.compactChecked
    guard (volume cleaned.plan < volume base && cleaned.plan.validate sources == base.validate sources)
    let joins := Physical.eligibleJoins stats o.weights o.sizing r.policy.maxBuildRows sources cleaned.plan
    return (cleaned.plan.graph, {compactPolicy with decisions := joins.map fun (j,w) => (j,.hashJoin w)},
      DAG.tabulate (DAG.Node.planStats stats) cleaned.plan.graph)
  let rollups := [Factorization.SumRollupRule.rotateRollupExpansion,
    Factorization.SumRollupRule.chainRollupExpansion,
    Factorization.SumRollupRule.equijoinSumRollupExpansion]
  let reduced := base.graph.zipIdx.findSome? fun (node,i) => do
    let .aggregate spec c := node | none
    guard (spec.keys.length ≥ 4 && spec.calls.length == 1)
    let [call] := spec.calls | none
    let .sum _ := call.fn | none
    rollups.findSome? fun rule => do
      let alt := base.rebuild rule (some (base.graph.length - 1 - i))
      guard (alt.graph.length > base.graph.length)
      let cleaned ← alt.compactChecked
      let graph := cleaned.plan.graph
      let estimates := DAG.tabulate (DAG.Node.planStats stats) graph
      let before := (DAG.read inputStats (i+1+c)).rows
      let groups ← graph.zipIdx.findSome? fun (n,j) => do
        let .aggregate partialSpec _ := n | none
        guard (partialSpec.keys.length == 1 && partialSpec.calls.length == 1)
        return (DAG.read estimates j).rows
      guard (groups * 3 < before * spec.keys.length)
      guard (cleaned.plan.validate sources == base.validate sources)
      let joins := Physical.eligibleJoins stats o.weights o.sizing r.policy.maxBuildRows sources cleaned.plan
      return (graph, {compactPolicy with decisions := joins.map fun (j,w) => (j,.hashJoin w)}, estimates)
  let (graph,compactPolicy,inputStats) := (reuse <|> reduced).getD (base.graph,compactPolicy,inputStats)
  let (independent, independentPolicy) := Physical.specializeScanConsumers
    graph compactPolicy (fun i => (DAG.read inputStats i).rows) projects
  let (narrow, policy) := Physical.pruneDemandedColumns sources independent independentPolicy
  let (orientedGraph, orientedPolicy) := Physical.orientInnerGraph stats narrow policy
  let (orientedGraph, orientedPolicy) :=
    Physical.pruneJoinColumns orientedGraph orientedPolicy
  let orientedPlan : DAG.MultiRoot := ⟨orientedGraph, [0]⟩
  let orientedCode ← orientedGraph.mapM (emit input)
  let orientedStats := DAG.tabulate (DAG.Node.planStats stats) orientedGraph
  -- A raw scan has a known bound schema even when pruning has removed the
  -- identity projection used by structural width inference.
  let facts := DAG.tabulate
    (Rules.Aggregate.DimJoinPushdown.schemaWidthKeysFDsProperty sources constraints).derive
    orientedGraph
  let orientedWidths := facts.map (fun entry => entry.1.map List.length)
  let uses := orientedGraph.zipIdx.flatMap fun (node,i) => node.refs.map (i+1+·)
  -- Apply column-only demand in the hash join itself. The remaining
  -- projection restores arbitrary column order and repeated references.
  let joinLayouts := orientedGraph.zipIdx.filterMap fun (node,i) => do
    let .project es c := node | none
    let j := i+1+c
    guard (uses.count j == 1)
    let some (.join .inner pred _ _) := orientedGraph[j]? | none
    let width ← orientedPolicy.widthAt j
    guard ((Physical.extractEquiSpec width pred).residual == .const true)
    let cols ← es.mapM fun | .col k => some k | _ => none
    let (left,right) := cols.eraseDups.partition (· < width)
    guard (!left.isEmpty && !right.isEmpty)
    let layout := left ++ right
    return (j,layout)
  let partials := orientedGraph.zipIdx.filterMap fun (node,i) => do
    let .aggregate spec c := node | none
    let [call] := spec.calls | none
    let .sum (.col k) := call.fn | none
    guard (spec.sets.isNone && call == {fn := call.fn} &&
      spec.keys.all (exprColsSat (· != k)))
    let src ← partialSumSource orientedGraph orientedWidths uses orientedGraph.length (i+1+c) k
    return (src,i)
  let nn := DAG.tabulate (DAG.nonNullProperty constraints).derive orientedGraph
  let prefixes := DAG.scanPrefixes orientedPlan sources projects
  let scanCols := Physical.planScanColumns orientedPlan sources projects
  let scanFilts := Physical.scanFilters orientedPlan
  let calcFilts := Physical.calcScanFilters orientedPlan
  let mayReorder := !profiles.isEmpty && Physical.scanLayoutOrderSafe orientedGraph
    (fun j => (DAG.read facts j).2.2.1) (DAG.read orientedWidths)
  let layoutId := fun (id i : Nat) (cols : List Nat) => Id.run do
    if !mayReorder then return 0
    let some plan := (scanFilts ++ calcFilts.map Prod.fst).find? (·.scanOffset == i) | return 0
    let some width := DAG.read orientedWidths i | return 0
    let retained := if cols.isEmpty then List.range width else cols
    return Physical.chooseScanLayout (profiles.filterMap (scanLayoutProfile id width))
      retained plan.pushed
  let remapDynTargets := fun (targets : List Physical.DynamicFilterTarget) =>
    targets.filterMap fun t =>
      match scanCols.find? (·.scanOffset == t.scanNode) with
      | some scp =>
        if t.scanCol ∈ scp.cols then some { t with scanCol := scp.cols.idxOf t.scanCol }
        else none
      | none => some t
  let emitScanFilter := fun (sf : Physical.ScanFilterSpec) => do
    match sf.op, sf.val with
    | .eq, some v => do return [sf.col, 0] ++ (← emitExpr (.lit v))
    | .lt, some v => do return [sf.col, 1] ++ (← emitExpr (.lit v))
    | .le, some v => do return [sf.col, 2] ++ (← emitExpr (.lit v))
    | .gt, some v => do return [sf.col, 3] ++ (← emitExpr (.lit v))
    | .ge, some v => do return [sf.col, 4] ++ (← emitExpr (.lit v))
    | .isNull, _ => some [sf.col, 5]
    | .isNotNull, _ => some [sf.col, 6]
    | _, none => none
  let out ← orientedCode.zipIdx.mapM fun (c,i) => do
    let rows := min (2^63-1) (DAG.read orientedStats i).rows
    let hash := orientedPolicy.widthAt i
    -- Top-N publishes its first key boundary only to that key's scan.
    -- Retain ties for secondary ordering and skip NULLS FIRST.
    if let some (.sort (key :: _) _ (some n) child) := orientedGraph[i]? then
      if n > 0 && !key.nullsFirst then
        if let some (scan,k) := Physical.traceProbeColToScan orientedGraph (i+1+child) key.col then
          if let [target] := remapDynTargets [⟨0,scan,k⟩] then
            return [0,rows,0] ++ c ++ [target.scanNode,target.scanCol,key.descending.toNat]
    if let [0,id] := c then
      let cols := ((scanCols.find? (·.scanOffset == i)).map (·.cols)).getD []
      let suffix := if profiles.isEmpty then [] else [layoutId id i cols]
      return [0,rows,0,0,id,cols.length] ++ cols ++ suffix
    if let some (.project es child) := orientedGraph[i]? then
      if let some layout := joinLayouts.lookup (i+1+child) then
        let es' := es.map (Physical.remapExpr layout)
        if es' == DAG.prefixCols layout.length then return [0,rows,0,20,child]
        return [0,rows,0,1,child] ++ (← emitExprs es')
      if let some scp := scanCols.find? (fun p => p.consumerOffset == i && p.outerProjectOffset.isNone) then
        let es' := es.map (Physical.remapExpr scp.cols)
        if es' == DAG.prefixCols scp.cols.length then
          return [0, rows, 0, 12, child, scp.cols.length]
        else
          return [0, rows, 0, 1, child] ++ (← emitExprs es')
      if let some scp := scanCols.find? (fun p => p.outerProjectOffset == some i) then
        let es' := es.map (Physical.remapExpr scp.cols)
        return [0, rows, 0, 1, child] ++ (← emitExprs es')
    if let some (_,width) := prefixes.lookup i then
      let 1 :: child :: _ := c | none
      return [0,rows,0,12,child,width]
    if let some (.filter p child) := orientedGraph[i]? then
      if let 13 :: tag :: _ := (← emitPred p) then
        if [41,42,43].contains tag then
          let target := i+1+child
          if let some (.scan _) := orientedGraph[target]? then
            let cols := scanCols.find? (·.consumerOffset == i)
            let p' := (cols.map (fun scp => Physical.remapPred scp.cols p)).getD p
            return [0,rows,0,18,child] ++ (← emitPred p')
      if let some scp := scanCols.find? (·.consumerOffset == i) then
        let p' := Physical.remapPred scp.cols p
        let (pushed, residual) := Physical.splitScanFilter p'
        if !pushed.isEmpty then
          if let some encodedSpecs := pushed.mapM emitScanFilter then
            let residualCode ←
              if residual == .const true then some [] else emitPred residual
            return [0, rows, 0, 13, child, pushed.length] ++
              encodedSpecs.flatten ++ residualCode
        return [0, rows, 0, 2, child] ++ (← emitPred p')
      if let some sfAssign := scanFilts.find? (·.filterOffset == i) then
        if !sfAssign.pushed.isEmpty then
          if let some encodedSpecs := sfAssign.pushed.mapM emitScanFilter then
            let residualCode ←
              if sfAssign.residual == .const true then some [] else emitPred sfAssign.residual
            return [0, rows, 0, 13, child, sfAssign.pushed.length] ++
              encodedSpecs.flatten ++ residualCode
    if let some (.calc p es child) := orientedGraph[i]? then
      if let some scp := scanCols.find? (·.consumerOffset == i) then
        let p' := Physical.remapPred scp.cols p
        let es' :=
          if scp.outerProjectOffset.isSome || scp.outerAggregateOffset.isSome then
            DAG.prefixCols scp.cols.length
          else
            es.map (Physical.remapExpr scp.cols)
        let (pushed, residual) := Physical.splitScanFilter p'
        if !pushed.isEmpty then
          if let some encodedSpecs := pushed.mapM emitScanFilter then
            if es' == DAG.prefixCols scp.cols.length then
              let residualCode ←
                if residual == .const true then some [] else emitPred residual
              return [0, rows, 0, 13, child, pushed.length] ++
                encodedSpecs.flatten ++ residualCode
            if let some encodedExprs := es'.mapM emitExpr then
              let hasRes := if residual == .const true then 0 else 1
              let residualCode ←
                if hasRes == 0 then some [] else emitPred residual
              return [0, rows, 0, 14, child, pushed.length] ++
                encodedSpecs.flatten ++ [hasRes] ++ residualCode ++
                [es'.length] ++ encodedExprs.flatten
        if es' == DAG.prefixCols scp.cols.length then
          return [0, rows, 0, 2, child] ++ (← emitPred p')
        return [0, rows, 0, 7, child] ++ (← emitPred p') ++ (← emitExprs es')
      if let some (sfAssign, _) := calcFilts.find? (·.1.filterOffset == i) then
        if !sfAssign.pushed.isEmpty then
          if let some encodedSpecs := sfAssign.pushed.mapM emitScanFilter then
            if let some encodedExprs := es.mapM emitExpr then
              let hasRes := if sfAssign.residual == .const true then 0 else 1
              let residualCode ←
                if hasRes == 0 then some [] else emitPred sfAssign.residual
              return [0, rows, 0, 14, child, sfAssign.pushed.length] ++
                encodedSpecs.flatten ++ [hasRes] ++ residualCode ++
                [es.length] ++ encodedExprs.flatten
    if let some (.aggregate g child) := orientedGraph[i]? then
      let layout := scanCols.find? (fun p =>
          (p.consumerOffset == i && p.outerProjectOffset.isNone && p.outerAggregateOffset.isNone) ||
          p.outerAggregateOffset == some i)
      -- Certify decimal positions against the original signature before the
      -- scan remap. Factoring SUM inputs preserves the order of all calls.
      let eligible := decimals.filterMap fun record => do
        let 91 :: id :: indices := record | none
        let raw ← input[id]?
        guard splitDecimal
        if raw.drop 2 != c.drop 2 then
          let some (.aggregate orig _) := parseNode raw | none
          let (reduced, es) ← Physical.factorSumInputs orig
          guard (reduced == g)
          let proj := i + 1 + child
          let some (.project actual src) := orientedGraph[proj]? | none
          if actual != es then
            -- Column demand can insert a narrowing projection below the
            -- factored expressions. Compare in the original input layout.
            let some (.project cols _) := orientedGraph[proj+1+src]? | none
            guard (cols.all fun | .col _ => true | _ => false)
            guard (actual.map (Lineage.projection cols).substitute == es)
        return indices
      let g' := layout.map (fun scp => Physical.remapGrouping scp.cols g) |>.getD g
      let body ← if layout.isSome then emit [] (.aggregate g' child) else some c
      if partials.any (·.1 == i) then return [0,rows,0,16] ++ body
      if partials.any (·.2 == i) then return [0,rows,0,19] ++ body
      -- Resolve native type and range facts before scan-column remapping.
      -- Only the ordinary aggregate body uses the remapped positions.
      let src := i+1+child
      let profile := fun (col kind : Nat) => do
        let (scan,k) ← Physical.traceProbeColToScan orientedGraph src col
        let .scan name ← orientedGraph[scan]? | none
        let id ← name.toNat?
        keyRanges.findSome? fun
          | [95,s,c,lo,hi,t] => if s == id && c == k && t == kind then some (lo,hi) else none
          | _ => none
      if let some (lo,hi) := Physical.planDenseSum g (DAG.read orientedStats src).rows
          (fun k => profile k 2) (fun k => (profile k 3).isSome) then
        -- File tasks can finish groups independently only on a bare scan
        -- (possibly column projected) certified disjoint on this exact key.
        let ordered : Option (List Nat) := do
          let ⟨[.col key], none, [⟨.sum (.col value), false, .const true, []⟩]⟩ := g | none
          let (scan,k) ← Physical.traceProbeColToScan orientedGraph src key
          let (other,v) ← Physical.traceProbeColToScan orientedGraph src value
          guard (other == scan && uses.count src == 1 && uses.count scan == 1)
          if scan != src then
            let some (.project es c) := orientedGraph[src]? | none
            guard (src + 1 + c == scan && es.all fun e => match e with
              | .col _ => true
              | _ => false)
          let .scan name ← orientedGraph[scan]? | none
          let id ← name.toNat?
          guard (profiles.any fun
            | [88,s,col,files] => s == id && col == k && files > 1
            | _ => false)
          return [22,id,k,v]
        if let some instruction := ordered then return [0,rows,0] ++ instruction ++ body
        return [0,rows,0,21,lo,hi] ++ body
      let scales := g.calls.zipIdx.filterMap fun (call,j) => do
        let .sum (.mul (.col col) (.lit (.scalar (.num k)))) := call.fn | none
        guard (layout.isNone && scaleSupported && call == {fn := call.fn})
        let idx := i+1+child
        let scan := (prefixes.lookup idx).map Prod.fst |>.getD idx
        let .scan name ← orientedGraph[scan]? | none
        let id ← name.toNat?
        guard (integers.any fun r => r[1]? == some id && (r.drop 2).contains col)
        guard (Native.safeScale (storage.columns name col) k)
        return (j,g.calls.length)
      -- Non-null facts refer to the input before scan remapping. Call indices
      -- are unchanged by remapping, so transmit slots in the original order.
      let totals := Native.sharedTotals g.calls eligible.flatten
      let shared := Native.sharedDenominators g.calls (DAG.read nn (i+1+child)) totals ++
        scales.map (fun (a,b) => (a,b,none))
      -- The one-past-last call slot denotes a dependent group key. Keep
      -- call rewrites separate so both layouts use original slot numbers.
      let deps := if shared.isEmpty then dependentKeys g (DAG.read facts (i+1+child)).2.2.2 else []
      if !deps.isEmpty then
        return [0, rows, deps.length] ++ deps.flatMap (fun j => [g.calls.length,j,0]) ++ body
      -- A small NDV alone cannot bound an array index. Require native scan
      -- bounds for every key and reserve a separate slot for NULL.
      let perfect : Option Code := do
        guard (!keyRanges.isEmpty)
        let decision ← Physical.planPerfectHashAgg stats orientedGraph i
        let ranges ← decision.groupCols.mapM fun col => do
          let year := yearSource orientedGraph orientedGraph.length (i+1+child) col
          let (scan,k) ← year <|> Physical.traceProbeColToScan orientedGraph (i+1+child) col
          let .scan name ← orientedGraph[scan]? | none
          let id ← name.toNat?
          let record ← keyRanges.find? (fun z => z[1]? == some id && z[2]? == some k)
          if year.isSome then
            let [95,_,_,lo,hi,1] := record | none
            guard (lo ≤ hi && hi - lo < 1024)
            return (lo, Physical.bitsForRange (hi - lo + 1))
          let [95,_,_,lo,hi] := record | none
          guard (0 < lo && lo ≤ hi && hi < 128)
          return (lo, Physical.bitsForRange (hi - lo + 1))
        guard ((ranges.map Prod.snd).sum ≤ Physical.maxPerfectHashBits)
        return [15, ranges.length] ++ ranges.flatMap (fun (lo,b) => [lo,b])
      return [0, rows, shared.length] ++
        shared.flatMap (fun (a,b,d) => [a,b,(d.map Nat.succ).getD 0]) ++ perfect.getD [] ++ body
    if let some (.join kind pred l r) := orientedGraph[i]? then
      if mayReorder && profiles.any (·.head? == some 87) then
        if let some merge := alignedMerge orientedGraph uses profiles i (joinLayouts.lookup i) then
          return [0,rows,0] ++ merge
      -- A filtered NOT IN is precisely NOT mark, including UNKNOWN
      -- for a nullable probe or build and TRUE for an empty build.
      if kind == .anti then
        if let .or (.isNull a) (.or (.isNull b) (.eq x y)) := pred then
          if let some width := DAG.read orientedWidths (i+1+l) then
            if let .col u := a then
              if let .col v := b then
                if a == x && b == y && decide (u < width) != decide (v < width) then
                  return [width+1,rows,0,3,l,r,Native.Operator.HASH_JOIN.code,0,7] ++
                    (← emitPred (.eq x y))
      let op := match hash, kind, pred, DAG.read orientedWidths (i+1+l) with
        | none, .inner, .gt a b, some width =>
          if exprColsSat (· < width) a && exprColsSat (· ≥ width) b &&
              !exprColsSat (fun _ => false) a && !exprColsSat (fun _ => false) b then
            Native.Operator.NESTED_LOOP_JOIN
          else Native.joinOperator hash kind pred
        | _, _, _, _ => Native.joinOperator hash kind pred
      let rightSemiAnti :=
        hash.isSome && Physical.planRightBuildSemiAnti stats orientedGraph orientedPolicy i
      if rightSemiAnti then
        let lw ← DAG.read orientedWidths (i + 1 + l)
        let rw ← DAG.read orientedWidths (i + 1 + r)
        let swappedPred := Physical.swapJoinPred lw rw pred
        let spec := Physical.extractEquiSpec rw swappedPred
        let rkindCode := match kind with | .semi => 9 | .anti => 10 | _ => 3
        let keysCode ← emitPred spec.keysPred
        let residual ← if spec.residual == .const true then some [] else emitPred spec.residual
        let targets := remapDynTargets (Physical.planDynamicJoinFiltersRight orientedGraph orientedPolicy i)
        let dynCode := targets.length :: targets.flatMap fun t => [t.condIdx, t.scanNode, t.scanCol]
        return [rw + 1, rows, 0, 3, r, l, op.code] ++ dynCode ++ [rkindCode] ++ keysCode ++ residual
      else
        let body ← match hash with
          | some width => do
            let spec := Physical.extractEquiSpec width pred
            let keys ← emit input (.join kind spec.keysPred l r)
            let residual ← if spec.residual == .const true then some [] else emitPred spec.residual
            pure (keys ++ residual)
          | none => some c
        let 3 :: left :: right :: args := body | none
        let dynCode :=
          if hash.isSome then
            let targets := remapDynTargets (Physical.planDynamicJoinFilters orientedGraph orientedPolicy i)
            targets.length :: targets.flatMap fun t => [t.condIdx, t.scanNode, t.scanCol]
          else []
        let layout := match joinLayouts.lookup i with
          | some cols => [17,cols.length] ++ cols
          | none => []
        return [hash.map Nat.succ |>.getD 0, rows, 0] ++ layout ++ [3,left,right,op.code] ++ dynCode ++ args
    guard hash.isNone
    return [0, rows, 0] ++ c
  let schedule := o.registry.schedule q.disabled
  let cert := r.certificate
  guard (cert.stepsRemaining == 0 && cert.stepsExecuted == cert.steps.length &&
    cert.stepsExecuted == schedule.length + Optimizer.Candidate.physicalDepth q &&
    r.selected.eligible.length ≤ Optimizer.Candidate.physicalDepth q)
  let orders := (schedule.zip cert.steps).foldl (fun n (rule,step) =>
    if rule.id == "order.dp" then n + step.generatedCandidates else n) 0
  let physical := ((cert.steps.drop schedule.length).map (·.generatedCandidates)).sum
  let cteProds := Physical.cteProducers orientedGraph
  return ([o.registry.rules.length, schedule.length, r.cost, r.selected.eligible.length,
    r.policy.decisions.length, cert.stepsExecuted, orders, physical, cert.complete.toNat,
    cteProds.length] ++ cteProds) :: out

private def optimizeWith (disabled : List String) (wire : List Code)
    (useExactCounts : Bool := false) : Option (List Code) := do
  let (fkRecs,wire) := wire.partition (fun c => c.head? == some 99)
  let (pkRecs,wire) := wire.partition (fun c => c.head? == some 98)
  let (nnRecs,wire) := wire.partition (fun c => c.head? == some 97)
  let (evidenceRecs,wire) := wire.partition (fun c => c.head? == some 96)
  let (keyRanges,wire) := wire.partition (fun c => c.head? == some 95)
  let (layouts,wire) := wire.partition (fun c => c.head? == some 94)
  let (pushable,wire) := wire.partition (fun c => c.head? == some 93)
  let (integers,wire) := wire.partition (fun c => c.head? == some 92)
  let (decimals,rest) := wire.partition (fun c => c.head? == some 91)
  let (metadata,rest) := rest.partition (fun c => c.head? == some 90)
  let (profiles,input) := rest.partition (fun c => c.head? == some 89 || c.head? == some 88 || c.head? == some 87)
  let graph ← bindTree input
  let scans := input.filterMap fun
    | 0 :: id :: meta => some (toString id, meta)
    | _ => none
  let sources : Schemas := fun name => do
    let _ :: ts ← scans.lookup name | none
    ts.mapM parseType
  let projects := fun (name : String) => pushable.any fun record => record[1]? == name.toNat?
  let graph := bindColumns graph sources projects layouts
  let (stats, storage) ← statistics scans metadata
  let o : Optimizer := {
    stats
    registry := (Catalog.standard stats).filter fun r =>
      r.family != "graph" && r.family != "recursion" && r.family != "storage" &&
      (r.family != "stream" || r.id == "stream.join-state-prune") &&
      r.id != "order.genetic" && r.id != "order.greedy" && r.id != "order.graph-simplify" &&
      r.id != "order.inner-comm"
  }
  let disabled := if countProductSupported then disabled else "agg.factor-product" :: disabled
  -- No native dependent-apply operator. Keep the executable semi join
  -- instead of requesting the inverse transformation to lateral APPLY.
  -- The native executor consumes operator trees. Never alias physical
  -- operators across consumers or reuse intermediate query results.
  let disabled := ["subq.in-to-exists","factor.equijoin-count-rollup"] ++ disabled
  let q : OptimizationRequest := {
    plan := ⟨graph,[0]⟩, sources, disabled, strategy := .bounded 4,
    streamAggregates := false }
  let baseEvidence := evidenceRecs.filterMap parseEvidenceRecord
  if baseEvidence.isEmpty && nnRecs.isEmpty && pkRecs.isEmpty && fkRecs.isEmpty then
    let r ← Optimizer.optimize o q
    finishExport input decimals integers keyRanges profiles DAG.TableConstraints.none sources projects storage r
  else
    let nonNullList : List (String × List Nat) := nnRecs.filterMap fun
      | 97 :: id :: cols => some (toString id, cols)
      | _ => none
    let pkPairs : List (String × DAG.CandidateKeySpec) := pkRecs.filterMap fun
      | 98 :: id :: cols =>
        if cols.isEmpty then none
        else some (toString id, { cols, nullsNotDistinct := true })
      | _ => none
    let pkNames := (pkPairs.map Prod.fst).eraseDups
    let keyList : List (String × List DAG.CandidateKeySpec) :=
      pkNames.map fun name =>
        (name, pkPairs.filterMap fun (n, k) => if n == name then some k else none)
    let constraints : DAG.TableConstraints :=
      DAG.TableConstraints.ofLists (nonNull := nonNullList) (keys := keyList)
    let fkSpecs : List Factorization.LeftJoinHistogram.ForeignKeySpec := fkRecs.filterMap fun
      | [99, childId, childCol, parentId, parentCol] =>
        some {
          childTable := toString childId
          childCol := childCol
          parentTable := toString parentId
          parentCol := parentCol
        }
      | _ => none
    let fks : Factorization.LeftJoinHistogram.ForeignKeys := { specs := fkSpecs }
    let ev : EvidenceBundle := {
      base := baseEvidence
      constraints
      fks
      useExactCounts
    }
    let cr ← o.optimizeWithEvidence q ev
    finishExport input decimals integers keyRanges profiles ev.toTableConstraints sources projects storage cr.result

-- With composition disabled both projections must survive export.
private def pair : List Code := [[1,0,2,0,0,0,1], [1,0,2,0,1,0,0], [0,2,100,0,0]]
#guard ((optimizeWith [] pair).map List.length) == some 3
#guard ((optimizeWith ["proj.compose"] pair).map List.length) == some 4
#guard (optimizeWith [] [[1,0,1,0,2],[0,1,100,0]]).isNone

-- Captured post-bind EXISTS over two scans. Only the registry can unnest it.
private def correlated : List Code := [
  [4,0,0,0,1,0,0,0], [1,0,1,0,0], [2,0,2,0,1,11,1], [20,0,1,7,1],
  [0,4,4,0], [1,0,6,0,0,0,1,0,2,0,3,0,4,0,5],
  [21,0,6,1,7,2,0,0,0,6,3,0,2,0,1], [0,7,4,0,0,0,0,0,0]]
#guard (optimizeWith [] (correlated ++ [[93,4],[93,7]])).isSome
#guard (optimizeWith ["decorrelate.unnest"] (correlated ++ [[93,4],[93,7]])).isNone

-- Equality delete upper-bound: COUNT(*) is NOT short-circuited when equality_deletes > 0,
-- while OFFSET > N still eliminates to empty (tag 8).
private def eqDelCountWire : List Code :=
  [[5, 0, 0, 1, 0, 0, 1], [0, 1, 25, 0], [96, 1, 0, 25, 1, 3, 1, 1, 0]]
private def eqDelOffsetWire : List Code :=
  [[4, 0, 100, 0, 0], [0, 1, 25, 0], [96, 1, 0, 25, 1, 3, 1, 1, 0]]
#guard ((optimizeWith [] eqDelCountWire).map fun out =>
  out.drop 1 |>.any fun r => r[3]? == some 0) == some true
#guard ((optimizeWith [] eqDelOffsetWire).map fun out =>
  out.drop 1 |>.any fun r => r[3]? == some 8) == some true

end DuckDBTest

@[extern "l_runDuckDB"]
opaque runDuckDB (rewrite : List (List Nat) → Option (List (List Nat))) : IO Unit

def main : IO Unit := do
  let useExact := (← IO.getEnv "SUMMON_USE_EXACT_COUNTS") == some "1"
  runDuckDB (fun wire => DuckDBTest.optimizeWith [] wire useExact)
