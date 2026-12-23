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

-- One instruction per DAG node, with relative child offsets. Scalars are prefix encoded.
abbrev Code := List Nat
abbrev Parser := StateT Code Option

private def word : Parser Nat := do
  let n :: ns ← get | failure
  set ns
  return n

def parseType : Nat → Option DataType
  | 0 => some .number
  | 1 => some (.scalar .text)
  | 2 => some (.scalar .boolean)
  | 3 => some (.scalar .date)
  | _ => none

private def signedWord : Parser Int := do
  let neg ← word
  let n : Int := ← word
  return if neg == 0 then n else -n

private def many {α} (p : Parser α) : Parser (List α) := do
  (List.range (← word)).mapM fun _ => p

private def boundOp : Parser Native.BoundOp := do
  let some op := Native.BoundOp.ofCode (← word) | failure
  return op

private def exprAux : Nat → Parser Expr
  | 0 => failure
  | depth+1 => do
    match ← word with
    | 0 => return .col (← word)
    | 1 => return .lit (.num (← word))
    | 2 => return .add (← exprAux depth) (← exprAux depth)
    | 3 => return .mul (← exprAux depth) (← exprAux depth)
    | 4 => return .lit (.num (-(← word : Nat) : ℚ))
    | 5 =>
      guard (Catalog.supportsScalar .charLength)
      return .call .charLength (← exprAux depth) (.lit 0)
    | 10 =>
      guard (Catalog.supportsScalar .startsWith)
      return .call .startsWith (← exprAux depth) (← exprAux depth)
    | 12 => return .lit (.scalar (.date (← signedWord)))
    | 13 =>
      let w ← word
      let s ← word
      guard (s ≤ w && w ≤ 38)
      let n ← signedWord
      return .lit (.num (n / (10^s : ℚ)))
    | 44 =>
      guard (Catalog.supportsScalar .like)
      let col ← exprAux depth
      let .lit (.scalar (.text a)) ← exprAux depth | failure
      let .lit (.scalar (.text b)) ← exprAux depth | failure
      return .call .like col (.lit (.text ("%" ++ a ++ "%" ++ b ++ "%")))
    | 40 | 41 | 42 | 43 =>
      let _ ← exprAux depth
      guard (Catalog.supportsScalar .like)
      return .call .like (← exprAux depth) (← exprAux depth)
    | 15 =>
      guard (Catalog.supportsScalar .like)
      return .call .like (← exprAux depth) (← exprAux depth)
    | 16 =>
      guard (Catalog.supportsScalar .year)
      return .call .year (← exprAux depth) (.lit 0)
    | 17 => return .call .subtract (← exprAux depth) (← exprAux depth)
    | 18 => return .call .divide (← exprAux depth) (← exprAux depth)
    | 27 =>
      let op ← boundOp
      match op with
      | .COMPARE_EQUAL | .COMPARE_NOTEQUAL =>
        let eq := Expr.call .equals (← exprAux depth) (← exprAux depth)
        return if op == .COMPARE_EQUAL then eq else .call .boolNot eq (.lit 0)
      | .CONJUNCTION_AND | .CONJUNCTION_OR =>
        let args ← many (exprAux depth)
        let last :: rest := args.reverse | failure
        let f := if op == .CONJUNCTION_AND then Builtin.boolAnd else Builtin.boolOr
        return rest.foldl (fun rhs lhs => .call f lhs rhs) last
      | _ => failure
    | 28 =>
      guard (Catalog.supportsScalar .like)
      return .call .boolNot (.call .like (← exprAux depth) (← exprAux depth)) (.lit 0)
    | 29 => return .mul (.lit (.num (-1))) (← exprAux depth)
    | 19 => return .call .equals (← exprAux depth) (← exprAux depth)
    | 20 => return .call .boolOr (← exprAux depth) (← exprAux depth)
    | 21 => return .call .boolAnd (← exprAux depth) (← exprAux depth)
    | 22 => return .call .boolNot (← exprAux depth) (.lit 0)
    | 23 =>
      let c ← exprAux depth
      let t ← exprAux depth
      let f ← exprAux depth
      -- Canonical nullable count reconstruction, including checkedExport's round trip.
      if let .col i := t then
        if c == .call .equals (.col i) (.col i) && f == .lit 0 then
          return .call (.coalesce .number) t f
      return .call (.coalesce .number) (.call (.guardNum true) c t) (.call (.guardNum false) c f)
    | 24 => return .call (.slice (← word) (← word)) (← exprAux depth) (.lit 0)
    | 25 => return .call (.cast .number) (← exprAux depth) (.lit 1)
    | 26 =>
      let width ← word
      let scale ← word
      return .call (.cast .number) (← exprAux depth) (.lit (.num (width*100+scale : Nat)))
    | 14 => return .lit .null
    | 11 => return .lit (.scalar (.bool ((← word) == 1)))
    | 8 =>
      guard (Catalog.supportsScalar lower)
      return .call lower (← exprAux depth) (.lit 0)
    | 9 =>
      guard (Catalog.supportsScalar upper)
      return .call upper (← exprAux depth) (.lit 0)
    | 6 => return .call (.cast .number) (← exprAux depth) (.lit 0)
    | 7 =>
      let bytes ← (List.range (← word)).mapM fun _ => do return (← word).toUInt8
      let some s := String.fromUTF8? ⟨bytes.toArray⟩ | failure
      return .lit (.text s)
    | _ => failure

private def expr : Parser Expr := do exprAux (← get).length

def disjunction : List Pred → Pred
  | [] => .const false
  | [p] => p
  | p :: ps => .or p (disjunction ps)

-- DuckDB supplies ordered operands and its original bound expression type.
private def boundPredicate (child : Parser Pred) : Parser Pred := do
  let op ← boundOp
  match op with
  | .COMPARE_EQUAL => return .eq (← expr) (← expr)
  | .COMPARE_NOTEQUAL => return .neg (.eq (← expr) (← expr))
  | .COMPARE_NOT_DISTINCT_FROM => return .notDistinct (← expr) (← expr)
  | .COMPARE_DISTINCT_FROM => return .neg (.notDistinct (← expr) (← expr))
  | .COMPARE_GREATERTHAN => return .gt (← expr) (← expr)
  | .COMPARE_LESSTHANOREQUALTO => return .neg (.gt (← expr) (← expr))
  | .COMPARE_LESSTHAN | .COMPARE_GREATERTHANOREQUALTO =>
    let lhs ← expr
    let rhs ← expr
    let lt := Pred.gt rhs lhs
    return if op == .COMPARE_LESSTHAN then lt else .neg lt
  | .COMPARE_IN | .COMPARE_NOT_IN =>
    let lhs :: rhs ← many expr | failure
    guard (!rhs.isEmpty)
    let found := disjunction (rhs.map (.eq lhs ·))
    return if op == .COMPARE_IN then found else .neg found
  | .OPERATOR_IS_NULL => return .isNull (← expr)
  | .OPERATOR_IS_NOT_NULL => return .neg (.isNull (← expr))
  | .OPERATOR_NOT => return .neg (← child)
  | .CONJUNCTION_AND => return Physical.conjoinPreds (← many child)
  | .CONJUNCTION_OR => return disjunction (← many child)
  | _ => failure

private def predAux : Nat → Parser Pred
  | 0 => failure
  | depth+1 => do
    match ← word with
    | 0 => return .const false
    | 1 => return .const true
    | 13 => return .eq (← expr) (.lit (.scalar (.bool true)))
    | 2 => return .eq (← expr) (← expr)
    | 3 => return .gt (← expr) (← expr)
    | 4 => return .notDistinct (← expr) (← expr)
    | 5 => return .isNull (← expr)
    | 6 => return .neg (← predAux depth)
    | 7 => return .and (← predAux depth) (← predAux depth)
    | 8 => return .or (← predAux depth) (← predAux depth)
    | 11 => return .unknown
    | 12 =>
      let lhs ← expr
      return disjunction ((← many expr).map (.eq lhs ·))
    | 9 => boundPredicate (predAux depth)
    | 10 => return .eq (← expr) (.lit (.scalar (.bool true)))
    | _ => failure

def pred : Parser Pred := do predAux (← get).length

private def joinKind : Parser JoinKind := do
  match ← word with
  | 1 => return .left (← word)
  | 2 => return .right (← word)
  | 3 => return .inner
  | 4 => return .full (← word) (← word)
  | 5 => return .semi
  | 6 => return .anti
  | _ => failure

def agg : Parser AggCall := do
  let distinct := (← word) == 1
  let fn ← match ← word with
    | 0 => pure Aggregate.count
    | 1 => pure (Aggregate.countExpr (← expr))
    | 2 => pure (Aggregate.sum (← expr))
    | 3 => pure (Aggregate.min (← expr))
    | 4 => pure (Aggregate.max (← expr))
    | 5 => pure (Aggregate.avg (← expr))
    | _ => failure
  return { fn, distinct, filter := ← pred }

private def sortKeys : Parser (List SortKey) :=
  many (do return SortKey.mk (← word) ((← word) == 1) ((← word) == 1))

private def ranking : Parser WindowFn := do
  match ← word with
  | 0 => return .rowNumber
  | 1 => return .rank
  | 2 => return .denseRank
  | _ => failure

def node : Parser DAG.Node := do
  match ← word with
  | 0 => let id ← word; set ([] : Code); return .scan (toString id)
  | 1 => let i ← word; return .project (← many expr) i
  | 2 => let i ← word; return .filter (← pred) i
  | 3 =>
    let i ← word
    let j ← word
    return .join (← joinKind) (← pred) i j
  | 4 =>
    let i ← word
    let off ← word
    let n ← word
    let keys ← sortKeys
    return .sort keys off (if n == 0 then none else some (n-1)) i
  | 5 =>
    let i ← word
    return .aggregate { keys := ← many expr, calls := ← many agg } i
  | 6 =>
    let i ← word
    let j ← word
    let all := (← word) == 1
    match ← word with
    | 0 => return .union all i j
    | 1 => return .intersect all i j
    | 2 => return .minus all i j
    | _ => failure
  | 7 => let i ← word; return .calc (← pred) (← many expr) i
  | 8 =>
    let ts ← many word
    let some schema := ts.mapM parseType | failure
    return .values schema []
  | 9 =>
    let i ← word
    return .window { partitionBy := ← many word, order := ← sortKeys, functions := ← many ranking } i
  | 10 =>
    let ts ← many word
    let some schema := ts.mapM parseType | failure
    let rows ← many (schema.mapM fun _ => do
      match ← expr with
      | .lit v | .call (.parameter _ v) .. => return v
      | _ => failure)
    return .values schema rows
  | _ => failure

def parseNode (c : Code) : Option DAG.Node := do
  let (n, []) ← node.run c | none
  return n

private def exprColsBelow (n : Nat) : Expr → Bool
  | .col i => i < n
  | .lit _ => true
  | .abs a => exprColsBelow n a
  | .add a b | .mul a b | .call _ a b => exprColsBelow n a && exprColsBelow n b

private def exprColsIn (lo hi : Nat) : Expr → Bool
  | .col i => lo ≤ i && i < hi
  | .lit _ => true
  | .abs a => exprColsIn lo hi a
  | .add a b | .mul a b | .call _ a b => exprColsIn lo hi a && exprColsIn lo hi b

private def exprMapCols (f : Nat → Nat) : Expr → Expr
  | .col i => .col (f i)
  | .lit v => .lit v
  | .abs a => .abs (exprMapCols f a)
  | .add a b => .add (exprMapCols f a) (exprMapCols f b)
  | .mul a b => .mul (exprMapCols f a) (exprMapCols f b)
  | .call op a b => .call op (exprMapCols f a) (exprMapCols f b)

def exprColsSat (ok : Nat → Bool) : Expr → Bool
  | .col i => ok i
  | .lit _ => true
  | .abs x => exprColsSat ok x
  | .add x y | .mul x y | .call _ x y => exprColsSat ok x && exprColsSat ok y

def predColsSat (ok : Nat → Bool) : Pred → Bool
  | .const _ | .unknown => true
  | .eq a b | .gt a b | .notDistinct a b => exprColsSat ok a && exprColsSat ok b
  | .isNull a => exprColsSat ok a
  | .neg p => predColsSat ok p
  | .and p q | .or p q => predColsSat ok p && predColsSat ok q

private def bindSingleRow (input : List Code) (nodes : List (Option DAG.Node))
    (wrappers : List (Nat × List Expr)) (outWidth k l r w : Nat) :
    Option (List (Option DAG.Node) × List (Nat × List Expr) × Nat) := do
  guard (l == 0)
  let j := k+1+r
  let some (.project es 0) ← nodes[j]? | none
  guard (es.length == 1)
  let some (.aggregate g 0) ← nodes[j+1]? | none
  guard (g.keys.isEmpty && g.sets.isNone && g.calls.all fun c =>
    match c.fn with
    | .sum _ | .min _ | .max _ | .avg _ => true
    | _ => false)
  let 21 :: child :: inner :: outer :: fields ← input[j+2]? | none
  guard (outer == w)
  let (q,[]) ← pred.run fields | none
  let (localPreds,correlated) := (DAG.splitConjuncts q).partition (predColsBelow inner)
  guard (!correlated.isEmpty)
  let pairs ← correlated.mapM fun cp =>
    match cp with
    | .eq a b =>
      if exprColsBelow inner a && exprColsIn inner (inner + outWidth) b then
        some (a, exprMapCols (· - inner) b)
      else if exprColsBelow inner b && exprColsIn inner (inner + outWidth) a then
        some (b, exprMapCols (· - inner) a)
      else none
    | _ => none
  let numKeys := pairs.length
  let innerKeys := pairs.map Prod.fst
  let shiftedEs := (List.range numKeys).map Expr.col ++ es.map (exprMapCols (· + numKeys))
  let rhsWidth := numKeys + es.length
  let joinCond := Physical.conjoinPreds
    (pairs.zipIdx.map fun ((_, oe), t) => Pred.eq oe (.col (outWidth + t)))
  let nodes := nodes.set (j+2) (some (.filter (Physical.conjoinPreds localPreds) child))
  let nodes := nodes.set (j+1) (some (.aggregate { g with keys := innerKeys } 0))
  let nodes := nodes.set j (some (.project shiftedEs 0))
  let nodes := nodes.set k (some (.join (.left rhsWidth) joinCond l r))
  let wrapExprs := (List.range outWidth).map Expr.col ++ [Expr.col (outWidth + numKeys)]
  return (nodes, (k, wrapExprs) :: wrappers, outWidth + 1)

private def bindCorrelateChain (input : List Code) (nodes : List (Option DAG.Node))
    (wrappers : List (Nat × List Expr)) (i : Nat) :
    Option (List (Option DAG.Node) × List (Nat × List Expr) × Nat) := do
  guard (i > 0)
  let filterId := i - 1
  let some (.filter p 0) ← nodes[filterId]? | none
  let chainLen := ((input.drop i).takeWhile fun c => c.head? == some 20 || c.head? == some 22).length
  let chain := List.range' i chainLen
  let rowWidth := fun k => match input[k]? with
    | some [20, _, _, 7, w] | some [20, _, _, 8, w] | some (22 :: _ :: _ :: w :: _) => some w
    | _ => none
  let some baseWidth := rowWidth (i + chainLen - 1) | none
  let (other, negFlags) ← chain.foldlM (fun (acc : List Pred × List (Nat × Bool)) k => do
    let some crow := input[k]? | none
    match crow with
    | [20, _, _, 7, w] | 22 :: _ :: _ :: w :: _ =>
      let marker := Pred.eq (.col w) (.lit (.scalar (.bool true)))
      let (marks, rest) := acc.1.partition (fun t => t == marker || t == .neg marker)
      let [m] := marks | none
      return (rest, (k, m == .neg marker) :: acc.2)
    | [20, _, _, 8, _] => return acc
    | _ => failure) (DAG.splitConjuncts p, [])
  let singleMap := (chain.reverse.foldl (fun (acc : List (Nat × Nat) × Nat) k =>
    match input[k]? with
    | some [20, _, _, 8, w] => ((w, baseWidth + acc.2) :: acc.1, acc.2 + 1)
    | _ => acc) ([], 0)).1
  let colOk := fun c => c < baseWidth || (singleMap.lookup c).isSome
  guard (other.all (predColsSat colOk))
  let mapCol := fun c => (singleMap.lookup c).getD c
  let mappedOther := other.map (·.mapExpr (exprMapCols mapCol))
  let nodes := nodes.set filterId (some (.filter (Physical.conjoinPreds mappedOther) 0))
  let (nodes, wrappers, _) ← chain.reverse.foldlM
    (fun (st : List (Option DAG.Node) × List (Nat × List Expr) × Nat) k => do
      let (nodes, wrappers, outWidth) := st
      let some crow := input[k]? | none
      match crow with
      | 22 :: l :: r :: w :: predBytes =>
        guard (l == 0 && outWidth == baseWidth && w == outWidth)
        let neg := (negFlags.lookup k).getD false
        let kind := if neg then JoinKind.anti else JoinKind.semi
        let (q,[]) ← pred.run predBytes | none
        let .eq a b := q | none
        let condition := if neg then Pred.or (.isNull a) (.or (.isNull b) q) else q
        return (nodes.set k (some (.join kind condition l r)), wrappers, outWidth)
      | [20, l, r, 7, w] =>
        guard (l == 0 && outWidth == baseWidth)
        let neg := (negFlags.lookup k).getD false
        let kind := if neg then JoinKind.anti else JoinKind.semi
        let j := k+1+r
        let some (.project _ 0) ← nodes[j]? | none
        let 21 :: child :: inner :: outer :: fields ← input[j+1]? | none
        guard (outer == w)
        let (q,[]) ← pred.run fields | none
        let (localPreds,correlated) := (DAG.splitConjuncts q).partition (predColsBelow inner)
        guard (!correlated.isEmpty && correlated.all (predColsBelow (inner+baseWidth)))
        let layout := (List.range' baseWidth inner ++ List.range baseWidth).map Expr.col
        let condition := (Physical.conjoinPreds correlated).mapExpr (Expr.substCols layout)
        let nodes := nodes.set (j+1) (some (.filter (Physical.conjoinPreds localPreds) child))
        return (nodes.set k (some (.correlate kind condition none l (r+1))), wrappers, outWidth)
      | [20, l, r, 8, w] =>
        bindSingleRow input nodes wrappers outWidth k l r w
      | _ => failure) (nodes, wrappers, baseWidth)
  return (nodes, wrappers, i + chainLen)

-- Bind DuckDB's marker column to the existing correlate IR. The registered
-- decorrelation rule must produce a join before the adapter can export it.
-- Correlated scalar aggregate subqueries (SINGLE joins) are decorrelated into
-- a grouped aggregate joined with a LEFT OUTER join, preserving NULL semantics.
def bindTree (input : List Code) : Option DAG.Graph := do
  let (nodes, wrappers, _) ← input.zipIdx.foldlM
    (fun (st : List (Option DAG.Node) × List (Nat × List Expr) × Nat) (row, i) => do
      let (nodes, wrappers, skipUntil) := st
      if i < skipUntil then return st
      let some tag := row.head? | failure
      if tag != 20 && tag != 22 then return st
      bindCorrelateChain input nodes wrappers i)
    (input.map parseNode, [], 0)
  -- WITH binds a named relation. Each reference gets its own instance.
  -- Rebuild translates the relative child offsets across the inserted nodes.
  let bindRange := fun (scope : List ((Nat × Nat) × DAG.Graph)) (lo len : Nat) => do
    let tail ← (List.range' lo len).reverse.foldlM (fun (tail : DAG.Rebuild) i => do
      match input[i]? with
      | some [24,key,width] =>
        let definition ← scope.lookup (key,width)
        return tail.prepend ⟨definition,0⟩
      | _ =>
        let some (n : DAG.Node) ← nodes[i]? | none
        let translated := n.mapRefs tail.translate
        match wrappers.lookup i with
        | some es => return tail.prepend ⟨[.project es 0, translated], 0⟩
        | none => return tail.prepend (.keep translated)) ⟨[],id⟩
    return tail.graph
  let (bindings, start) ← input.zipIdx.foldlM
    (fun (st : List ((Nat × Nat) × DAG.Graph) × Nat) (row, i) => do
      let (bindings, start) := st
      if i != start then return st
      match row with
      | [23,0,span,key,width] =>
        guard (span > 0 && i+1+span < input.length)
        let definition ← bindRange bindings (i+1) span
        guard (DAG.MultiRoot.single definition).valid
        return (((key,width),definition) :: bindings, i+1+span)
      | _ => return st) ([], 0)
  if bindings.isEmpty && wrappers.isEmpty then return ← nodes.mapM id
  bindRange bindings start (input.length - start)

open SummonDB.Statistics

private def statValue : Parser Cell := do
  match ← expr with
  | .lit v | .call (.parameter _ v) .. => return v
  | _ => failure

structure Source where
  cols : List (ColumnStats × Nat)
  sample : Table
  profile : Option TableProfile

def source (name : String) (rows : Nat) : Parser Source := do
  let cols ← many do
    let ndv ← word
    let bytes ← word
    let lo ← statValue
    let hi ← statValue
    let stats : ColumnStats := { distinct := if ndv == 0 then none else some (min rows ndv)
                                 lower := statNumber lo, upper := statNumber hi }
    return (stats,bytes)
  let sample ← many (cols.mapM fun _ => statValue)
  let provenance : StatProvenance := {method := .sampled sample.length rows}
  let profile := if sample.isEmpty then none else
    let ds := cols.zipIdx.map fun ((c,_),i) =>
      let d := collectSampledColumnDistribution sample rows i
      {d with ndv := c.distinct.getD d.ndv, lowerNum := c.lower.orElse fun _ => d.lowerNum,
              upperNum := c.upper.orElse fun _ => d.upperNum}
    some { name, rowCount := rows, columns := fun i => ds[i]?.getD (collectSampledColumnDistribution [] rows i),
           provenance : TableProfile }
  return {cols,sample,profile}

def statistics (scans : List (String × Code)) (metadata : List Code) : Option (Stats × Stats) := do
  let rows := fun name => ((scans.lookup name).getD []).headD 0
  let sources ← metadata.mapM fun record => do
    let 90 :: id :: fields := record | none
    let name := toString id
    let (s,[]) ← (source name (rows name)).run fields | none
    guard (s.cols.length + 1 == (← scans.lookup name).length)
    return (name,s)
  let col := fun name i => (sources.lookup name).bind fun s => s.cols[i]?
  let provider : StatsProvider := {
    base := {rows, columns := fun name i => ((col name i).map Prod.fst).getD {}}
    profiles := fun name => (sources.lookup name).bind (·.profile)
    width := fun name => (scans.lookup name).map (·.length - 1)
    columnBytes := fun name i => (col name i).map Prod.snd
    sample := fun name => do
      let data := (← sources.lookup name).sample
      guard (!data.isEmpty)
      return {data} }
  let base := provider.toStats
  let refined : Stats := {base with refine := some fun get node fallback => Id.run do
    let e := provider.planStep base get node fallback
    let (pred,i) ← match node with
      | .filter p i | .calc p _ i => pure (p,i)
      | _ => return e
    let input := get i
    let some smp := input.sample | return e
    let n := smp.data.length
    if n == 0 then return e
    let hits := smp.data.countP (test pred)
    if hits == 0 && n < input.rows then return e
    return {e with rows := scaleSampledCount hits n input.rows} }
  return (refined, provider.base)

end DuckDBTest
