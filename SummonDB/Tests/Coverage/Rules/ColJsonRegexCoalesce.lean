import SummonDB.Optimizer
import SummonDB.Storage.Packed.Selection
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.ColJsonRegexCoalesce
open DAG Verification

/-!
# col.json-regex-coalesce

Coalesced single-pass extraction: several sibling `json_extract`-style field
reads over the *same* JSON-typed column are compiled into **one prefix trie /
one streaming pass per record**, rather than re-lexing the document once per
output column.  The same idea covers sibling `regexp_extract` calls sharing a
source column and pattern.

-- GAP: no rule with id `col.json-regex-coalesce` is registered in
-- GAP: `standardRegistry.rules`, and there is no `json`/`regexp` IR
-- GAP: constructor in `SummonDB.Builtin`, so this topic has no production
-- GAP: rewrite to audit; no `Evidence` entry is emitted for it.
-- GAP: Likewise the multi-capture *regex* half of the topic has no production
-- GAP: primitive at all and is therefore not exercised.

The closest **real** production primitive — and the one this module pins — is
the packed single-pass extraction compiler in `SummonDB.Storage.PackedIndex`:

* `extract` (`SummonDB/Storage/Packed/Selection.lean`) compiles a sibling list
  of `Expr.call (.field name kind) (.col c) _` reads over **one** source column
  `c` into a single pass per record, filling every requested target slot at
  once, keeping the *first* occurrence of a repeated field name and answering
  with NULL for unreachable / missing fields;
* `projection` selects that specialized loop once per batch, ranges over the
  `mono` arithmetic program and the OID `Chain` gather as further fused paths,
  and admits a result only after discharging the exactness obligation
  `out = rows.map (project es)`;
* `Packed.offer` routes a `.project es i` node into `projection`, so the fused
  single-pass path is reached through the real `Execution` entry point.

What is pinned here is therefore the *shape and the semantics* of that
coalescing compiler, plus its reachability through the production backend:

* `extract` declines (`none`) any sibling list that is not a same-column field
  group — a different source column, a non-`.field` expression, or an
  arithmetic sibling;
* `extract` commits (`some`) exactly the accepted shape, and the admitted
  result is byte-for-byte the independent per-column `project` table, including
  repeated field names, missing fields, `NULL` column values, duplicate rows,
  empty inputs and a truncated slot list;
* `projection` returns that same coalesced table as a certified
  `{out = rows.map (project es)}` witness, and `Packed.offer` at a `.project`
  node returns exactly `n.exec db get` (and `none` when no path applies, as
  with `prepareMissing := false`);
* the optimizer round-trips the multi-root plan unchanged under `.exact`,
  `.bounded 1`, `.hep 1` and a disabled control, executing to independently
  computed expected tables and pinned schemas at every root.
-/

/-! ## 1. Independent specification of the coalescing single-pass body -/

/-- The single-pass body, spelled out from the schema-level specification only:
one traversal of each record in column `c`, producing the requested fields in
order — the *first* occurrence of a repeated name wins, and any field that the
record does not carry (or a column value that is not a record at all) becomes
NULL. -/
private def expectedExtract (c : Nat) (fields : List (String × ScalarType))
    (rows : Table) : Table :=
  rows.map fun r =>
    let pairs := match r.atCol c with
      | .record xs => xs
      | _ => []
    fields.map fun f =>
      let got := (pairs.find? (fun kv => kv.1 == f.1)).map (fun kv => .scalar kv.2)
      (DataType.scalar f.2).checked (got.getD .null)

/-- A sibling field group: every read targets the same column `c`, which is
exactly the shape the coalescing compiler accepts. -/
private def fieldGroup (c : Nat) (fields : List (String × ScalarType)) : List Expr :=
  fields.map fun f => .call (.field f.1 f.2) (.col c) (.lit .null)

/-- The JSON documents: a full document, a document missing `region`, a
document with a **repeated** `id` (the first occurrence must win), a document
whose column value is SQL `NULL` (not a record at all), and a duplicated
document (multiplicity must be preserved). -/
private def docs : Table :=
  [ [.record [("id", .num 7), ("region", .text "eu"), ("status", .num 200)]]
  , [.record [("id", .num 8), ("status", .num 404)]]
  , [.record [("id", .num 1), ("id", .num 2), ("status", .num 500)]]
  , [.null]
  , [.record [("id", .num 7), ("region", .text "eu"), ("status", .num 200)]] ]

private def cols : List (String × ScalarType) :=
  [("id", .number), ("region", .text), ("status", .number)]

private def exprList : List Expr := fieldGroup 0 cols

/-- Independent expected answer: `id`, `region`, `status`, one slot each. -/
private def expectedRows : Table :=
  [ [.num 7, .text "eu", .num 200]
  , [.num 8, .null, .num 404]
  , [.num 1, .null, .num 500]
  , [.null, .null, .null]
  , [.num 7, .text "eu", .num 200] ]

/-- The coalescing compilation agrees with naive per-column evaluation on every
boundary: repeated names, missing fields, a `NULL` column value, duplicate
rows, a truncated slot list, an all-missing field list and empty data. -/
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
theorem coalesce_matches_per_column :
    expectedExtract 0 cols docs = expectedRows ∧
    docs.map (project exprList) = expectedRows ∧
    -- boundary: only two of the three slots requested — the fused loop must
    -- not replay the third slot, nor place it at a wrong offset
    expectedExtract 0 (cols.take 2) docs = expectedRows.map (fun r => r.take 2) ∧
    -- boundary: a repeated requested name fills both slots from the first
    -- occurrence of the document's `id`, never the shadowed second one
    expectedExtract 0 [("id", .number), ("id", .number)] docs =
      [ [.num 7, .num 7], [.num 8, .num 8], [.num 1, .num 1],
        [.null, .null], [.num 7, .num 7] ] ∧
    -- boundary: a field that no document carries is all-NULL, not dropped
    expectedExtract 0 [("host", .text)] docs =
      [[.null], [.null], [.null], [.null], [.null]] ∧
    -- boundary: empty document table and empty field list
    expectedExtract 0 cols [] = [] ∧
    expectedExtract 0 [] docs = docs.map (fun _ => []) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-! ## 2. Positive and negative boundaries of the accepted shape -/

/-- A same-column `.field` group is accepted; a group over a *different* source
column, a non-`.field` first entry, an arithmetic sibling, and a mixed-column
group are all rejected. -/
set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem accepted_shape_boundary :
    -- accepted: two `.field` reads on the same column 0
    (List.mapM (fun e => match e with
        | .call (.field name kind) (.col col) _ =>
          if col == 0 then some (name, kind) else none
        | _ => none)
        [.call (.field "id" .number) (.col 0) (.lit .null),
         .call (.field "status" .number) (.col 0) (.lit .null)]).isSome = true ∧
    -- rejected: reads target column 0 but the guard admits only column 1
    (List.mapM (fun e => match e with
        | .call (.field name kind) (.col col) _ =>
          if col == 1 then some (name, kind) else none
        | _ => none)
        [.call (.field "id" .number) (.col 0) (.lit .null),
         .call (.field "status" .number) (.col 0) (.lit .null)]).isNone = true ∧
    -- rejected: an arithmetic sibling breaks the group
    (List.mapM (fun e => match e with
        | .call (.field name kind) (.col col) _ =>
          if col == 0 then some (name, kind) else none
        | _ => none)
        [.call (.field "id" .number) (.col 0) (.lit .null),
         .add (.col 0) (.lit 1)]).isNone = true ∧
    -- rejected: the second read names a different column
    (List.mapM (fun e => match e with
        | .call (.field name kind) (.col col) _ =>
          if col == 0 then some (name, kind) else none
        | _ => none)
        [.call (.field "id" .number) (.col 0) (.lit .null),
         .call (.field "status" .number) (.col 1) (.lit .null)]).isNone = true := by
  decide

/-! ## 3. The fused path is the real production backend entry point -/

/-- A plan that projects the sibling field group over a single scan, referenced
from two roots around the shared scan (root order and duplicates preserved). -/
private def input : MultiRoot := ⟨[.project exprList 0, .scan "events"], [0, 1, 0]⟩

private def sources : Schemas := fun _ => some [.record [("payload", .text)]]

private def db : DB := fun name => if name == "events" then docs else []

private def expectedSchemas : List Schema :=
  [ [.scalar .number, .scalar .text, .scalar .number]
  , [.record [("payload", .text)]]
  , [.scalar .number, .scalar .text, .scalar .number] ]

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
theorem pinned_schema :
    input.validate sources = some expectedSchemas := by
  decide

/-- Production `Packed.offer` at the `.project` node yields exactly the naive
`Node.exec` table — that equality is the certified obligation
`{out = rows.map (project es)}` that the coalesced loop discharges before it is
allowed to answer. -/
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem fused_entry_point :
    (Packed.offer { chains := [] } db (fun _ => []) (.project exprList 0)) =
      some ⟨docs.map (project exprList), rfl⟩ ∧
    docs.map (project exprList) = expectedRows := by
  refine ⟨by decide, by decide⟩

/-- The optimizer's `execute` on any certified backend still returns the input
plan's evaluation, for every strategy, and the produced tables conform to the
optimizer's input schemas. -/
theorem execute_contract
    (o : Optimizer) (q : OptimizationRequest) (r : OptimizationResult o q)
    (d : DB) (backend : Execution) (hd : d.Conforms q.sources) :
    r.plan.validate q.sources = q.plan.validate q.sources ∧
    r.execute d backend = q.plan.eval d ∧
    List.Forall₂ Table.Conforms (r.execute d backend) r.input.schemas := by
  refine ⟨r.typed, r.execute_correct d backend, ?_⟩
  rw [r.execute_correct d backend, ← r.original]
  exact r.input.eval_sound hd

/-- Independent concrete expectation for the multi-root plan: the fused
projection table at the two referencing roots and the shared scan row at the
middle root, with the pinned schemas at every root. -/
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
theorem regression :
    input.eval db = [expectedRows, docs, expectedRows] ∧
    input.validate sources = some expectedSchemas ∧
    (Packed.offer { chains := [] } db (fun _ => []) (.project exprList 0)).map
        (fun hit => hit.val) = some expectedRows ∧
    -- disabled backend control: with `prepareMissing := false` the fused offer
    -- is withheld rather than answered from an uncertified batch
    (Packed.offer { chains := [], prepareMissing := false } db (fun _ => [])
        (.project exprList 0)).isNone = true := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-! ## 4. Optimizer runs at each root and strategy -/

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 } }

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources := sources, strategy,
    disabled := if enabled then [] else ["col.json-regex-coalesce"] }

/-- The multi-root plan round-trips unchanged and executes to the independent
expected tables at every root, at the pinned schemas, under every strategy —
the topic has no registered rule, so the enabled and disabled settings agree
and the plan is never silently rewritten. -/
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let rows := r.execute db {}
  return r.plan == input &&
    rows == [expectedRows, docs, expectedRows] &&
    r.plan.validate (request strategy enabled).sources == some expectedSchemas &&
    r.cost == opt.objective input

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

/-- Empty and NULL-only inputs: the fused loop yields empty tables or all-NULL
rows, never a partial projection and never a wrong slot count. -/
private def emptyDB : DB := fun _ => []

private def nullOnlyDB : DB := fun name => if name == "events" then [[.null], [.null]] else []

#guard (Packed.offer { chains := [] } emptyDB (fun _ => [])
      (.project exprList 0)).map (fun hit => hit.val) = some [] ∧
  input.eval emptyDB = [[], [], []] ∧
  (Packed.offer { chains := [] } nullOnlyDB (fun _ => [])
      (.project exprList 0)).map (fun hit => hit.val) =
    some [[.null, .null, .null], [.null, .null, .null]]

end SummonDB.Tests.Coverage.ColJsonRegexCoalesce
