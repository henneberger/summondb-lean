import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.GraphTriadic
open DAG Verification

/-! ## Registry isolation and optimizer -/

/-- Exactly the production `graph.triadic` rule, taken from the real graph
registry and filtered by ID. -/
private def rules := graphRules.filter (·.id == "graph.triadic")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

/-! ## Query shape -/

private def hop : Pred := .eq (.col 1) (.col 2)
private def closure : Pred := .and (.eq (.col 0) (.col 4)) (.eq (.col 3) (.col 5))
private def scan : Node := .scan "knows"

/-- Two-hop wedge over the shared relation `knows`: joins `a -> b` with
`b -> c` on `b = b'`, yielding width-4 rows `[a, b, b', c]`. -/
private def wedge : Node := .join .inner hop 0 1

/-- Existence probe of a closing edge `[x, y]`: tests `a = x` (col 0 vs 4)
and `c = y` (col 3 vs 5). -/
private def probe (kind : JoinKind) (p : Pred) : Node := .join kind p 0 1

/-- Input graph, index 0 = head; operands are relative offsets below the node:
```
0  probe kind closure 0 1   node 1 = wedge, node 2 = closing scan
1  wedge                    node 2, node 3 (both `scan "knows"`)
2  scan "knows"
3  scan "knows"
```
Roots `[0, 2, 3]` expose the probe, the closing scan, and the second wedge
scan. The closing scan (node 2) is shared with the wedge's left edge. -/
private def input (kind : JoinKind) (p : Pred) : MultiRoot :=
  ⟨[probe kind p, wedge, scan, scan], [0, 2, 3]⟩

/-- The exact `graph.triadic` pass, auto mode, on `[probe, wedge, scan, scan]`.

`Expansion.rebuild` folds the list from the tail. Every non-head node is
`.keep` (`⟨[n], 0⟩`); `Rebuild.prepend` sets `translate 0 = 0` and
`translate (i+1) = b.translate i + a.nodes.length`. Step by step:
```
suffix              | graph               | translate
--------------------|---------------------|------------------
[]                  | []                  | id
[scan]              | [scan]              | 0 ↦ 0
[scan, scan]        | [scan, scan]        | 0 ↦ 0, 1 ↦ 1
[wedge, scan, scan] | [wedge, scan, scan] | 0 ↦ 0, 1 ↦ 1, 2 ↦ 2
```
`wedge`'s operands (`0, 1`) go through the identity translation and stay
unchanged.

At the head `n0 = join kind closure 0 1`, `n0.mapRefs translate = n0`. The
applied graph is the rebuilt tail `[wedge, scan, scan]`; `prior · 0` is the
wedge and `kind` is semi/anti, so `triangle` fires with `wedge = 0`,
`close = 1` and returns `⟨[join kind closure (0+1) 0, union false 1 1], 0⟩`
= `[join kind closure 1 0, union false 1 1]`, `output = 0`. In that graph
the union at index 1 reads offsets `1, 1` of `[wedge, scan, scan]`, i.e. a
`DISTINCT` self-union of the closing scan, and the probe reads the wedge at
offset 1 and the union at offset 0.

`prepend` places that 2-node block above `[wedge, scan, scan]`, giving graph
`[join kind closure 1 0, union false 1 1, wedge, scan, scan]` (length 5).
Translation: `0 ↦ 0`, `1 ↦ 0 + 2 = 2`, `2 ↦ 1 + 2 = 3`, `3 ↦ 2 + 2 = 4`. Old
roots `[0, 2, 3]` therefore translate to `[0, 3, 4]`. -/
private def expected (kind : JoinKind) : MultiRoot :=
  ⟨[.join kind closure 1 0, .union false 1 1, wedge, scan, scan], [0, 3, 4]⟩

/-! ## Data, schemas, request -/

private def sources : Schemas := fun name =>
  if name == "knows" then some [.number, .number] else none

/-- `knows` rows: closed triangle `1->2->3` with closing edge `1->3`, a
duplicate closing edge, an open path `4->5->6`, and NULL endpoints. -/
private def data : DB := fun name =>
  if name == "knows" then
    [ [.num 1, .num 2], [.num 2, .num 3], [.num 1, .num 3]
    , [.num 1, .num 3]
    , [.num 4, .num 5], [.num 5, .num 6]
    , [.null, .num 2], [.num 2, .null] ]
  else []

private def request (kind : JoinKind) (p : Pred) (strategy : Strategy) (enabled : Bool) :
    OptimizationRequest :=
  { plan := input kind p, sources, strategy,
    disabled := if enabled then [] else ["graph.triadic"] }

/-! ## Proofs -/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "graph.triadic" ∈ standardRegistry.rules.map (·.id) := by decide

theorem sound :
    "graph.triadic" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB),
      ((Sparse.triangle.toPass "graph.triadic").run m).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request .semi closure strategy true)),
      db.Conforms (request .semi closure strategy true).sources →
      r.plan.validate (request .semi closure strategy true).sources =
        (input .semi closure).validate (request .semi closure strategy true).sources ∧
      r.execute db backend = (input .semi closure).eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => (Sparse.triangle.toPass "graph.triadic").preserves db m, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

/-- The input's explicit root tables, derived directly from `joinRows`.
`hop` only reads columns 1 and 2, so the wedge is
`[[1,2,2,3],[1,2,2,null],[4,5,5,6],[null,2,2,3],[null,2,2,null]]`; `[2,null]`
pairs with nothing and `[2,3]`/`[1,3]` have no successor. `closure` tests
`a[0] = b[0]` and `a[3] = b[1]`; only `[1,2,2,3]` closes (via `[1,3]`), while
`[null,...]` fails SQL equality on NULL and `[4,5,5,6]` needs `[4,6]`. Roots
1 and 2 are the `knows` scans. -/
private def rowsOf : List Table :=
  [[[.num 1, .num 2, .num 2, .num 3]],
   [[.num 1, .num 2], [.num 2, .num 3], [.num 1, .num 3], [.num 1, .num 3],
    [.num 4, .num 5], [.num 5, .num 6], [.null, .num 2], [.num 2, .null]],
   [[.num 1, .num 2], [.num 2, .num 3], [.num 1, .num 3], [.num 1, .num 3],
    [.num 4, .num 5], [.num 5, .num 6], [.null, .num 2], [.num 2, .null]]]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
/-- Independent concrete regression: the rewritten shape by `decide`, the
pinned root tables for both the input and the rewritten pass, and the exact
schema list for all three roots. -/
theorem regression :
    MultiRoot.step (Sparse.triangle.toPass "graph.triadic") (input .semi closure) =
        expected .semi ∧
    (input .semi closure).eval data = rowsOf ∧
    (MultiRoot.step (Sparse.triangle.toPass "graph.triadic") (input .semi closure)).eval data =
        rowsOf ∧
    (MultiRoot.step (Sparse.triangle.toPass "graph.triadic") (input .semi closure)).validate
        sources =
      some [[.number, .number], [.number, .number], [.number, .number]] := by decide

/-- `optimize` must select the rewritten plan when the triadic pass is
enabled and is offered; the baseline is selected when disabled. Rows and
validated schemas must agree with the pinned tables in both cases. -/
private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request .semi closure strategy enabled) | return false
  let shape := if enabled then r.plan == expected .semi else r.plan == input .semi closure
  let baseline := opt.objective (input .semi closure)
  let costOK := if enabled then r.cost ≤ baseline else r.cost == baseline
  return shape && costOK &&
    r.execute data == rowsOf &&
    r.plan.validate sources == some [[.number, .number], [.number, .number], [.number, .number]]

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

/-- Report the actual optimizer winner for the exact pass, so selection is
visible without forcing the cost model. -/
#eval (do
  let some r := opt.optimize (request .semi closure .exact true) | return "none"
  return "selected length=" ++ toString r.plan.graph.length ++
    " cost=" ++ toString r.cost ++
    " rewrite=" ++ toString (r.plan == expected .semi) ++
    " baseline=" ++ toString (opt.objective (input .semi closure)))

/-! ## Anti probes, empty and duplicate edges, and boundary shapes -/

/-- The same shape with an **anti** existence probe: rows with *no* closing
edge. The rewritten plan replaces the closure with a `DISTINCT` self-union, so
it preserves the anti semantics too. -/
private def antiExpected : MultiRoot :=
  ⟨[.join .anti closure 1 0, .union false 1 1, wedge, scan, scan], [0, 3, 4]⟩

/-- With `data`, the wedge rows in order are `[1,2,2,3]`, `[1,2,2,null]`,
`[4,5,5,6]`, `[null,2,2,3]`, `[null,2,2,null]` (the `[null,2]` edge still
forms a wedge because `hop` only reads columns 1 and 2). Only `[1,2,2,3]`
closes via `[1,3]`; the rest have no closing edge (`[null,...]` fails SQL
equality on NULL, and `[4,5,5,6]` needs `[4,6]`). So the anti-join keeps the
four remaining wedge rows. -/
private def antiExpectedRows : List Table :=
  [[[.num 1, .num 2, .num 2, .null], [.num 4, .num 5, .num 5, .num 6],
    [.null, .num 2, .num 2, .num 3], [.null, .num 2, .num 2, .null]],
   [[.num 1, .num 2], [.num 2, .num 3], [.num 1, .num 3], [.num 1, .num 3],
    [.num 4, .num 5], [.num 5, .num 6], [.null, .num 2], [.num 2, .null]],
   [[.num 1, .num 2], [.num 2, .num 3], [.num 1, .num 3], [.num 1, .num 3],
    [.num 4, .num 5], [.num 5, .num 6], [.null, .num 2], [.num 2, .null]]]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
/-- Anti probes rewrite to the same distinct-union shape and keep the
anti-join rows. -/
theorem regressionAnti :
    MultiRoot.step (Sparse.triangle.toPass "graph.triadic") (input .anti closure) =
        antiExpected ∧
    (MultiRoot.step (Sparse.triangle.toPass "graph.triadic") (input .anti closure)).eval data =
        antiExpectedRows := by decide

/-- An empty edge relation: the wedge is empty, both the semi and anti
probes preserve emptiness. -/
private def emptyRows : List Table := [[], [], []]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem regressionEmpty :
    (MultiRoot.step (Sparse.triangle.toPass "graph.triadic") (input .semi closure)).eval
        (fun _ => []) = emptyRows := by decide

/-- Duplicate closing edges and parallel edges are deduplicated by the
triadic pass, so the distinct closing relation still yields one row per
wedge. -/
private def dupData : DB := fun name =>
  if name == "knows" then
    [ [.num 1, .num 2], [.num 1, .num 2], [.num 2, .num 3], [.num 2, .num 3]
    , [.num 1, .num 3], [.num 1, .num 3], [.num 1, .num 3] ]
  else []

/-- With `dupData`: each `[1,2]` pairs with each `[2,3]` giving four wedge
rows `[1,2,2,3]`, all closed by `[1,3]`; the semi probe keeps all four.
Roots 1 and 2 are the duplicated scans. -/
private def dupRows : List Table :=
  [[[.num 1, .num 2, .num 2, .num 3], [.num 1, .num 2, .num 2, .num 3],
    [.num 1, .num 2, .num 2, .num 3], [.num 1, .num 2, .num 2, .num 3]],
   [[.num 1, .num 2], [.num 1, .num 2], [.num 2, .num 3], [.num 2, .num 3],
    [.num 1, .num 3], [.num 1, .num 3], [.num 1, .num 3]],
   [[.num 1, .num 2], [.num 1, .num 2], [.num 2, .num 3], [.num 2, .num 3],
    [.num 1, .num 3], [.num 1, .num 3], [.num 1, .num 3]]]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem regressionDuplicates :
    (input .semi closure).eval dupData = dupRows ∧
    (MultiRoot.step (Sparse.triangle.toPass "graph.triadic") (input .semi closure)).eval
        dupData = dupRows := by decide

/-- A **non-matching boundary**: if the probe is an inner join (not semi or
anti), `triangle` does not fire and the plan is `input` unchanged. -/
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem regressionInnerBoundary :
    MultiRoot.step (Sparse.triangle.toPass "graph.triadic") (input .inner closure) =
      input .inner closure := by decide

/-- A **non-matching boundary**: an existence probe whose wedge uses a
different join predicate never fires the triadic rule. -/
private def wrongWedge : MultiRoot :=
  ⟨[probe .semi closure, .join .inner (.eq (.col 1) (.col 0)) 0 1, scan, scan], [0, 2, 3]⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem regressionNoWedge :
    MultiRoot.step (Sparse.triangle.toPass "graph.triadic") wrongWedge = wrongWedge := by decide

private def checkAnti : Bool := Id.run do
  let some r := opt.optimize (request .anti closure .exact true) | return false
  return r.plan == antiExpected && r.execute data == antiExpectedRows &&
    r.plan.validate sources == some [[.number, .number], [.number, .number], [.number, .number]]

#guard checkAnti

def evidence : Evidence :=
  ⟨"graph.triadic", ``Sparse.triangle, ``sound, ``Optimizer.optimize, ``regression,
   "Triadic existence closure on a two-hop wedge: semi and anti probes, shared scan, NULL and duplicate edges"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.GraphTriadic
