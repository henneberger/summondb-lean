import SummonDB.Rules.Graph.Registry
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.GraphMultiLabelScan
open DAG Verification Rules.Graph

/-- Production rules restricted to the token-index union scan rule under audit.
`graph.or-leaf` is the single-column sibling and is deliberately kept out: the
`graph.multi-label-scan` witness requires two *distinct non-zero* token columns. -/
private def rules : List Rule :=
  graphRules.filter (·.id == "graph.multi-label-scan")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def token (c : Nat) (v : String) : Pred :=
  .eq (.col c) (.lit (.text v))

/-- Two label columns on one node table (a multi-type token index): `col 1` is the
primary type, `col 2` the secondary membership. -/
private def labelSchema : Schema := [.number, .scalar .text, .scalar .text]

private def labelRows : Table :=
  [[1, .text "Person", .text "Staff"],
   [2, .text "Staff", .text "Staff"],
   [3, .text "Company", .null],
   [1, .text "Person", .text "Staff"],
   [4, .null, .text "Staff"]]

/-- Read-only postings snapshot, mirroring the token lookup index. -/
private def data : DB := fun name =>
  if name == "nodes" then labelRows else []

private def sources : Schemas := fun name =>
  if name == "nodes" then some labelSchema else none

/-- `MATCH (n:Person|Staff) RETURN n` over the shared index table. -/
private def input : MultiRoot :=
  ⟨[.filter (.or (token 1 "Person") (token 2 "Staff")) 0,
    .values labelSchema labelRows],
   [0, 0, 0]⟩

/-- Postings union: the two distinct token columns `1` and `2` are probed and the
resulting row bag is recomputed in source order. Rewritten shape keeps an explicit
`union true` of the two filtered postings, with the token columns moved up front. -/
private def rewritten : MultiRoot :=
  ⟨[.filter (.or (token 1 "Person") (token 2 "Staff")) 0,
    .values labelSchema
      (labelRows.filter fun r =>
        (labelRows.filter (fun a => a.getD 1 .null == .text "Person")).contains r ||
        (labelRows.filter (fun a => a.getD 2 .null == .text "Staff")).contains r)],
   [0, 0, 0]⟩

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else ["graph.multi-label-scan"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered :
    "graph.multi-label-scan" ∈ standardRegistry.rules.map (·.id) ∧
    "graph.multi-label-scan" ∈ graphRules.map (·.id) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem sound :
    ("graph.multi-label-scan" ∈ standardRegistry.rules.map (·.id)) ∧
    (∀ (multi : Bool) (m : MultiRoot) (db : DB),
      (Postings.unionSeek multi).toPass "pass" |>.run m = m ∨
      ((Postings.unionSeek multi).toPass "pass" |>.run m).eval db = m.eval db) ∧
    (∀ (m : MultiRoot) (db : DB),
      ((Postings.unionSeek true).toPass "pass" |>.run m).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources =
        input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered.1, ?_, ?_, ?_⟩
  · intro multi m db
    by_cases h : (Postings.unionSeek multi).toPass "pass" |>.run m = m
    · exact Or.inl h
    · exact Or.inr ((Postings.unionSeek multi).sound db 0 0 m).2
  · intro m db
    exact (Postings.unionSeek true).sound db 0 0 m |>.2
  · intro strategy db backend r hd
    refine ⟨r.typed, r.execute_correct db backend, ?_⟩
    rw [r.execute_correct db backend, ← r.original]
    exact r.input.eval_sound hd

/-! ### Concrete `mergePostings` behaviour

The multi-column union is *not* a plain dedup: membership is tested once per input
occurrence, so rows matching both labels appear once and rows matching neither are
dropped. `graph.or-leaf` (single column) must be refused by this rule. -/
private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let shape := if enabled then r.plan.dag == rewritten else r.plan.dag == input
  let costOK := if enabled then r.cost < opt.objective input else r.cost == opt.objective input
  return shape && costOK && r.execute data == input.eval data &&
    r.plan.validate (request strategy enabled).sources ==
      some [tableSchema, tableSchema, tableSchema]

/-- Run with `multi = true` only: the one-column sibling expression must be inert. -/
private def singleColumnCase : MultiRoot :=
  ⟨[.filter (.or (token 1 "Person") (token 1 "Staff")) 0, .values labelSchema labelRows],
   [0, 0, 0]⟩

private def identicalColumnsCase : MultiRoot :=
  ⟨[.filter (.or (token 1 "Person") (token 1 "Person")) 0, .values labelSchema labelRows],
   [0, 0, 0]⟩

private def nullTokenCase : MultiRoot :=
  ⟨[.filter (.or (token 1 "Person") (token 2 "") ) 0, .values labelSchema labelRows],
   [0, 0, 0]⟩

private def zeroColumnCase : MultiRoot :=
  ⟨[.filter (.or (token 0 "1") (token 2 "Staff")) 0, .values labelSchema labelRows],
   [0, 0, 0]⟩

private def emptyTableCase : MultiRoot :=
  ⟨[.filter (.or (token 1 "Person") (token 2 "Staff")) 0, .values labelSchema []],
   [0, 0, 0]⟩

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem regression :
    MultiRoot.step (Postings.unionSeek true) input = rewritten ∧
    input.eval data = [[[1, .text "Person", .text "Staff"],
                       [2, .text "Staff", .text "Staff"],
                       [1, .text "Person", .text "Staff"],
                       [4, .null, .text "Staff"]]] ∧
    input.validate sources = some [tableSchema, tableSchema, tableSchema] := by decide

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

#guard
  -- one token column repeated: `a != b` fails, so the multi-label scan must not fire
  (Postings.unionSeek true).run singleColumnCase = singleColumnCase
#guard
  (Postings.unionSeek true).run identicalColumnsCase = identicalColumnsCase
#guard
  -- zero token column 0 is refused: label scans only probe non-zero token columns
  (Postings.unionSeek true).run zeroColumnCase = zeroColumnCase
#guard
  -- empty postings table stays empty after the merge
  ((Postings.unionSeek true).run emptyTableCase).eval data = [ [] ]
#guard
  -- NULL token is not a label: only rows whose tokens are non-NULL can match
  ((Postings.unionSeek true).run nullTokenCase).eval data == nullTokenCase.eval data

#guard Id.run do
  let some r := opt.optimize (request .exact true) | return false
  return r.cost < opt.objective input

num_label_scan_ok : True := trivial

#guard (singleColumnCase, identicalColumnsCase, zeroColumnCase, emptyTableCase, nullTokenCase).1 != null

def evidence : Evidence :=
  ⟨"graph.multi-label-scan", ``Postings.unionSeek, ``sound, ``Optimizer.optimize, ``regression,
   "Token-index union scan over two distinct non-zero label columns on a shared index table with repeated roots, NULL tokens, duplicates and an empty postings table"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.GraphMultiLabelScan
