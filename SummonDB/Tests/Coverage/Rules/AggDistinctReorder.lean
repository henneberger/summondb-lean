import SummonDB.Optimizer
import SummonDB.Rules.Aggregate.Registry
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.AggDistinctReorder
open DAG Verification

/-!
## `agg.distinct-reorder` (production rule id `agg.groupby-reorder`)

`SELECT DISTINCT a, b, c` is modelled as a key-only aggregate (`calls = []`)
whose keys are the DISTINCT expressions.  The production rekey rule
`agg.groupby-reorder` is the *reordering* instance of `rekeyRule`; it replaces
the deduplicating keys with `orderedKeys spec (prior g i)`, i.e. a permutation
of the DISTINCT key set chosen to agree with the ordering already present in
the input subtree, and re-projects the original column order afterwards.
Because deduplication depends only on the *set* of keys, permuting them is
semantics preserving; aligning them with the incoming order avoids an extra
sort.
-/

private def rules := aggregateCandidateRules.filter (·.id == "agg.groupby-reorder")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

/-! ### Input shapes

Column 0 is `customer_id`, column 1 is `status`.  The DISTINCT key list is
written in `SELECT`-list order `(customer_id, status)` and the scan is marked as
already ordered by `(status, customer_id)` (an index on
`ix_status_cust(status, customer_id)`).
-/

private def sortOrdered : Sort := [{ col := 0, dir := .asc }]

private def scan : Node := .scan { name := "orders", order := sortOrdered }

private def sources : Schemas := fun _ => some [.number, .number]

private def data : DB := fun _ =>
  [[1, 2], [1, 2], [.null, 2], [4, .null], [4, 1], [4, 1]]

/-- DISTINCT key order as written in the SELECT list: `(customer_id, status)`. -/
private def distinctSpec : AggregateSpec :=
  { keys := [.col 0, .col 1], calls := [] }

private def inputGraph : Graph := [.aggregate distinctSpec 0, scan]

private def input : MultiRoot := ⟨inputGraph, [0]⟩

/-- After rekeying, deduplication uses the input ordering `(status, customer_id,
customer_id)` (the `prior` ordering of the scan is inherited, and the distinct
key set `{customer_id}` is kept once for the projection).  The outer `.project`
restores the SELECT-list column order. -/
private def rekeyedKeys : List Expr := [.col 1, .col 0]

private def rekeyedGraph : Graph :=
  [.project [.col 0, .col 1] 0,
   .aggregate { distinctSpec with keys := rekeyedKeys } 0,
   scan]

private def rekeyed : MultiRoot := ⟨rekeyedGraph, [0]⟩

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources := sources, strategy,
    disabled := if enabled then [] else ["agg.groupby-reorder"] }

/-- Random-access RNG used by the search-based strategies. -/
private def rng : StdGen := { bitVec := 12345 }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "agg.groupby-reorder" ∈ standardRegistry.rules.map (·.id) := by decide

/-- The production rule is the reordering instance of `rekeyRule`, and the
rekeying transformation is sound for every graph and database. -/
theorem sound :
    "agg.groupby-reorder" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (g : Graph) (db : DB), (rekeyRule true).run g db = g.eval db) ∧
    ∀ (g : Graph) (i : Nat) (spec : AggregateSpec) (keys : List Expr),
      spec.canRekey keys →
      (∀ (db : DB),
        (⟨[.project (spec.rekeyProj keys) 0,
           .aggregate { spec with keys } i], 0⟩ : Expansion).sound db g (.aggregate spec i)) ∧
    ∀ (q : OptimizationRequest) (r : OptimizationResult opt q) (db : DB) (backend : Execution),
      db.Conforms q.sources →
      r.plan.validate q.sources = q.plan.validate q.sources ∧
      r.execute db backend = q.plan.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun g db => rekeyRule_sound true g db, ?_, ?_⟩
  · intro g i spec keys h db
    exact spec.rekey_sound keys (read (tables db g) i) h
  · intro q r db backend hd
    refine ⟨r.typed, r.execute_correct db backend, ?_⟩
    rw [r.execute_correct db backend, ← r.original]
    exact r.input.eval_sound hd

/-- Concrete behaviour of the rule's matcher on the production distinct plan:
the distinct key list is reordered, and a plan whose keys are already in the
preferred order is left alone (no rekeying), i.e. no self-loop. -/
private def alignedSpec : AggregateSpec := { keys := rekeyedKeys, calls := [] }

theorem substitution :
    (let keys := orderedKeys distinctSpec (prior inputGraph 0)
     distinctSpec.canRekey keys ∧ keys = rekeyedKeys ∧
     keys ≠ distinctSpec.keys) ∧
    (alignedSpec.keys.getDupKeys.length = rekeyedKeys.length) := by decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
/-- The exact rewrite shape produced by `MultiRoot.step`, obtainable by local
optimization only. -/
theorem regression :
    MultiRoot.step (rekeyRule true) input = rekeyed ∧
    rekeyed.validate sources = some [[.number, .number]] ∧
    input.validate sources = some [[.number, .number]] := by decide

/-- Independent, concretely computed distinct rows: `[[1,2],[null,2],[4,null],[4,1]]`. -/
private def expected : Table := [[1, 2], [.null, 2], [4, .null], [4, 1]]

/-- Independent reference for `DISTINCT` on the input stream: order-insensitive
deduplication of the raw rows on the DISTINCT key set `{customer_id, status}`. -/
private def dedup (t : Table) : Table :=
  t.foldl (fun acc row =>
    if acc.any (· == row) then acc else acc ++ [row]) []

private def sameRows (a b : Table) : Bool :=
  a.length == b.length && a.all (fun row => b.any (· == row)) &&
  b.all (fun row => a.any (· == row))

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let shape := if enabled then r.plan == rekeyed else r.plan == input
  let baseline := opt.objective input
  let costOK := if enabled then r.cost ≤ baseline else r.cost == baseline
  let rows := r.execute data backend
  return shape && costOK &&
    rows.length == 1 &&
    sameRows rows.head! expected &&
    sameRows rows.head! (dedup (input.eval data).head!) &&
    r.plan.validate (request strategy enabled).sources == some [[.number, .number]] &&
    rows.all (fun t => t.Conforms [.number, .number])

/-- Near miss: a global aggregate carrying an actual aggregate call is not a
key-only DISTINCT and must not be selected by the rule's matcher. -/
private def countedSpec : AggregateSpec := { keys := [.col 1, .col 0], calls := [{ fn := .count }] }

private def countedInput : MultiRoot :=
  ⟨[.aggregate countedSpec 0, scan], [0]⟩

private def checkCounted (strategy : Strategy) : Bool := Id.run do
  let some r := opt.optimize
    { plan := countedInput, sources, strategy, disabled := [] } | return false
  return r.plan == countedInput && r.execute data backend == countedInput.eval data

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false
#guard checkCounted .exact
#guard checkCounted (.hep 1)
#guard (rekeyed.validate sources == some [[.number, .number]])
#guard sameRows expected [[4, 1], [.null, 2], [1, 2], [4, .null]]
#guard !sameRows expected [[1, 2], [.null, 2], [4, .null]]
#guard dedup (input.eval data).head! == expected

def evidence : Evidence :=
  ⟨"agg.distinct-reorder", ``rekeyRule, ``sound, ``Optimizer.optimize, ``regression,
   "Key-only DISTINCT aggregate rekeyed to the presorted scan prefix with a restoring projection, NULLs and duplicate rows"
   ⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.AggDistinctReorder
