import SummonDB.Verification.Coverage
import SummonDB.Optimizer

namespace SummonDB.Tests.Coverage.StreamEqClassNeqDedup
open DAG Verification

private def rid : String := "stream.eq-class-neq-dedup"

private def target : Rule :=
  DAG.standardRegistry.rules.find? (·.id == rid) |>.get (by decide)

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create [target]).get (by decide) }

/-- Both scans expose two numeric columns, so the join row is a 4-column `[.number × 4]`
record and the class columns 0, 2 are in bounds. -/
private def sources : Schemas := fun _ => some [.number, .number]

/-- Catalogue shape: the equivalence class `{0, 2}` is established by the sibling equality
`c2 = c0`; the same `<>` between columns 0 and 2 is stated three times (operand symmetry
included).  All three are one inequality under the class, so the normal form keeps one. -/
private def pJoin : Pred :=
  Pred.and (.eq (.col 2) (.col 0))
    (.and (.neg (.eq (.col 0) (.col 2)))
      (.and (.neg (.eq (.col 2) (.col 0)))
        (.and (.eq (.col 0) (.col 2))
          (.and (.neg (.eq (.col 0) (.col 2))) (.const true)))))

/-- Expected normal form: every sibling equality kept verbatim, exactly one negated column
equality per equivalence-class key, other conjuncts preserved. -/
private def pJoinOut : Pred :=
  Pred.and (.eq (.col 2) (.col 0))
    (.and (.neg (.eq (.col 0) (.col 2)))
      (.and (.eq (.col 0) (.col 2)) (.const true)))

/-- Three-node graph.  Bottom-up ids: `scan "rhs"` = 0, `scan "lhs"` = 1, `join` = 2.
Roots `[0, 2, 0]`: root 0 is the join (schema `[.number × 4]`), root 2 is the shared
`rhs` scan (`[.number × 2]`), and root 0 repeats to exercise repeated-root ordering. -/
private def input : MultiRoot :=
  ⟨[.join .inner pJoin 0 1, .scan "lhs", .scan "rhs"], [0, 2, 0]⟩
private def expected : MultiRoot :=
  ⟨[.join .inner pJoinOut 0 1, .scan "lhs", .scan "rhs"], [0, 2, 0]⟩

private def outputSchema : Schema := [.number, .number, .number, .number]

/-- `lhs` and `rhs` each carry two number columns; NULLs and duplicate rows are present in
both.  The join row is `[l0, l1, r0, r1]`, so columns 0 and 2 are `l0` and `r0`. -/
private def data : DB := fun name =>
  if name == "lhs" then [[1, 9], [.null, 9], [4, 9], [4, 9], [5, 9]]
  else [[1, 8], [4, 8], [.null, 8], [5, 8], [4, 8]]

/-- Independently specified rows in root order.  The surviving predicate is
`c0 = c2 ∧ c0 <> c2 ∧ TRUE`, which is unsatisfiable (equality and inequality on the same
columns), so the join is empty; the repeated root resolves to the shared `rhs` scan. -/
private def expectedRows : List Table :=
  [[], [[1, 8], [4, 8], [.null, 8], [5, 8], [4, 8]], []]

/-- Satisfiable companion.  `lhs` rows are `[l0, l1]` and `rhs` rows are `[r0, r1]`, so a
join row has columns `[l0, l1, r0, r1]`.  The class is `{0, 1}` (from `c1 = c0`); the
inequality `c0 <> c2` is written three times, so the normal form keeps it once and keeps
the equality.  The join keeps rows with `l0 = l1` and `l0 <> r0`, non-NULL. -/
private def pSat : Pred :=
  Pred.and (.eq (.col 1) (.col 0))
    (.and (.neg (.eq (.col 0) (.col 2)))
      (.and (.neg (.eq (.col 2) (.col 0)))
        (.and (.neg (.eq (.col 0) (.col 2))) (.const true))))
private def pSatOut : Pred :=
  Pred.and (.eq (.col 1) (.col 0))
    (.and (.neg (.eq (.col 0) (.col 2))) (.const true))
private def inputSat : MultiRoot :=
  ⟨[.join .inner pSat 0 1, .scan "lhs", .scan "rhs"], [0, 2, 0]⟩
private def expectedSat : MultiRoot :=
  ⟨[.join .inner pSatOut 0 1, .scan "lhs", .scan "rhs"], [0, 2, 0]⟩

private def expectSchemas : List Schema :=
  [outputSchema, [.number, .number], outputSchema]

/-- The companion case reuses the same two-column `sources`; the join output schema is the
concatenation `[.number, .number] ++ [.number, .number]`. -/
private def sources2 : Schemas := sources
private def expectSchemas2 : List Schema := expectSchemas

private def dataSat : DB := fun name =>
  if name == "lhs" then [[1, 1], [4, 4], [4, 9], [.null, 5]]
  else [[2, 0], [4, 0], [.null, 0]]

/-- Rows of the satisfiable case in root order.  `lhs` = `[[1,1],[4,4],[4,9],[NULL,5]]`,
`rhs` = `[[2,0],[4,0],[NULL,0]]`; keep `l0 = l1`, `l0 ≠ r0`, non-NULL:
`[1,1]` is `≠` all `r0 ∈ {2,4,NULL}` → `[1,1,2,0]`, `[1,1,4,0]`; `[4,4]` is `≠ 2` only →
`[4,4,2,0]`; `[4,9]` fails `l0 = l1`; `[NULL,5]` fails `l0 = l1`. -/
private def expectedSatRows : List Table :=
  [[[1, 1, 2, 0], [1, 1, 4, 0], [4, 4, 2, 0]],
   [[2, 0], [4, 0], [.null, 0]],
   [[1, 1, 2, 0], [1, 1, 4, 0], [4, 4, 2, 0]]]


private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy, disabled := if enabled then [] else [rid] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : rid ∈ DAG.standardRegistry.rules.map (·.id) := by decide

/-- The exact pass preserves evaluation for every multi-root plan and every database,
independently of the optimizer: `eqClassNeqDedupExpansion` is a certified `Expansion` and
`MultiRoot.rebuild_correct` transports that through the node rebuild and root translation. -/
theorem expansion_sound :
    ∀ (m : MultiRoot) (db : DB),
      (m.rebuild eqClassNeqDedupExpansion (none : Option Nat)).eval db = m.eval db :=
  fun m db => MultiRoot.rebuild_correct eqClassNeqDedupExpansion none db m

set_option maxHeartbeats 800000 in
/-- Index and schema derivation for the exact pass.  Bottom-up ids: `scan "rhs"` = 0,
`scan "lhs"` = 1, `join` = 2.  The rewrite replaces the join node in place, so the
translation is the identity and the roots `[0, 2, 0]` resolve to `join` (schema
`[.number × 4]`), `scan "rhs"` (`[.number × 2]`), `join`. -/
theorem regression :
    MultiRoot.step (eqClassNeqDedupExpansion.toPass rid) input = expected ∧
    expected.validate sources = some expectSchemas ∧
    (∀ (m : MultiRoot) (db : DB),
      (m.rebuild eqClassNeqDedupExpansion (none : Option Nat)).eval db = m.eval db) := by
  refine ⟨by decide, by decide, expansion_sound⟩

theorem sound :
    rid ∈ DAG.standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB),
      (m.rebuild eqClassNeqDedupExpansion (none : Option Nat)).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources = input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, expansion_sound, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let plan := if enabled then expected else input
  let baseline := opt.objective input
  return r.plan == plan && r.execute data == expectedRows &&
    r.plan.validate sources == some expectSchemas &&
    (if enabled then r.cost < baseline else r.cost == baseline)

-- Positive variants: exact, bounded 1 and hep 1 all select the deduplicated plan.
#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true

-- Disabled control: the catalogued rewrite is not applied and the plan is unchanged.
#guard check .exact false

-- Selection evidence: the selected plan is the pinned normal form and strictly beats the
-- baseline objective.
#guard Id.run do
  let some r := opt.optimize (request .exact true) | return false
  return r.plan == expected && r.cost < opt.objective input

-- Satisfiable companion: the deduplicated plan wins, validates, and produces exactly the
-- independent rows above (NULLs and duplicates included).
#guard Id.run do
  let qS : OptimizationRequest := { plan := inputSat, sources := sources2, strategy := .exact }
  let some r := opt.optimize qS | return false
  return r.plan == expectedSat && r.cost < opt.objective inputSat &&
    r.execute dataSat == expectedSatRows &&
    r.plan.validate sources2 == some expectSchemas2

-- Empty database: the rewritten plan still evaluates to no rows for every root.
#guard Id.run do
  let empty : DB := fun _ => []
  let some r := opt.optimize (request .exact true) | return false
  return r.plan == expected && r.execute empty == [[], [], []] &&
    r.plan.validate sources == some expectSchemas

-- Negative control: two `<>` conjuncts over *different* column pairs, and no sibling
-- equality relates them, so neither is a duplicate of the other (keys `(0,1)` and `(0,3)`
-- differ).  The optimizer validates the plan and returns it unchanged at equal cost.
#guard Id.run do
  let p0 : Pred := Pred.and (.neg (.eq (.col 0) (.col 1))) (.neg (.eq (.col 0) (.col 3)))
  let m0 : MultiRoot := ⟨[.join .inner p0 0 1, .scan "lhs", .scan "rhs"], [0, 2, 0]⟩
  let q0 : OptimizationRequest := { plan := m0, sources, strategy := .exact }
  let some r := opt.optimize q0 | return false
  return r.plan == m0 && r.cost == opt.objective m0

-- Negative control: a single inequality has no duplicate to drop; plan and cost unchanged.
#guard Id.run do
  let p1 : Pred := .neg (.eq (.col 0) (.col 1))
  let m1 : MultiRoot := ⟨[.join .inner p1 0 1, .scan "lhs", .scan "rhs"], [0, 2, 0]⟩
  let q1 : OptimizationRequest := { plan := m1, sources, strategy := .exact }
  let some r := opt.optimize q1 | return false
  return r.plan == m1 && r.cost == opt.objective m1

-- Negative control: an equality-only `ON` has no negated equality, so no rule fires and the
-- input stays intact with equal cost.
#guard Id.run do
  let p3 : Pred := Pred.and (.eq (.col 0) (.col 1)) (.eq (.col 1) (.col 0))
  let m3 : MultiRoot := ⟨[.join .inner p3 0 1, .scan "lhs", .scan "rhs"], [0, 2, 0]⟩
  let q3 : OptimizationRequest := { plan := m3, sources, strategy := .exact }
  let some r := opt.optimize q3 | return false
  return r.plan == m3 && r.cost == opt.objective m3

-- Negative control: the applicability guard accepts only joins whose `ON` is a
-- conjunction.  A right join with a non-conjunctive `ON` is never offered the rewrite and
-- the optimizer returns the input unchanged at equal cost.
#guard Id.run do
  let p2 : Pred := .neg (.eq (.col 0) (.col 1))
  let m2 : MultiRoot := ⟨[.join (.right 1) p2 0 1, .scan "lhs", .scan "rhs"], [0, 2, 0]⟩
  let q2 : OptimizationRequest := { plan := m2, sources, strategy := .exact }
  let some r := opt.optimize q2 | return false
  return r.plan == m2 && r.cost == opt.objective m2

-- Execution through the optimizer preserves schema conformance on a conforming database.
theorem execution_typed
    (strategy : Strategy) (db : DB) (backend : Execution)
    (r : OptimizationResult opt (request strategy true)) (hd : db.Conforms sources) :
    List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas :=
  r.execute_typed hd backend

def evidence : Evidence :=
  ⟨"stream.eq-class-neq-dedup", ``eqClassNeqDedupExpansion, ``sound, ``Optimizer.optimize,
   ``regression,
   "Join ON conjunction deduplication modulo sibling column equalities across all join \
   kinds, with NULL and duplicate handling and shared/repeated-root scans"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.StreamEqClassNeqDedup
