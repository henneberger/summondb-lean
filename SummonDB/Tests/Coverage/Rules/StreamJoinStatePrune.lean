import SummonDB.Optimizer
import SummonDB.Tests.Fixtures
import SummonDB.Verification.Coverage
import SummonDB.Verification.Alternatives

namespace SummonDB.Tests.Coverage.StreamJoinStatePrune
open DAG Optimizer Verification

set_option maxRecDepth 16384
set_option maxHeartbeats 32000000

private def topicId : String := "stream.join-state-prune"

/-! ## Isolated production registry (only the topic rule enabled) -/

private def rules := standardRules.filter (·.id == topicId)

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def sources : Schemas
  | "l" => some [.number, .number]
  | "r" => some [.number, .number, .number]
  | _ => some [.number]

private def data : DB := fun name =>
  if name == "l" then
    [[1, 10], [1, 10], [2, 20], [3, 30], [.null, 50]]
  else if name == "r" then
    [[1, 100, 1000], [1, 200, 2000], [3, 300, 3000], [.null, 400, 4000]]
  else []

/-! ## Main positive witness: shared scan, repeated roots, NULL and duplicate rows -/

private def joinPred : Pred := .eq (.col 0) (.col 2)
private def lhsProj : Node := .project [.col 0, .col 1] 0
private def rhsProj : Node := .project [.col 0, .col 1, .col 2] 0

private def input : MultiRoot :=
  ⟨[.join .semi joinPred 0 2, lhsProj, .scan "l", rhsProj, .scan "r"], [0, 4, 0]⟩

private def pruned : MultiRoot :=
  ⟨[.join .semi joinPred 1 0, .project [.col 0] 2, lhsProj, .scan "l", rhsProj, .scan "r"],
   [0, 5, 0]⟩

private def joinExpected : Table := [[1, 10], [1, 10], [3, 30]]
private def rightRows : Table := [[1, 100, 1000], [1, 200, 2000], [3, 300, 3000], [.null, 400, 4000]]
private def mainRows : List Table := [joinExpected, rightRows, joinExpected]
private def mainSchemas : List Schema :=
  [[.number, .number], [.number, .number, .number], [.number, .number]]

private def request (strategy : Strategy) (enabled : Bool) (plan : MultiRoot := input) :
    OptimizationRequest :=
  { plan := plan, sources := sources, strategy,
    physicalDepth := some 0,
    disabled := if enabled then [] else [topicId] }

set_option maxRecDepth 16384 in
theorem registered : topicId ∈ standardRegistry.rules.map (·.id) := by decide

theorem sound :
    topicId ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB),
      ((joinWidthPruneExpansion.toPass topicId).run m).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources =
        input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, ?_, ?_⟩
  · intro m db
    exact (joinWidthPruneExpansion.toPass topicId).preserves db m
  · intro strategy db backend r hd
    refine ⟨r.typed, r.execute_correct db backend, ?_⟩
    exact r.execute_typed hd backend

set_option maxRecDepth 16384 in
/-- Independent concrete regression: the exact pass reproduces the pruned multi-root
plan, both plans validate to the same three output schemas, and the pruned plan computes
the independently specified output rows for every root. -/
theorem regression :
    MultiRoot.step (joinWidthPruneExpansion.toPass topicId) input = pruned ∧
    pruned.validate sources = some mainSchemas ∧
    input.validate sources = some mainSchemas ∧
    pruned.eval data = mainRows := by
  decide

/-! ## Executable optimizer checks -/

/-- Optimizer succeeds, keeps the baseline winner (cost model does not price column width),
computes the independently specified rows for every root, and validates to the given schemas. -/
private def check (strategy : Strategy) (enabled : Bool) (plan : MultiRoot)
    (rows : List Table) (schemas : List Schema) : Bool := Id.run do
  let req := request strategy enabled plan
  let some r := opt.optimize req | return false
  return r.plan == plan &&
    r.cost == opt.objective plan &&
    r.execute data == rows &&
    r.plan.validate req.sources == some schemas

/-- Full enumeration pins the offered pruned plan and the actual (baseline) winner. -/
private def offered (strategy : Strategy) (plan want : MultiRoot) : Bool := Id.run do
  let req := request strategy true plan
  let some r := opt.optimize req | return false
  let xs := enumerate (Candidate.steps opt req r.input) (Candidate.initial opt req r.input)
  return r.plan == plan && xs.contains r.selected &&
    xs.any (fun c => c.logical.output.dag == want) &&
    xs.all (fun c => r.cost ≤ c.price)

/-! ## Positive variants -/

-- P1: semi join over shared scans, repeated roots, NULL and duplicates (main witness)
#guard [check .exact true input mainRows mainSchemas,
        check (.bounded 1) true input mainRows mainSchemas,
        check (.hep 1) true input mainRows mainSchemas,
        check .exact false input mainRows mainSchemas].all id
#guard offered .exact input pruned

-- P2: anti join with duplicates and NULL left row
private def posAnti : MultiRoot :=
  ⟨[.join .anti (.eq (.col 0) (.col 2)) 0 1,
    .values [.number, .number] [[1, 10], [1, 10], [2, 20], [3, 30], [.null, 40]],
    .values [.number, .number, .number] [[1, 100, 1000], [3, 300, 3000], [.null, 400, 4000]]],
   [0, 2, 0]⟩
private def posAntiPruned : MultiRoot :=
  ⟨[.join .anti (.eq (.col 0) (.col 2)) 1 0, .project [.col 0] 1,
    .values [.number, .number] [[1, 10], [1, 10], [2, 20], [3, 30], [.null, 40]],
    .values [.number, .number, .number] [[1, 100, 1000], [3, 300, 3000], [.null, 400, 4000]]],
   [0, 3, 0]⟩
private def posAntiRows : List Table :=
  [ [[2, 20], [.null, 40]],
    [[1, 100, 1000], [3, 300, 3000], [.null, 400, 4000]],
    [[2, 20], [.null, 40]] ]
#guard [check .exact true posAnti posAntiRows mainSchemas,
        check (.bounded 1) true posAnti posAntiRows mainSchemas,
        check (.hep 1) true posAnti posAntiRows mainSchemas,
        check .exact false posAnti posAntiRows mainSchemas].all id
#guard offered .exact posAnti posAntiPruned

-- P3: semi join predicate references right column 1 within a 2-column prefix
private def posMidPrefix : MultiRoot :=
  ⟨[.join .semi (.eq (.col 1) (.col 3)) 0 1,
    .values [.number, .number] [[1, 100], [2, 200], [3, 300]],
    .values [.number, .number, .number] [[9, 100, 777], [8, 200, 888], [7, 999, 999]]],
   [0, 2, 0]⟩
private def posMidPrefixPruned : MultiRoot :=
  ⟨[.join .semi (.eq (.col 1) (.col 3)) 1 0, .project [.col 0, .col 1] 1,
    .values [.number, .number] [[1, 100], [2, 200], [3, 300]],
    .values [.number, .number, .number] [[9, 100, 777], [8, 200, 888], [7, 999, 999]]],
   [0, 3, 0]⟩
private def posMidPrefixRows : List Table :=
  [ [[1, 100], [2, 200]],
    [[9, 100, 777], [8, 200, 888], [7, 999, 999]],
    [[1, 100], [2, 200]] ]
#guard [check .exact true posMidPrefix posMidPrefixRows mainSchemas,
        check (.bounded 1) true posMidPrefix posMidPrefixRows mainSchemas,
        check (.hep 1) true posMidPrefix posMidPrefixRows mainSchemas,
        check .exact false posMidPrefix posMidPrefixRows mainSchemas].all id
#guard offered .exact posMidPrefix posMidPrefixPruned

-- P4: left-only predicate -> k = 0, right narrows to zero columns keeping bag multiplicity
private def posLeftOnly : MultiRoot :=
  ⟨[.join .semi (.gt (.col 0) (.lit 1)) 0 1,
    .values [.number, .number] [[1, 10], [2, 20], [2, 20]],
    .values [.number, .number, .number] [[9, 1, 2], [8, 3, 4]]],
   [0, 2, 0]⟩
private def posLeftOnlyPruned : MultiRoot :=
  ⟨[.join .semi (.gt (.col 0) (.lit 1)) 1 0, .project [] 1,
    .values [.number, .number] [[1, 10], [2, 20], [2, 20]],
    .values [.number, .number, .number] [[9, 1, 2], [8, 3, 4]]],
   [0, 3, 0]⟩
private def posLeftOnlyRows : List Table :=
  [ [[2, 20], [2, 20]],
    [[9, 1, 2], [8, 3, 4]],
    [[2, 20], [2, 20]] ]
#guard [check .exact true posLeftOnly posLeftOnlyRows mainSchemas,
        check (.bounded 1) true posLeftOnly posLeftOnlyRows mainSchemas,
        check (.hep 1) true posLeftOnly posLeftOnlyRows mainSchemas,
        check .exact false posLeftOnly posLeftOnlyRows mainSchemas].all id
#guard offered .exact posLeftOnly posLeftOnlyPruned

-- P5: empty right table (width from schema), semi join yields empty
private def posEmptyRight : MultiRoot :=
  ⟨[.join .semi (.eq (.col 0) (.col 2)) 0 1,
    .values [.number, .number] [[1, 10], [2, 20]],
    .values [.number, .number, .number] []],
   [0, 2, 0]⟩
private def posEmptyRightPruned : MultiRoot :=
  ⟨[.join .semi (.eq (.col 0) (.col 2)) 1 0, .project [.col 0] 1,
    .values [.number, .number] [[1, 10], [2, 20]],
    .values [.number, .number, .number] []],
   [0, 3, 0]⟩
private def posEmptyRightRows : List Table := [[], [], []]
#guard [check .exact true posEmptyRight posEmptyRightRows mainSchemas,
        check (.bounded 1) true posEmptyRight posEmptyRightRows mainSchemas,
        check (.hep 1) true posEmptyRight posEmptyRightRows mainSchemas,
        check .exact false posEmptyRight posEmptyRightRows mainSchemas].all id
#guard offered .exact posEmptyRight posEmptyRightPruned

-- P6: anti join with empty right keeps every left row
private def posAntEmptyRight : MultiRoot :=
  ⟨[.join .anti (.eq (.col 0) (.col 2)) 0 1,
    .values [.number, .number] [[1, 10], [.null, 20], [1, 10]],
    .values [.number, .number, .number] []],
   [0, 2, 0]⟩
private def posAntEmptyRightRows : List Table :=
  [ [[1, 10], [.null, 20], [1, 10]], [], [[1, 10], [.null, 20], [1, 10]] ]
#guard [check .exact true posAntEmptyRight posAntEmptyRightRows mainSchemas,
        check (.bounded 1) true posAntEmptyRight posAntEmptyRightRows mainSchemas,
        check (.hep 1) true posAntEmptyRight posAntEmptyRightRows mainSchemas,
        check .exact false posAntEmptyRight posAntEmptyRightRows mainSchemas].all id

/-! ## Valid near misses: no rewrite offered, optimizer leaves plan unchanged -/

-- N1: inner join is not an existence join (right columns are part of its output)
private def negInner : MultiRoot :=
  ⟨[.join .inner (.eq (.col 0) (.col 2)) 0 1,
    .values [.number, .number] [[1, 10], [2, 20]],
    .values [.number, .number, .number] [[1, 100, 1000], [2, 200, 2000]]],
   [0, 2, 0]⟩
private def negInnerRows : List Table :=
  [[[1, 10, 1, 100, 1000], [2, 20, 2, 200, 2000]],
   [[1, 100, 1000], [2, 200, 2000]],
   [[1, 10, 1, 100, 1000], [2, 20, 2, 200, 2000]]]
private def negInnerSchemas : List Schema :=
  [[.number, .number, .number, .number, .number],
   [.number, .number, .number],
   [.number, .number, .number, .number, .number]]
#guard [check .exact true negInner negInnerRows negInnerSchemas,
        check (.bounded 1) true negInner negInnerRows negInnerSchemas,
        check (.hep 1) true negInner negInnerRows negInnerSchemas,
        check .exact false negInner negInnerRows negInnerSchemas].all id

-- N2: left outer join is not an existence join (NULL-padded right columns are output)
private def negLeft : MultiRoot :=
  ⟨[.join (.left 3) (.eq (.col 0) (.col 2)) 0 1,
    .values [.number, .number] [[.null, 7]],
    .values [.number, .number, .number] [[.null, 100, 200]]],
   [0, 2, 0]⟩
private def negLeftRows : List Table :=
  [[[.null, 7, .null, .null, .null]],
   [[.null, 100, 200]],
   [[.null, 7, .null, .null, .null]]]
#guard [check .exact true negLeft negLeftRows negInnerSchemas,
        check (.bounded 1) true negLeft negLeftRows negInnerSchemas,
        check (.hep 1) true negLeft negLeftRows negInnerSchemas,
        check .exact false negLeft negLeftRows negInnerSchemas].all id

-- N3: predicate references the last right column, so k = wr (no strict narrowing)
private def negLastCol : MultiRoot :=
  ⟨[.join .semi (.eq (.col 0) (.col 4)) 0 1,
    .values [.number, .number] [[1, 10]],
    .values [.number, .number, .number] [[1, 100, 1]]],
   [0, 2, 0]⟩
private def negLastColRows : List Table :=
  [[[1, 10]], [[1, 100, 1]], [[1, 10]]]
#guard [check .exact true negLastCol negLastColRows mainSchemas,
        check (.bounded 1) true negLastCol negLastColRows mainSchemas,
        check (.hep 1) true negLastCol negLastColRows mainSchemas,
        check .exact false negLastCol negLastColRows mainSchemas].all id

-- N4: right input is a raw scan (width metadata unavailable in rowWidthProperty)
private def negScanRight : MultiRoot :=
  ⟨[.join .semi (.eq (.col 0) (.col 2)) 0 1,
    .values [.number, .number] [[1, 10], [2, 20]],
    .scan "r"],
   [0, 2, 0]⟩
private def negScanRightRows : List Table :=
  [[[1, 10]], rightRows, [[1, 10]]]
#guard [check .exact true negScanRight negScanRightRows mainSchemas,
        check (.bounded 1) true negScanRight negScanRightRows mainSchemas,
        check (.hep 1) true negScanRight negScanRightRows mainSchemas,
        check .exact false negScanRight negScanRightRows mainSchemas].all id

-- N5: left input is a raw scan (left width metadata unavailable)
private def negScanLeft : MultiRoot :=
  ⟨[.join .semi (.eq (.col 0) (.col 2)) 0 1,
    .scan "l",
    .values [.number, .number, .number] [[1, 100, 1000]]],
   [0, 2, 0]⟩
private def negScanLeftRows : List Table :=
  [[[1, 10], [1, 10]], [[1, 100, 1000]], [[1, 10], [1, 10]]]
#guard [check .exact true negScanLeft negScanLeftRows mainSchemas,
        check (.bounded 1) true negScanLeft negScanLeftRows mainSchemas,
        check (.hep 1) true negScanLeft negScanLeftRows mainSchemas,
        check .exact false negScanLeft negScanLeftRows mainSchemas].all id

-- N6: zero-width right input cannot be narrowed further
private def negZeroRight : MultiRoot :=
  ⟨[.join .anti (.const true) 0 1,
    .values [.number, .number] [[1, 10]],
    .values [] [[]]],
   [0, 2, 0]⟩
private def negZeroRightRows : List Table := [[], [[]], []]
private def negZeroRightSchemas : List Schema :=
  [[.number, .number], [], [.number, .number]]
#guard [check .exact true negZeroRight negZeroRightRows negZeroRightSchemas,
        check (.bounded 1) true negZeroRight negZeroRightRows negZeroRightSchemas,
        check (.hep 1) true negZeroRight negZeroRightRows negZeroRightSchemas,
        check .exact false negZeroRight negZeroRightRows negZeroRightSchemas].all id

/-! ## Direct offered-shape pin -/

#guard pruned != input && pruned.eval data == mainRows &&
  pruned.validate sources == some mainSchemas && input.validate sources == some mainSchemas

#guard Id.run do
  let some p := CertifiedPlan.check sources input | return false
  let xs := JoinWidthTopicRule.offer p.val
  return xs.map (·.output.dag) == [pruned]

#guard JoinWidthTopicRule.id == topicId && JoinWidthTopicRule.family == "stream" &&
  JoinWidthTopicRule.phases == [.explore] && JoinWidthTopicRule.priority == 45

/-- Partial status: the rewrite is registered and offered by the optimizer, but the cost
model does not price join-state width, so it never becomes the actual winner. -/
def candidateEvidence : Evidence :=
  ⟨"stream.join-state-prune", ``joinWidthPruneExpansion, ``sound, ``Optimizer.optimize,
   ``regression,
   "Semi/anti joins: right input narrowed to the predicate-referenced prefix using rowWidthProperty (bag-exact with NULL, duplicates, empty tables, shared scans and repeated roots); the optimizer cost model does not price column width so the rewrite is offered on the frontier while the baseline remains the actual winner (partial selection)"⟩

def evidence : Evidence := candidateEvidence

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.StreamJoinStatePrune
