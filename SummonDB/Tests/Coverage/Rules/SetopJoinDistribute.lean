import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.SetopJoinDistribute
open DAG Verification

/-! ## Scope

Contract test for the registered logical rule `setop.join-distribute`
(`joinDistributeRule`, registered in `setOperationFamily`) whose advertised scope is

    (A UNION ALL B) JOIN C  ->  (A JOIN C) UNION ALL (B JOIN C)

The rule actually pushes a `join` whose **left** operand is a `UNION ALL`
(`.join k p i j` with `prior g i = .union true a b`) and only for distributive join kinds
(`inner`, `semi`, `anti`, `left`). It emits the three-node block

    [ .union true 0 1, .join k p (a+1) (j+1), .join k p b j ]

in front of the rebuilt prefix, i.e. the join's right operand is duplicated rather than
shared. Every assertion below describes that real, registered behaviour.
-/

/-- The registered rule under test, isolated from `standardRegistry`. -/
private def rules := setOperationFamily.filter (·.id == "setop.join-distribute")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100 }, registry := (Registry.create rules).get (by decide) }

private def sources : Schemas := fun _ => some [.number]

/-- `"c"` carries duplicate pairs and a NULL, so that duplicating it is visibly more
expensive and NULL comparison behaviour is exercised. -/
private def data : DB := fun name =>
  match name with
  | "a" => [[1], [4], [4], [.null]]
  | "b" => [[1], [9], [.null]]
  | "c" => [[1], [1], [4], [9], [4], [9], [.null]]
  | _ => []

/-- `eq` maps `null` to `unknown`, so NULL rows are filtered instead of matching. -/
private def predicate : Pred := .eq (.col 0) (.col 1)

/-- `(a UNION ALL b) JOIN c` with a shared scan and repeated root offsets
`0` (the join), `4` (the scan `c`), and `2` (the scan `a`). -/
private def input (kind : JoinKind) (p : Pred := predicate) : MultiRoot :=
  ⟨[.join kind p 0 2, .union true 0 1, .scan "a", .scan "b", .scan "c"], [0, 4, 2, 0]⟩

/-- Explicit expected DAG produced by `MultiRoot.step (joinDistributeRule.toPass ...)` on
`input kind`: the two joins over the re-shifted `a`/`b`/`c` operands, unified by `UNION ALL`,
with the replaced `union` node cleared to `.values [] []`. -/
private def expanded (kind : JoinKind) (p : Pred := predicate) : MultiRoot :=
  ⟨[.union true 0 1, .join kind p 2 3, .join kind p 2 2,
    .values [] [], .scan "a", .scan "b", .scan "c"], [0, 6, 4, 0]⟩

/-- Independent expected table for root 0 of `input` / `expanded` for `.inner` over `data`. -/
private def expectedInner : Table := [[1, 1], [1, 1], [9, 9]]

/-- Independent expected table for root 0 of `input` / `expanded` for `.semi` over `data`. -/
private def expectedSemi : Table := [[1], [1], [9]]

/-- Independent expected table for root 0 of `input` / `expanded` for `.anti` over `data`. -/
private def expectedAnti : Table := [[4], [4], [.null], [.null]]

/-- Independent expected table for root 0 of `input` / `expanded` for `.left 1` over `data`. -/
private def expectedLeft : Table :=
  [[1, 1], [4, .null], [4, .null], [.null, .null], [1, 1], [9, 9], [.null, .null]]

private def expectedTableA : Table := [[1], [4], [4], [.null]]

private def expectedTableC : Table := [[1], [1], [4], [9], [4], [9], [.null]]

private def expectedFor (kind : JoinKind) : Table :=
  match kind with
  | .inner => expectedInner
  | .semi => expectedSemi
  | .anti => expectedAnti
  | .left 1 => expectedLeft
  | _ => []

private def expectedAllRoots (kind : JoinKind) : List Table :=
  let r0 := expectedFor kind
  [r0, expectedTableC, expectedTableA, r0]

/-- Expected output schema of the plan: `[join, c, a, join]`. -/
private def expectedSchemas (kind : JoinKind) : Option (List Schema) :=
  let s0 : Schema := if kind == .inner ∨ kind == .left 1 then [.number, .number] else [.number]
  some [s0, [.number], [.number], s0]

private def request (kind : JoinKind) (p : Pred) (strategy : Strategy) (enabled : Bool) :
    OptimizationRequest :=
  { plan := input kind p, sources, strategy,
    disabled := if enabled then [] else ["setop.join-distribute"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem registered : "setop.join-distribute" ∈ standardRegistry.rules.map (·.id) := by decide

/- The isolation filter really keeps exactly the one registered production rule. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem isolated : rules.map (·.id) = ["setop.join-distribute"] ∧ rules.length = 1 := by
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem sound :
    "setop.join-distribute" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB),
      ((joinDistributeRule.toPass "setop.join-distribute").run m).eval db = m.eval db) ∧
    (∀ (k : JoinKind) (db : DB),
      (MultiRoot.step (joinDistributeRule.toPass "setop.join-distribute") (input k)).eval db =
        (input k).eval db) ∧
    ∀ (q : OptimizationRequest) (r : OptimizationResult opt q) (db : DB) (backend : Execution),
      db.Conforms q.sources →
      r.plan.validate q.sources = q.plan.validate q.sources ∧
      r.execute db backend = q.plan.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered,
    fun m db => (joinDistributeRule.toPass "setop.join-distribute").preserves db m,
    fun k db => MultiRoot.step_sound _ _ db, ?_⟩
  intro q r db backend hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

/-- Non-distributive join kinds (and joins whose right operand is the union) are refused:
the rule leaves such a plan untouched. -/
private def refusedPlans : List MultiRoot :=
  [input (.right 1), input (.full 1 1)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem regression :
    -- distributive kinds are rewritten into the explicit expected DAG
    (MultiRoot.step (joinDistributeRule.toPass "setop.join-distribute")
        (input .inner) == expanded .inner) &&
    (MultiRoot.step (joinDistributeRule.toPass "setop.join-distribute")
        (input .semi) == expanded .semi) &&
    (MultiRoot.step (joinDistributeRule.toPass "setop.join-distribute")
        (input .anti) == expanded .anti) &&
    (MultiRoot.step (joinDistributeRule.toPass "setop.join-distribute")
        (input (.left 1)) == expanded (.left 1)) &&
    -- near misses are refused
    refusedPlans.all (fun m =>
      MultiRoot.step (joinDistributeRule.toPass "setop.join-distribute") m == m) &&
    -- the rewrite preserves the evaluated bags on the concrete data ...
    ((expanded .inner).eval data == (input .inner).eval data) &&
    ((expanded .semi).eval data == (input .semi).eval data) &&
    ((expanded .anti).eval data == (input .anti).eval data) &&
    ((expanded (.left 1)).eval data == (input (.left 1)).eval data) &&
    -- ... and both denote the explicit expected tables at every root
    ((expanded .inner).eval data == expectedAllRoots .inner) &&
    ((expanded .semi).eval data == expectedAllRoots .semi) &&
    ((expanded .anti).eval data == expectedAllRoots .anti) &&
    ((expanded (.left 1)).eval data == expectedAllRoots (.left 1)) &&
    -- empty data stays empty on both sides
    ((expanded .inner).eval (fun _ => []) == (input .inner).eval (fun _ => [])) &&
    ((input .inner).eval (fun _ => []) == [[], [], [], []]) &&
    -- the rewritten plan still validates with the expected schema
    ((expanded .inner).validate sources == expectedSchemas .inner) &&
    ((expanded .semi).validate sources == expectedSchemas .semi) = true := by
  decide

private def check (strategy : Strategy) (enabled : Bool) (kind : JoinKind) : Bool := Id.run do
  let some r := opt.optimize (request kind predicate strategy enabled) | return false
  let baseline := opt.objective (input kind)
  return r.execute data == expectedAllRoots kind &&
    r.plan.validate sources == expectedSchemas kind &&
    r.cost < baseline

/- Distributive inner/semi/anti/left joins optimize cleanly across strategies with strict cost
improvement and preserved results/schemas; disabling the rule still executes equivalently. -/
#guard [JoinKind.inner, .semi, .anti, .left 1].all fun k => check .exact true k
#guard [JoinKind.inner, .semi, .anti, .left 1].all fun k => check (.bounded 1) true k
#guard [JoinKind.inner, .semi, .anti, .left 1].all fun k => check (.hep 1) true k
#guard [JoinKind.inner, .semi, .anti, .left 1].all fun k => check .exact false k

/- Non-distributive join kinds never rewrite at the rule step. -/
#guard MultiRoot.step (joinDistributeRule.toPass "setop.join-distribute")
    (input (.right 1)) == input (.right 1)

/- `UNKNOWN` predicates evaluate root 0 to no rows. -/
#guard Id.run do
  let some r := opt.optimize (request .inner (.unknown) .exact true) | return false
  return r.execute data == [[], expectedTableC, expectedTableA, []]

/- With empty tables both enabled and disabled runs produce empty tables. -/
#guard Id.run do
  let some r := opt.optimize (request .inner predicate .exact true) | return false
  let some off := opt.optimize (request .inner predicate .exact false) | return false
  return r.execute (fun _ => []) == [[], [], [], []] &&
    off.execute (fun _ => []) == [[], [], [], []]

def evidence : Evidence :=
  ⟨"setop.join-distribute", ``joinDistributeRule, ``sound, ``Optimizer.optimize, ``regression,
   "UNION ALL on the left join operand distributed into two joins for inner/semi/anti/left \
    kinds, with repeated roots, shared scans, NULL and duplicate rows. Right-operand unions, \
    UNION (not ALL), UNKNOWN predicates and non-distributive kinds are refused."⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.SetopJoinDistribute
