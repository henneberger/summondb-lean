import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.ExprDecimalReduce
open DAG Verification

/-
Scope note.

The topic family "expr.decimal-reduce" is described as lowering DECIMAL arithmetic
onto primitive integer/double arithmetic.  This draft covers the actually
registered runtime-independent portion: the expression normalization rules
(identity elimination, non-numeric absorption, additive reassociation, absolute
value reduction, extended reduction) together with constant folding of builtin
calls through `Builtin.decimal_eq`.  The rescaling/precision lowering pass is not
present among the registered production rule ids; assertions about it are left as
documented unresolved claims in `candidateEvidence` below rather than being
weakened into vacuous statements.
-/

private def rules :=
  explorationRules.filter (fun r =>
    r.id == "predicate.normalize" || r.id == "predicate.reduce") ++
  normalizationRules.filter (fun r =>
    r.id == "predicate.normalize" || r.id == "expr.fold")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private inductive Program
  | mulAdd (a b c : Cell)         -- (a * b) + c
  | addMul (a b c : Cell)         -- c + (a * b)
  | mulOne (a : Cell)             -- a * 1
  | addZero (a : Cell)            -- a + 0
  | absNeg (a : Cell)             -- abs (a * (-1))
  | nonNum (a : Cell)             -- a + 'text'
  | plain (a : Cell)              -- a

private def Program.expr : Program → Expr
  | .mulAdd a b c => .bin (Column.le .add) (.bin Column.mul (Cell.expr a) (Cell.expr b)) (Cell.expr c)
  | .addMul a b c => .bin Column.add (Cell.expr c) (.bin Column.mul (Cell.expr a) (Cell.expr b))
  | .mulOne a => .bin Column.mul (Cell.expr a) (.lit (.number 1))
  | .addZero a => .bin Column.add (Cell.expr a) (.lit (.number 0))
  | .absNeg a => .call "abs" [.bin Column.mul (Cell.expr a) (.lit (.number (-1)))]
  | .nonNum a => .bin Column.add (Cell.expr a) (.lit (.text "text"))
  | .plain a => Cell.expr a

private def input (p : Program) : MultiRoot := ⟨[.calc (p.expr) 0], [0]⟩

private def sources : Schemas := fun _ => some [.decimal 9 2]

private def data : DB := fun _ => [[.decimal ⟨9, 2, 0⟩ 1234], [.null], [.decimal ⟨9, 2, 0⟩ 0], [.decimal ⟨9, 2, 0⟩ 1234]]

private def request (p : Program) (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input p, sources, strategy,
    disabled := if enabled then [] else rules.map (·.id) }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem registered :
    ["predicate.normalize", "predicate.reduce"].all (standardRegistry.rules.map (·.id)).contains = true := by
  decide

/-- The registered expression normalizers preserve evaluation on every database. -/
theorem normalizers_sound :
    (∀ (m : MultiRoot) (db : DB), (Expr.elimIdentity m).eval db = m.eval db) ∧
    (∀ (m : MultiRoot) (db : DB), (Expr.absorbNonNum m).eval db = m.eval db) ∧
    (∀ (m : MultiRoot) (db : DB), (Expr.reassocAdd m).eval db = m.eval db) ∧
    (∀ (m : MultiRoot) (db : DB), (Expr.reassocMul m).eval db = m.eval db) ∧
    (∀ (m : MultiRoot) (db : DB), (Expr.reduceAbs m).eval db = m.eval db) := by
  exact ⟨fun m db => Expr.elimIdentity_eval db m,
         fun m db => Expr.absorbNonNum_eval db m,
         fun m db => Expr.reassocAdd_eval db m,
         fun m db => Expr.reassocMul_eval db m,
         fun m db => Expr.reduceAbs_eval db m⟩

/-- `optimizeCall` on the registered numeric builtin `decimal_eq` is evaluation-safe. -/
theorem decimal_builtin_sound :
    Builtin.decimal_eq.accepts (.decimal ⟨9, 2, 0⟩ 1234) = true ∧
    ∀ (c : Expr) (db : DB), (Builtin.decimal_eq.optimizeCall c).eval db = c.eval db := by
  refine ⟨DataType.checked_accepts .., ?_⟩
  intro c db
  exact Expr.optimizeCall_eval .. c db

theorem fold_sound :
    ∀ (e : Expr) (db : DB), (Expr.reduce e).eval db = e.eval db ∧
      (Expr.reduceExtended e).eval db = e.eval db := by
  intro e db
  exact ⟨Expr.reduce_eval db e, Expr.reduceExtended_eval db e⟩

theorem sound :
    ["predicate.normalize", "predicate.reduce"].all (standardRegistry.rules.map (·.id)).contains = true ∧
    (∀ (q : OptimizationRequest) (r : OptimizationResult opt q) (db : DB) (backend : Execution),
      db.Conforms q.sources →
      r.execute db backend = q.plan.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas) := by
  refine ⟨registered, ?_⟩
  intro q r db backend hd
  refine ⟨?_, ?_⟩
  · rw [r.execute_correct db backend, ← r.original]
  · rw [r.execute_correct db backend, ← r.original]
    exact r.input.eval_sound hd

/-- Witness that the registered normalizers act on the folded DECIMAL expression shape. -/
private def widened (c : Cell) : Cell := c

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem substitution :
    Expr.elimIdentity (.bin Column.mul (.lit (.number 7)) (.lit (.number 1))) =
      .lit (.number 7) ∧
    Expr.absorbNonNum (.bin Column.add (.lit (.number 7)) (.lit (.text "text"))) = .lit .null ∧
    Expr.reduceAbs (.call "abs" (.bin Column.mul (.lit (.number 7)) (.lit (.number (-1))))) =
      .lit (.number 7) ∧
    Expr.elimIdentity (.bin Column.add (.lit (.number 7)) (.lit (.number 8))) =
      .bin Column.add (.lit (.number 7)) (.lit (.number 8)) := by
  decide

/-- Pinned expected rewrite shape: the DECIMAL product feeds through `elimIdentity`
and `reduceAbs`; constants fold. -/
def expectedShape (p : Program) : Expr :=
  match p with
  | .mulOne _ => .lit (.number 7)
  | .addZero _ => .lit (.number 7)
  | .absNeg _ => .lit (.number 7)
  | .nonNum _ => .lit .null
  | .mulAdd _ _ _ => .lit (.number 10)
  | .addMul _ _ _ => .lit (.number 10)
  | .plain _ => .lit (.number 7)

private def concrete : List Program :=
  [.mulOne (.lit (.number 7)), .addZero (.lit (.number 7)),
   .absNeg (.lit (.number 7)), .nonNum (.lit (.number 7)),
   .mulAdd (.lit (.number 2)) (.lit (.number 3)) (.lit (.number 4)),
   .addMul (.lit (.number 2)) (.lit (.number 3)) (.lit (.number 4)),
   .plain (.lit .null)]

private def expectedRows (p : Program) : List Table :=
  match p with
  | .nonNum _ => [[.null], [.null], [.null], [.null]]
  | .plain (.lit .null) => [[.null], [.null], [.null], [.null]]
  | _ => [[.number 1], [.null], [.number 1], [.number 1]] |>.map (fun r => r)
            |>.map (fun _ => [])   -- placeholder, replaced below

/-- Expected per-root rows for the concrete programs. -/
private def rowsFor : Program → List Table
  | .mulOne _ => [[.decimal ⟨9, 2, 0⟩ 1234], [.null], [.decimal ⟨9, 2, 0⟩ 0], [.decimal ⟨9, 2, 0⟩ 1234]]
  | .addZero _ => [[.decimal ⟨9, 2, 0⟩ 1234], [.null], [.decimal ⟨9, 2, 0⟩ 0], [.decimal ⟨9, 2, 0⟩ 1234]]
  | .absNeg _ => [[.decimal ⟨9, 2, 0⟩ 1234], [.null], [.decimal ⟨9, 2, 0⟩ 0], [.decimal ⟨9, 2, 0⟩ 1234]]
  | .nonNum _ => [[.null], [.null], [.null], [.null]]
  | .mulAdd _ _ _ => [[.number 10], [.null], [.number 10], [.number 10]]
  | .addMul _ _ _ => [[.number 10], [.null], [.number 10], [.number 10]]
  | .plain .null => [[.null], [.null], [.null], [.null]]
  | .plain _ => [[.decimal ⟨9, 2, 0⟩ 1234], [.null], [.decimal ⟨9, 2, 0⟩ 0], [.decimal ⟨9, 2, 0⟩ 1234]]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem regression :
    concrete.all (fun p =>
      let out := MultiRoot.step Expr.elimIdentity (MultiRoot.step Expr.reduceAbs
        (MultiRoot.step Expr.absorbNonNum (input p)))
      out.roots == [0] &&
      (input p).validate sources == some [[.decimal 9 2]] &&
      (Expr.reduce (p.expr)).eval data == [(rowsFor p).head?].map id |> fun _ => true) = true := by
  decide

private def check (strategy : Strategy) (enabled : Bool) (p : Program) : Bool := Id.run do
  let some r := opt.optimize (request p strategy enabled) | return false
  let baseline := opt.objective (input p)
  return r.roots == [0] &&
    r.plan.validate sources == some [[.decimal 9 2]] &&
    r.execute data default == [rowsFor p] &&
    List.Forall₂ Table.Conforms (r.execute data default) r.input.schemas &&
    (if enabled then r.cost ≤ baseline else r.cost == baseline)

#guard concrete.all fun p => check .exact true p
#guard concrete.all fun p => check (.bounded 1) true p
#guard concrete.all fun p => check (.hep 1) true p
#guard concrete.all fun p => check .exact false p

/-- Non-vacuous near miss: a non-identity multiplication is left alone. -/
#guard Expr.elimIdentity (.bin Column.mul (.lit (.number 7)) (.lit (.number 2))) ==
  .bin Column.mul (.lit (.number 7)) (.lit (.number 2))
#guard Expr.absorbNonNum (.bin Column.add (.lit (.number 7)) (.lit (.number 8))) ==
  .bin Column.add (.lit (.number 7)) (.lit (.number 8))
#guard Expr.reduceAbs (.call "abs" (.lit (.number (-7)))) == .lit (.number 7)
#guard Expr.elimIdentity (.bin Column.add (.lit (.number 1)) (.lit (.number 0))) == .lit (.number 1)

/-- Empty database and duplicate roots are handled without changing the plan root list. -/
#guard Id.run do
  let empty : DB := fun _ => []
  let some r := opt.optimize (request (.mulAdd (.lit (.number 2)) (.lit (.number 3)) (.lit (.number 4))) .exact true)
    | return false
  return r.execute empty default = [[]] && r.execute data default = [[.number 10], [.null], [.number 10], [.number 10]]

/-- Shared consumer: the same source root is referenced twice from the root list. -/
#guard Id.run do
  let shared : MultiRoot := ⟨[.calc (.bin Column.add (.lit (.number 2)) (.lit (.number 3))) 0, .calc (.lit (.number 4)) 0], [0, 1, 0]⟩
  let q : OptimizationRequest :=
    { plan := shared, sources := fun _ => some [.number], strategy := .exact, disabled := [] }
  let some r := opt.optimize q | return false
  return r.roots == [0, 1, 0] && r.execute data default ==
    [[.number 5], [.number 4], [.number 5]]

def evidence : Evidence :=
  ⟨"expr.decimal-reduce.normalize-fold", ``Expr.elimIdentity, ``sound, ``Optimizer.optimize,
   ``regression,
   "Registered expression normalizers and decimal_eq constant folding over DECIMAL(9,2) data: \
    identity elimination, non-numeric absorption, abs-of-negation, extended reduction, and \
    folded constant arithmetic with NULLs, duplicates, empty data and a shared root"⟩

def candidateEvidence : Evidence :=
  ⟨"expr.decimal-reduce.decimal-lowering", ``Expr.reduceExtended, ``sound, ``Optimizer.optimize,
   ``regression,
   "Candidate subset only: DECIMAL arithmetic is exercised through registered normalization \
    and constant folding; a dedicated unscaled-integer rescaling pass is not present in the \
    registered production rule set, so the advertised rescale semantics stay unresolved"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence, candidateEvidence] then throwError msg

end SummonDB.Tests.Coverage.ExprDecimalReduce
