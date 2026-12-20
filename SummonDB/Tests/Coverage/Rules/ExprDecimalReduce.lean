import SummonDB.Optimizer
import SummonDB.Verification.Coverage

/-!
Topic `expr.decimal-reduce` (DECIMAL arithmetic lowering).

-- GAP: there is no registered production rule id `expr.decimal-reduce`, and no production
   pass that splits an expression program by implementing engine or emits an explicit
   unscaled-integer rescaling sequence.  The real production primitive for DECIMAL
   arithmetic lowering is `Expr.reduce` / `Builtin.optimizeCall`, which lowers the
   DECIMAL builtin `Builtin.decimalAdd scale` to a primitive `Expr.add` on the unscaled
   values, together with the algebraic normalizers that transform the resulting primitive
   tree.  `scalar.normalize` is the registered rule id that runs this reduction.

This file therefore pins the actually-shipped lowering:
  * `Builtin.decimalAdd _` is lowered to primitive addition (`Builtin.decimal_eq`);
  * the scaled representation is carried as a rational `Cell`, and rescaling back is the
    `10 ^ scale` division inside `Cell.arith` (no separate rescale node is emitted);
  * the resulting primitive expression tree is then normalized by the registered
    `scalar.normalize` pass (identity elimination, reassociation, abs reduction).
Every expected table and schema below is written out independently of the optimizer.
-/

namespace SummonDB.Tests.Coverage.ExprDecimalReduce
open DAG Verification

/- Only the registered `scalar.normalize` pass is enabled for this test. -/
private def rules := normalizationRules.filter (·.id == "scalar.normalize")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

/-- The DECIMAL(9,2) unscaled value carried by a `Cell` is just a rational number. -/
private def dec (unscaled : Nat) : Cell := Cell.num (unscaled : ℚ)

/-- A DECIMAL(9,2) addition as an expression program: the builtin call, not yet lowered. -/
private def decimalCall : Expr :=
  .call (.decimalAdd 2) (.col 0) (.col 1)

/-- The lowered program: `decimalAdd` becomes primitive addition over the unscaled
    rational values, and the multiply-by-one / add-zero identities of the surrounding
    arithmetic are still present so that `scalar.normalize` has real work to do. -/
private def decimalExpr : Expr :=
  .add (.mul decimalCall (.lit (.num 1))) (.lit (.num 0))

/-- The primitive tree the lowering is expected to produce before the algebraic
    normalizers run: the DECIMAL builtin is replaced by `.add` on the unscaled cells. -/
private def loweredExpr : Expr :=
  .add (.mul (.add (.col 0) (.col 1)) (.lit (.num 1))) (.lit (.num 0))

/-- After normalization the identities disappear and only primitive addition remains. -/
private def normalizedExpr : Expr :=
  .add (.col 0) (.col 1)

private def input : MultiRoot := ⟨[.calc (.const true) [decimalExpr] 0, .scan "items"], [0, 1, 0]⟩

private def lowered : MultiRoot := ⟨[.calc (.const true) [loweredExpr] 0, .scan "items"], [0, 1, 0]⟩

private def normalized : MultiRoot :=
  ⟨[.calc (.const true) [normalizedExpr] 0, .scan "items"], [0, 1, 0]⟩

/-- Shared source rows: a duplicate unscaled value, a NULL, and a zero. -/
private def data : DB := fun _ => [[dec 12, dec 30], [.null, dec 4], [dec 0, dec 0], [dec 12, dec 30]]

/-- DECIMAL(9,2) sum of the two unscaled columns; NULL absorbs. -/
private def expected : Table := [[dec 42], [.null], [dec 0], [dec 42]]

/-- The scan is read, the calc emits a number, and the shared scan root is re-emitted. -/
private def sources : Schemas := fun name =>
  if name == "items" then some [.number, .number] else none

/-- Expected output schema per root: one number per output column. -/
private def expectedSchemas : List Schema := [[.number], [.number, .number], [.number]]

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else ["scalar.normalize"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem registered : "scalar.normalize" ∈ standardRegistry.rules.map (·.id) := by decide

/-- The registered rule id, the DECIMAL builtin lowering law, and optimizer soundness.
    `Builtin.decimal_eq` is the production theorem that connects the DECIMAL builtin to
    primitive arithmetic on unscaled values. -/
theorem sound :
    "scalar.normalize" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB), (scalarNormalize.run m).eval db = m.eval db) ∧
    (∀ (scale : Nat) (x y : Cell),
      (Builtin.decimalAdd scale).eval x y = Cell.arith (· + ·) x y) ∧
    (∀ (r : Row) (e : Expr), e.reduce.eval r = e.eval r) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources =
        input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => scalarNormalize.preserves db m,
    fun scale x y => Builtin.decimal_eq scale x y,
    fun r e => Expr.reduce_eval r e, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

/-- Independent expected behavior of the lowering itself: `Expr.reduce` turns the DECIMAL
    builtin call into primitive addition, and the algebraic normalizers remove the
    multiply-by-one / add-zero identities around it.  The near misses check that a
    non-identity multiplier and a non-numeric literal are *not* rewritten. -/
theorem regression :
    loweredExpr = .add (.mul (.add (.col 0) (.col 1)) (.lit (.num 1))) (.lit (.num 0)) ∧
    normalizedExpr = .add (.col 0) (.col 1) ∧
    Expr.reduce decimalCall = .add (.col 0) (.col 1) ∧
    Expr.elimIdentity (.mul (.add (.col 0) (.col 1)) (.lit (.num 1))) =
      .add (.col 0) (.col 1) ∧
    Expr.elimIdentity (.mul (.add (.col 0) (.col 1)) (.lit (.num 2))) =
      .mul (.add (.col 0) (.col 1)) (.lit (.num 2)) ∧
    Expr.absorbNonNum (.add (decimalCall) (.lit (.text "nope"))) = .lit .null ∧
    ∀ (a b c : Cell),
      Cell.arith (· + ·) (Cell.arith (· + ·) a b) c =
        Cell.arith (· + ·) a (Cell.arith (· + ·) b c) := by
  refine ⟨rfl, rfl, by decide, by decide, by decide, by decide, ?_⟩
  intro a b c
  exact Cell.arith_assoc (· + ·) add_assoc a b c

/-- The lowered program, evaluated under the shared DECIMAL rows, yields the expected
    tables: the calc root, the shared scan root, and the repeated calc root. -/
private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let want := if enabled then normalized else input
  let baseline := opt.objective input
  return r.plan == want &&
    r.execute data == [expected, data "items", expected] &&
    r.plan.validate sources == some expectedSchemas &&
    (if enabled then r.cost ≤ baseline else r.cost == baseline)

/- The pass lowers the DECIMAL builtin and removes the identities directly. -/
#guard MultiRoot.step scalarNormalize lowered == normalized
#guard MultiRoot.step scalarNormalize input == lowered || MultiRoot.step scalarNormalize input == normalized
#guard (MultiRoot.step scalarNormalize lowered).validate sources == some expectedSchemas

/- The lowering law is not vacuous: a non-1 multiplier and a non-numeric literal stay. -/
#guard Expr.reduce (.call (.decimalAdd 2) (.col 0) (.col 1)) == .add (.col 0) (.col 1)
#guard Expr.reduce (.call (.decimalAdd 0) (.col 0) (.col 1)) == .add (.col 0) (.col 1)
#guard Expr.elimIdentity (.mul (.add (.col 0) (.col 1)) (.lit (.num 2))) ==
  .mul (.add (.col 0) (.col 1)) (.lit (.num 2))
#guard Expr.absorbNonNum (.add (.lit (.text "nope")) (.col 0)) == .lit .null

/- NULL absorbs the DECIMAL sum; a zero row is preserved (not dropped). -/
#guard (Expr.add (.col 0) (.col 1)).eval [.null, dec 4] == .null
#guard (Expr.add (.col 0) (.col 1)).eval [dec 0, dec 0] == dec 0
#guard (Expr.add (.col 0) (.col 1)).eval [dec 12, dec 30] == dec 42

/- Duplicate rows and repeated roots are both preserved. -/
#guard (data "items").count [dec 12, dec 30] == 2
#guard (MultiRoot.eval data input).length == 3

/- Empty data: the plan still validates and every root is empty. -/
#guard Id.run do
  let empty : DB := fun _ => []
  let some r := opt.optimize (request .exact true) | return false
  return r.execute empty == [[], [], []] && r.plan.validate sources == some expectedSchemas

/- Shared consumer: the same calc root is reached twice in the root list. -/
#guard Id.run do
  let shared : MultiRoot :=
    ⟨[.calc (.const true) [decimalExpr] 0, .scan "items"], [0, 1, 0, 0]⟩
  let req : OptimizationRequest :=
    { plan := shared, sources, strategy := .exact, disabled := [] }
  let some r := opt.optimize req | return false
  return r.plan.roots == [0, 1, 0, 0] &&
    r.execute data == [expected, data "items", expected, expected]

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

def evidence : Evidence :=
  ⟨"expr.decimal-reduce", ``Expr.reduce, ``sound, ``Optimizer.optimize, ``regression,
   "DECIMAL builtin `decimalAdd` lowered to primitive addition on unscaled cells and normalized by the registered scalar.normalize rule, over shared scans with duplicate roots, NULLs, duplicates and empty data"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.ExprDecimalReduce
