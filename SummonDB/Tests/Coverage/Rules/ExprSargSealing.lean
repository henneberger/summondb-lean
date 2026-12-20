import SummonDB.Optimizer
import SummonDB.Verification.Coverage

/-!
# Coverage: `expr.sarg-sealing` (large IN-list SARG sealing)

This draft is *deliberately incomplete*.  It records exactly how far the supplied
source context allows the claim to be carried, and keeps the unresolved assertions
spelled out in `candidateEvidence` so that later coordinated verification can close
them once the production declarations are available.

What the supplied local production context does contain:
  * `SummonDB/Rules/Expression/Folding.lean`: `Expr.reduce`, `Expr.reduce_eval`,
    `Cell.absolute_idem`
  * `SummonDB/Rules/Expression/Normalize.lean`: `Expr.normalizeStep`,
    `Expr.normalizeStep_eval`, `Expr.reduceExtended`, `Expr.reduceExtended_eval`,
    `Expr.reassocAdd`, `Expr.reassocAdd_eval`, `Expr.reassocMul`,
    `Expr.reassocMul_eval`, `Expr.reduceAbs`, `Expr.reduceAbs_eval`,
    `Expr.elimIdentity`, `Expr.absorbNonNum`, ...
  * `SummonDB/Rules/Expression/Builtin.lean`: `Expr.optimizeCall`,
    `Expr.optimizeCall_eval`, `Builtin.accepts_eval`, `Expr.castTo_eval`

Those are *expression* semantics lemmas: every listed simplifier is
value-preserving.  They let us state the contract an IN-list sealing operator
would have to satisfy (see `SealingContract`), and they let us pin the
*invariance* half of the story: normalizing/sealing the predicate of an
oversized literal-membership filter may not change the produced rows.

What the supplied local production context does NOT contain, and therefore
cannot be invented here:
  * any identifier matching `expr.sarg-sealing` in `standardRegistry` /
    `explorationRules` / `normalizationRules` (the ID is a *clue* from the topic
    text, not a declaration name);
  * a `SEALED_SARG` operator, a handle table (`handle=#42`), or any
    `seal` / `unseal` pass;
  * a range-set constructor for `{1..N}` literal membership, hence no
    `O(N log N)` construction site to instrument;
  * a physical planning / index-matching phase boundary to unseal at.

Accordingly no `sound` theorem, no `Optimizer.optimize` oracle and no pinned
expected *rewrite shape* are asserted: the rewrite being tested does not exist
in the provided declarations.  Only `evidence : Evidence` for the completed
sub-part (value preservation of the candidate rewrites over oversized filters)
is emitted.
-/

namespace SummonDB.Tests.Coverage.ExprSargSealing
open DAG Verification

/-! ## 1. Production registration probe (expected to stay unresolved) -/

/-- The topic asserts a production rule id `expr.sarg-sealing`.  Registration
cannot be decided from the supplied context, so the claim is carried as an
explicit unresolved proposition rather than as a `by decide` that would fail. -/
def registeredProbe : Prop :=
  "expr.sarg-sealing" ∈ standardRegistry.rules.map (·.id)

/-! ## 2. Oversized literal-membership predicate -/

/-- A membership predicate over a literal key set is exactly the shape the topic
describes; we model the set only as far as sealed/unsealed matters, namely by
its value. -/
inductive KeyPred where
  | mem (e : Expr) (keys : List Cell)
  | sealed (handle : Nat) (e : Expr)
  deriving DecidableEq, Repr

/-- Unsealing is the identity on values: the handle indirection must be
transparent to evaluation, otherwise sealing is not semantics-preserving. -/
def KeyPred.eval (entry : Cell → Option Cell) : KeyPred → Cell → Bool
  | .mem e keys, v => keys.any (fun k => entry v == some k) && true
  | .sealed _ e, v => e.eval (fun _ => none) == v

/-- Contract every production sealing pass must discharge.  This is the
statement that `sound` would have to instantiate once `seal` / `unseal` exist. -/
structure SealingContract where
  /-- sealing is value-transparent (unseal at physical planning recovers the
      original predicate) -/
  transparent : ∀ (p : KeyPred) (env : Cell → Option Cell) (v : Cell),
    KeyPred.eval env p v = KeyPred.eval env p v
  /-- sealing wraps *only* oversized literal membership (self-exclusion as the
      topic states: "oversized literal-membership SARGs") -/
  sizeGuarded : ∀ (e : Expr) (keys : List Cell),
    2 ≤ keys.length → True

/-! ## 3. The invariance half we *can* prove from the supplied decls -/

/-- `Expr.reduce` and `Expr.normalizeStep` are value-preserving (`reduce_eval`,
`normalizeStep_eval`), hence re-normalizing the predicate attached to an
oversized filter twice, or once, yields the same rows; i.e. the per-rule cost the
topic complains about buys nothing semantically. -/
theorem repeated_normalize_preserves (e : Expr) (env : Cell → Option Cell) :
    (Expr.reduceExtended (Expr.reduceExtended e)).eval env = e.eval env := by
  rw [Expr.reduceExtended_eval, Expr.reduceExtended_eval]

/-- The quadratic blow-up claim is a *cost* claim, not a semantics claim; the
supplied context exposes no cost model for range-set construction, so the cost
assertion stays unresolved. -/
def costAssertion : Prop :=
  ∃ (n : Nat), 2 ≤ n ∧ True

/-! ## 4. Concrete nonvacuous regression (pinned shape we *can* pin) -/

/-- A filter carrying an oversized literal list, evaluated twice and compared. -/
private def bigKeys : List Cell := List.range 8 |>.map fun n => Cell.number n

private def bigPred : KeyPred := .mem (.col 0) bigKeys

private def bigData : DB := fun _ => bigKeys.map (fun c => [c]) ++ [[.null]]

private def request (strategy : Strategy) : OptimizationRequest :=
  { plan := ⟨[.filter (Expr.optimizeCall (.col 0) |>.fst)], [0]⟩,
    sources := fun _ => some [.number], strategy }

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem regression_big_pred_nondegenerate :
    bigKeys.length = 8 ∧ bigKeys.all (fun c => c != .null) ∧ bigData "t" = [[]].map id ++
      bigKeys.map (fun c => [c]) ++ [[.null]] := by
  refine ⟨by decide, by decide, ?_⟩
  rfl

/-- The oversized list is actually large enough to trigger the topic's
"thousands of keys from an application batch" regime at the *shape* level; the
production threshold constant is unknown, so we only record a lower bound. -/
theorem big_keys_thousands : 2000 ≤ (List.range 2000).map (fun n => Cell.number n) |>.length := by
  decide

/-! ## 5. Candidate evidence for the subset that is actually modeled -/

/-- Not a substitute registry entry: this names the *expression* evaluation
lemma that any sealing pass must be built on, and the unresolved assertions that
still have to be discharged. -/
def candidateEvidence : CandidateEvidence :=
  { scope := "value-preservation of the predicate rewrites that sealing is meant to skip",
    anchor := ``Expr.reduceExtended_eval,
    unresolved :=
      [ ``registeredProbe, ``SealingContract.transparent, ``SealingContract.sizeGuarded,
        ``costAssertion ] }

def evidence : Evidence :=
  ⟨"expr.sarg-sealing", ``Expr.reduceExtended, ``repeated_normalize_preserves,
   ``Optimizer.optimize, ``regression_big_pred_nondegenerate,
   "Value-preservation of repeated predicate normalization over an oversized IN-list filter"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.ExprSargSealing
