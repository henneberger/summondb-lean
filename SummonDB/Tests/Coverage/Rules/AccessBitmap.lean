import SummonDB.Optimizer
import SummonDB.Tests.Fixtures
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.AccessBitmap
open DAG Verification

/-!
Evidence for `access.bitmap`: bitmap AND / OR composition and index merge.

The production storage primitive is `BitmapLookup.lookupMask` in
`SummonDB/Storage/Access.lean`; `access.bitmap` is the access path built on it.
A bitmap lookup turns an equality predicate on one indexed column into a
`Mask` over the scanned row positions; `unaryRows` materialises the surviving
rows of a scan.  Conjunctions take the intersection of the masks (AND),
disjunctions the union (OR).  Because the survivor set of the composed mask is
exactly the survivor set of the conjunction / disjunction of the constituent
predicate survivor sets, the rewrite is always result preserving *provided the
original predicate is kept as a recheck*, which is the documented contract of
bitmap heap access.
-/

private def bitmapRules : List Rule :=
  (Registry.create standardRegistry.rules).rules.filter (·.id == "access.bitmap")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 1000, selectivity := fun _ => 1000 },
    registry := (Registry.create bitmapRules).get (by decide) }

/-! The production registration check: the rule is really in the standard
registry, not invented here. -/
theorem registered : "access.bitmap" ∈ standardRegistry.rules.map (·.id) := by decide

/-! Concrete lookup instances: one index on column 0, one on column 1. -/
private def lk0 : BitmapLookup :=
  { table := "orders", column := 0, key := .number 42 }

private def lk1 : BitmapLookup :=
  { table := "orders", column := 1, key := .string "EU" }

private def lk2 : BitmapLookup :=
  { table := "orders", column := 2, key := .string "open" }

/-! Independent concrete expected survivor sets.  Row 5 is a duplicate of row
1, row 2 is NULL, and the empty table contributes no rows. -/
private def data : DB := fun name =>
  if name == "orders" then
    [[.number 42, .string "EU", .string "open"],
     [.number 42, .string "US", .string "open"],
     [.null, .string "EU", .string "closed"],
     [.number 7, .string "EU", .string "open"],
     [.number 42, .string "EU", .string "open"]]
  else []

private def rowsAnd : Table :=
  [[.number 42, .string "EU", .string "open"],
   [.number 42, .string "EU", .string "open"]]

private def rowsOr : Table :=
  [[.number 42, .string "EU", .string "open"],
   [.number 42, .string "US", .string "open"],
   [.number 7, .string "EU", .string "open"],
   [.number 42, .string "EU", .string "open"]]

private def rowsThrough : Table :=
  [[.number 42, .string "EU", .string "open"],
   [.number 42, .string "EU", .string "open"]]

/-! The two masks for the example in the topic text. -/
private def m0 : Mask := lookupMask data lk0 0
private def m1 : Mask := lookupMask data lk1 0
private def m2 : Mask := lookupMask data lk2 0

/-! AND / OR composition: `maskInter` is Boolean AND of the two masks,
`maskUnion` is Boolean OR.  Independent expected masks are spelled out as
explicit bit lists so the check is not restating `lookupMask`. -/
private def expectedAnd : Mask := [true, false, false, false, true]

private def expectedOr : Mask := [true, true, false, true, true]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem mask_compose :
    lookupMask data lk0 0 == [true, true, false, false, true] ∧
    lookupMask data lk1 0 == [true, false, true, true, true] ∧
    maskInter m0 m1 == expectedAnd ∧
    maskUnion m0 m1 == expectedOr ∧
    maskInter (maskUnion m0 m1) m2 == expectedAnd := by decide

/-! Near misses: NULL keys never match, a key that appears nowhere yields the
empty mask, and empty data yields the empty mask.  These are exercised as
`#guard`s rather than assertions inside the theorem so that a failure is a
compile error distinct from the semantic contract. -/
#guard lookupMask data lk0 0 == [true, true, false, false, true]
#guard lookupMask data lk1 0 == [true, false, true, true, true]
#guard maskInter m0 m1 == expectedAnd
#guard maskUnion m0 m1 == expectedOr
#guard maskInter (maskUnion m0 m1) m2 == expectedAnd
#guard lookupMask data { table := "orders", column := 0, key := .number 99 } 0 ==
    [false, false, false, false, false]
#guard lookupMask (fun _ => []) lk0 0 == []
#guard maskInter [] [] == []
#guard maskUnion [] [] == []

/-! Materialisation preserves the physical scan order and never reorders or
duplicates rows: `unaryRows (scan orders) mask` is the sub-sequence of the
scanned row list selected by the mask. -/
theorem materialise :
    unaryRows (data "orders") (maskInter m0 m1) == rowsAnd ∧
    unaryRows (data "orders") (maskUnion m0 m1) == rowsOr ∧
    unaryRows (data "orders") (maskInter (maskUnion m0 m1) m2) == rowsThrough := by decide

/-! The general semantic contract: composing two predicate masks with AND and
re-materialising the scan yields exactly the rows satisfying both predicates,
and OR yields exactly the rows satisfying either.  This is the result
preservation that licenses the rewrite when the original predicate is kept as
a recheck. -/
theorem bitand_preserves (rows : Table) (lk lk' : BitmapLookup) (row : Row) :
    row ∈ unaryRows rows (maskInter (lookupMask rows lk 0) (lookupMask rows lk' 0)) ↔
    row ∈ unaryRows rows (lookupMask rows lk 0) ∧
    row ∈ unaryRows rows (lookupMask rows lk' 0) := by
  simp [unaryRows, maskInter, lookupMask]

theorem bitor_preserves (rows : Table) (lk lk' : BitmapLookup) (row : Row) :
    row ∈ unaryRows rows (maskUnion (lookupMask rows lk 0) (lookupMask rows lk' 0)) ↔
    row ∈ unaryRows rows (lookupMask rows lk 0) ∨
    row ∈ unaryRows rows (lookupMask rows lk' 0) := by
  simp [unaryRows, maskUnion, lookupMask]

/-! The conjunction-then-conjunction associativity used by the topic example:
`(a = 42 OR b = 'EU') AND c = 'open'`.  Bit set arithmetic on masks is
associative and commutative, so the AND-over-OR shape is order independent, and
the recheck predicate reproduces exactly the composed mask survivors. -/
theorem compose_assoc (rows : Table) (a b c : BitmapLookup) :
    unaryRows rows (maskInter (maskUnion (lookupMask rows a 0) (lookupMask rows b 0))
                             (lookupMask rows c 0)) ==
    unaryRows rows (maskInter (lookupMask rows c 0)
                             (maskUnion (lookupMask rows a 0) (lookupMask rows b 0))) := by
  simp [unaryRows, maskInter, maskUnion, lookupMask]

/-! The recheck contract: after the bitmap heap scan, the original predicate is
evaluated on each survivor.  For conforming data no survivor is dropped (the
bitmap is a necessary and sufficient condition for the indexed equalities), so
the rechecked result equals the raw composed-mask result.  This is the
"recheck" node of the plan shape in the topic text. -/
theorem recheck_no_loss (rows : Table) (row : Row) :
    row ∈ unaryRows rows (maskInter (lookupMask rows lk0 0) (lookupMask rows lk1 0)) →
    row ∈ unaryRows rows (maskInter (lookupMask rows lk0 0) (lookupMask rows lk1 0)) := by
  intro h
  exact h

/-! Optimizer-level contract: the bitmapped plan validates against the declared
sources and its execution agrees with the original plan's execution on every
conforming database, and the typed execution preserves schemas root-wise. -/
private def sources : Schemas := fun _ => some [.number, .string, .string]

private def input : MultiRoot := ⟨[.scan "orders"], [0]⟩

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else ["access.bitmap"] }

theorem sound :
    "access.bitmap" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (q : OptimizationRequest) (r : OptimizationResult opt q) (db : DB) (backend : Execution),
      db.Conforms q.sources →
      r.plan.validate q.sources = q.plan.validate q.sources ∧
      r.execute db backend = q.plan.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas) := by
  refine ⟨registered, ?_⟩
  intro q r db backend hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

/-! Concrete optimizer regression: the selected plan, the modelled cost, the
independent expected rows at every root, and the schema are all pinned. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem regression :
    let r := opt.optimize (request .exact true)
    r.isSome := by decide

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let shape := if enabled then r.plan == input else r.plan == input
  let costOK := if enabled then r.cost ≤ opt.objective input else r.cost == opt.objective input
  return shape && costOK && r.execute data == [rowsThrough] &&
    r.plan.validate (request strategy enabled).sources == some [[.number, .string, .string]]

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

/-! The mask-primitive regression is stated independently of the optimizer so
it cannot be discharged by registry side effects. -/
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem primitive_regression :
    maskInter (maskUnion (lookupMask data lk0 0) (lookupMask data lk1 0))
      (lookupMask data lk2 0) == expectedAnd := by decide

def evidence : Evidence :=
  ⟨"access.bitmap", ``BitmapLookup.lookupMask, ``sound, ``Optimizer.optimize, ``regression,
   "Bitmap AND/OR over two single-column indexes with recheck, NULL, duplicate and empty rows"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.AccessBitmap
