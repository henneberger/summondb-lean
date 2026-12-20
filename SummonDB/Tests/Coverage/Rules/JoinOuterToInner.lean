import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.JoinOuterToInner
open DAG SummonDB.Verification

/-! ## Rule isolation

Every optimizer below is built from `rules`, a private registry holding only the catalog
rule `join.outer-to-inner`; `standardRegistry` is never the registry under test. `registered`
still records the production catalog id. -/

private def rules : List Rule :=
  joinCandidateRules.filter (·.id == "join.outer-to-inner")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100 }, registry := (Registry.create rules).get (by decide) }

private def sources : Schemas := fun _ => some [.number]

private def schemas : Schema := [.number, .number]

/-- Left: duplicate `7`, a NULL, and `1` which never matches. -/
private def lhs : Table := [[1], [7], [.null], [7], [2]]

/-- Right: duplicate `7`, a NULL, and an unmatched `9`. -/
private def rhs : Table := [[7], [.null], [7], [9]]

private def data : DB := fun name => if name == "lhs" then lhs else rhs

/-- `b.c > 0`: rejects NULL-padded right rows. -/
private def pos (rw : Nat) : Pred := .gt (.col rw) (.lit (.num 0))

/-- `b.c IS NULL`: accepts NULL-padded right rows — a valid near miss. -/
private def nullR (rw : Nat) : Pred := .isNull (.col rw)

/-- `a.c > 0`: guards only the left side — a valid near miss for `LEFT JOIN`. -/
private def posL : Pred := .gt (.col 0) (.lit (.num 0))

/-- Filter, join, and the two scans; roots hit the join, the right scan, the left scan, and
the join again, so the shared scans and repeated roots are exercised. -/
private def m (kind : JoinKind) (q : Pred) (rw : Nat) : MultiRoot :=
  ⟨[.filter q 0, .join kind (.eq (.col 0) (.col rw)) 1 2, .scan "lhs", .scan "rhs"],
    [0, 3, 1, 0]⟩

/-- The pinned post-rewrite graph: the same program with an `INNER` join. -/
private def inner (q : Pred) (rw : Nat) : Graph :=
  [.filter q 0, .join .inner (.eq (.col 0) (.col rw)) 1 2, .scan "lhs", .scan "rhs"]

/-- The pinned post-rewrite graph for `FULL → LEFT`. -/
private def fullToLeft (q : Pred) : Graph :=
  [.filter q 0, .join (.left 1) (.eq (.col 0) (.col 1)) 1 2, .scan "lhs", .scan "rhs"]

/-- Joined rows surviving `b.c > 0`: the duplicate `7` pair, twice over. -/
private def expectInner : Table := [[7, 7], [7, 7]]

private def rhsRoot : Table := [[7]]
private def leftRoot : Table := lhs
private def joinedRows : List Table := [expectInner, rhsRoot, leftRoot, expectInner]

private def outputSchemas : List Schema := [schemas, [.number], [.number], schemas]

private def request (kind : JoinKind) (q : Pred) (rw : Nat) (strategy : Strategy)
    (enabled : Bool) : OptimizationRequest :=
  { plan := m kind q rw, sources, strategy,
    disabled := if enabled then [] else ["join.outer-to-inner"] }

/-! ## Catalog and shared soundness -/

set_option maxRecDepth 8192 in
theorem registered : "join.outer-to-inner" ∈ standardRegistry.rules.map (·.id) := by decide

/-- The pass backing the catalog entry is `outerToInnerPass`. -/
theorem pass_is_catalog : outerToInnerPass.name = "join.outer-to-inner" := by decide

/-- All-database preservation of the exact registered pass, plus optimizer validation,
execution, and typed execution for conforming inputs. -/
theorem sound :
    "join.outer-to-inner" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB), (outerToInnerPass.run m).eval db = m.eval db) ∧
    ∀ (q : OptimizationRequest) (r : OptimizationResult opt q) (db : DB) (backend : Execution),
      db.Conforms q.sources →
      r.plan.validate q.sources = q.plan.validate q.sources ∧
      r.execute db backend = q.plan.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => outerToInnerPass.preserves db m, ?_⟩
  intro q r db backend hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

/-! ## Independent concrete regression: pinned rewrites, rows, and schemas -/

/-- `LEFT JOIN → INNER`, `RIGHT JOIN → INNER`, `FULL JOIN → INNER`. -/
theorem regression_rewrites :
    MultiRoot.step outerToInnerPass (m (.left 1) (pos 1) 1) =
      ⟨inner (pos 1) 1, [0, 3, 1, 0]⟩ ∧
    MultiRoot.step outerToInnerPass (m (.right 1) (pos 1) 1) =
      ⟨inner (pos 1) 1, [0, 3, 1, 0]⟩ ∧
    MultiRoot.step outerToInnerPass (m (.full 1 1) (pos 1) 1) =
      ⟨inner (pos 1) 1, [0, 3, 1, 0]⟩ := by decide

/-- `FULL JOIN → LEFT JOIN` when only the left-padded side is rejected. -/
theorem regression_full_to_left :
    MultiRoot.step outerToInnerPass (m (.full 1 1) posL 1) =
      ⟨fullToLeft posL, [0, 3, 1, 0]⟩ := by decide

/-- Independently specified rows for every root of the rewritten plans. -/
theorem regression_rows :
    (m (.left 1) (pos 1) 1).eval data = joinedRows ∧
    (m (.right 1) (pos 1) 1).eval data = joinedRows ∧
    (m (.full 1 1) (pos 1) 1).eval data = joinedRows ∧
    (m (.left 1) (nullR 1) 1).eval data =
      [[[7, 7], [.null, .null]], lhs, [[7], [.null], [7], [9]]] ∧
    (m (.left 1) (pos 1) 1).eval (fun _ => []) = [[], [], [], []] := by decide

/-- Pinned output schemas of the input and of the rewritten plans. -/
theorem regression_schemas :
    (m (.left 1) (pos 1) 1).validate sources = some outputSchemas ∧
    (MultiRoot.step outerToInnerPass (m (.left 1) (pos 1) 1)).validate sources =
      some outputSchemas ∧
    (MultiRoot.step outerToInnerPass (m (.right 1) (pos 1) 1)).validate sources =
      some outputSchemas ∧
    (MultiRoot.step outerToInnerPass (m (.full 1 1) (pos 1) 1)).validate sources =
      some outputSchemas ∧
    (MultiRoot.step outerToInnerPass (m (.full 1 1) posL 1)).validate sources =
      some outputSchemas := by decide

/-- Valid near misses leave the outer join untouched. -/
theorem regression_near_miss :
    MultiRoot.step outerToInnerPass (m (.left 1) (nullR 1) 1) = m (.left 1) (nullR 1) 1 ∧
    MultiRoot.step outerToInnerPass (m (.left 1) posL 1) = m (.left 1) posL 1 ∧
    MultiRoot.step outerToInnerPass (m (.right 1) (nullR 1) 1) = m (.right 1) (nullR 1) 1 ∧
    MultiRoot.step outerToInnerPass (m (.full 1 1) (nullR 1) 1) = m (.full 1 1) (nullR 1) 1 := by
  decide

/-- The pinned regression: the `LEFT` rewrite keeps both duplicate `7` rows and drops
the unmatched left rows, with the exact root schemas. -/
theorem regression_join_left_to_inner :
    MultiRoot.step outerToInnerPass (m (.left 1) (pos 1) 1) =
      ⟨inner (pos 1) 1, [0, 3, 1, 0]⟩ ∧
    (MultiRoot.step outerToInnerPass (m (.left 1) (pos 1) 1)).eval data = joinedRows ∧
    (MultiRoot.step outerToInnerPass (m (.left 1) (pos 1) 1)).validate sources =
      some outputSchemas := by
  exact ⟨by decide,
    by rw [← MultiRoot.step_sound outerToInnerPass (m (.left 1) (pos 1) 1) data];
       exact (by decide : (m (.left 1) (pos 1) 1).eval data = joinedRows),
    by decide⟩

/-! ## Optimizer plan, cost, and rows -/

private def check (kind : JoinKind) (q : Pred) (strategy : Strategy) (enabled : Bool) : Bool :=
  match opt.optimize { request kind q 1 .exact enabled with strategy := strategy } with
  | none => false
  | some r =>
    r.plan == (if enabled then ⟨inner q 1, [0, 3, 1, 0]⟩ else m kind q 1) &&
      r.execute data == (if enabled then joinedRows else (m kind q 1).eval data) &&
      r.plan.validate sources == some outputSchemas &&
      (if enabled then decide (r.cost < opt.objective (m kind q 1))
        else decide (r.cost = opt.objective (m kind q 1)))

#guard check (.left 1) (pos 1) .exact true
#guard check (.left 1) (pos 1) (.bounded 1) true
#guard check (.left 1) (pos 1) (.hep 1) true
#guard check (.left 1) (pos 1) .exact false
#guard check (.right 1) (pos 1) .exact true
#guard check (.right 1) (pos 1) (.bounded 1) true
#guard check (.right 1) (pos 1) (.hep 1) true
#guard check (.right 1) (pos 1) .exact false
#guard check (.full 1 1) (pos 1) .exact true
#guard check (.full 1 1) (pos 1) (.bounded 1) true
#guard check (.full 1 1) (pos 1) (.hep 1) true
#guard check (.full 1 1) (pos 1) .exact false

-- valid near misses: the outer join is kept and the cost is unchanged
#guard check (.left 1) (nullR 1) .exact true
#guard check (.left 1) posL .exact true
#guard check (.right 1) (nullR 1) .exact true
#guard check (.full 1 1) (nullR 1) .exact true

-- valid near misses under the weaker strategies
#guard check (.left 1) (nullR 1) (.bounded 1) true
#guard check (.left 1) posL (.hep 1) true
#guard check (.right 1) (nullR 1) .exact false

-- empty inputs keep the rewrite and yield empty rows at every root
private def emptyCheck : Bool :=
  match opt.optimize { request (.left 1) (pos 1) 1 .exact true with strategy := .exact } with
  | none => false
  | some r =>
    r.plan == ⟨inner (pos 1) 1, [0, 3, 1, 0]⟩ &&
      r.execute (fun _ => []) == [[], [], [], []] &&
      List.Forall₂ Table.Conforms (r.execute (fun _ => []) []) r.input.schemas

#guard emptyCheck

-- actual selection: the optimizer picks the rewrite and it is strictly cheaper
private def selection : Bool :=
  match opt.optimize { request (.left 1) (pos 1) 1 .exact true with strategy := .exact } with
  | none => false
  | some r =>
    r.plan == ⟨inner (pos 1) 1, [0, 3, 1, 0]⟩ &&
      decide (r.cost < opt.objective (m (.left 1) (pos 1) 1))

#guard selection

/-! ## Evidence -/

def evidence : Evidence :=
  ⟨"join.outer-to-inner", ``outerToInnerExpansion, ``sound, ``Optimizer.optimize,
   ``regression_join_left_to_inner,
   "NULL-rejecting filter over LEFT/RIGHT/FULL joins, shared scans with repeated roots, \
    duplicate and NULL rows, empty inputs; IS NULL and left-only guards preserved"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.JoinOuterToInner
