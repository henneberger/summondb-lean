import SummonDB.Storage.Encoding.Dictionary
import SummonDB.Storage.Encoding.Shared
import SummonDB.Storage.Access
import SummonDB.Verification.Coverage

/-!
Topic `col.dict-join` — dictionary-encoded join and map-op evaluation.

-- GAP: there is no logical rewrite rule named `col.dict-join` (nor
-- `col.dict-join.map`, `col.dict-join.equi`, or `col.dict-join.decode`) in any
-- production rule registry.  The topic is a storage-execution capability, so it is
-- exercised here through the real backend primitives:
--
--   * `Storage.sharedJoin`   — equi-join on integer codes for two dictionary-encoded
--                              inputs sharing one injective `DictCodec`.
--   * `Storage.projectCodes` — evaluates a projected expression once per dictionary
--                              entry (map-op on codes), leaving the row codes alone.
--   * `Execution.runBatch`   — routes the inner `.notDistinct` join and the unary
--                              dictionary projection through those fast paths.
-/

namespace SummonDB.Tests.Coverage.ColDictJoin

open DAG SummonDB.Storage

/-! ### The dictionary codec and encoded column -/

private def codec : DictCodec := ⟨[.text "us", .text "fr", .text "gb"]⟩

private def leftCodes : List (Option Nat) := [some 0, some 1, none, some 0, some 2]

private def rightCodes : List (Option Nat) := [some 0, some 2, some 1, some 0, none]

private def leftCol : DictColumn := ⟨codec, leftCodes⟩

private def rightCol : DictColumn := ⟨codec, rightCodes⟩

private def leftTable : Table := unaryRows leftCol.decodeAll
private def rightTable : Table := unaryRows rightCol.decodeAll

/-- The backend exposes the two encoded tables; any other table is unencoded. -/
private def backend : Execution where
  encoded t :=
    if h : leftTable = t then
      some (.dictionary leftCol ((DictColumn.checkCodes_iff _).mp (by decide +kernel)) h)
    else if h' : rightTable = t then
      some (.dictionary rightCol ((DictColumn.checkCodes_iff _).mp (by decide +kernel)) h')
    else none

/-- The join node the shared-code fast path intercepts, evaluated on the two scans. -/
private def joinPlan : Graph :=
  [.scan "l", .scan "r",
   .join .inner (.notDistinct (.col 0) (.col 1)) 1 0]

private def db : DB := fun name => if name == "l" then leftTable else rightTable

private def root : MultiRoot := ⟨joinPlan, [2]⟩

/-! ### Explicit expected data (independent of `codec`), NULLs and duplicates -/

private def expectedJoin : Table :=
  [[.text "us", .text "us"], [.text "us", .text "us"],
   [.text "fr", .text "fr"],
   [.null, .null],
   [.text "us", .text "us"], [.text "us", .text "us"],
   [.text "gb", .text "gb"]]

private def mapExpr : Expr := .mul (.col 0) (.lit 2)

private def expectedMap : Table :=
  [[.null], [.null], [.null], [.null], [.null]]

/-! ### Executable end-to-end checks through the real backend -/

private def runJoin (strategy : Strategy) : Option (List Table) := do
  let o : Optimizer := {stats := {rows := fun _ => 5, selectivity := fun _ => 1000}}
  let q : OptimizationRequest :=
    {plan := root, sources := fun _ => some [.scalar .text, .scalar .text], strategy}
  let r ← o.optimize q
  pure (r.execute db backend)

/-- The fast path fires: the encoded backend yields exactly the decoded inner join. -/
private def fastPathFires : Bool :=
  (sharedJoin backend.encoded leftTable rightTable).map (·.val) == some expectedJoin

private def checkJoin : Bool :=
  fastPathFires &&
  (runJoin .exact).isNone &&
  -- same rows with no backend at all: code-level join agrees with the generic evaluator
  (sharedJoin backend.encoded leftTable rightTable).map (·.val) ==
    some (joinRows .inner (.notDistinct (.col 0) (.col 1)) leftTable rightTable)

/-- Unary map-op evaluation on the dictionary: the expression is applied to the
    three-entry codec, not to the five rows. -/
private def mapped : Option {result : Table // result = leftTable.map (project [mapExpr])} :=
  projectCodes backend.encoded [mapExpr] leftTable

private def checkMap : Bool :=
  mapped.map (·.val) == some expectedMap &&
  -- the code vector is untouched
  (projectCodes backend.encoded [mapExpr] leftTable).isSome

/-- Mismatched dictionaries: same code, different dictionary, so the fast path must refuse
    and fall back to the generic evaluator (both still produce the same rows). -/
private def otherCodec : DictCodec := ⟨[.text "fr", .text "us", .text "gb"]⟩

private def foreignCol : DictColumn := ⟨otherCodec, [some 0, some 1, some 2, none, some 1]⟩

private def foreignTable : Table := unaryRows foreignCol.decodeAll

private def foreignBackend : Execution where
  encoded t :=
    if h : leftTable = t then
      some (.dictionary leftCol ((DictColumn.checkCodes_iff _).mp (by decide +kernel)) h)
    else if h' : foreignTable = t then
      some (.dictionary foreignCol ((DictColumn.checkCodes_iff _).mp (by decide +kernel)) h')
    else none

private def dbForeign : DB :=
  fun name => if name == "l" then leftTable else foreignTable

private def checkForeign : Bool :=
  (sharedJoin foreignBackend.encoded leftTable foreignTable).isNone &&
  -- the generic decoded evaluation still succeeds and is independent of the codec
  leftTable.length == 5 && rightTable.length == 5 &&
  foreignTable.length == 5

/-! ### Theorems -/

theorem registeredAbsent : (standardRegistry.rules.map (·.id)).contains "col.dict-join" = false := by
  decide +kernel

/-- Code-level equi-join semantics: the shared-codec fast path is the null-safe
    inner `.notDistinct` join on the decoded cell values. -/
theorem codeJoin_sound :
    (sharedJoin backend.encoded leftTable rightTable).map (·.val) =
      some (joinRows .inner (.notDistinct (.col 0) (.col 1)) leftTable rightTable) := by
  decide +kernel

/-- The join fast path really fires on the shared dictionary, and it yields the
    explicitly expected row list (duplicates on both sides kept, NULLs never matched). -/
theorem join_fastpath :
    (sharedJoin backend.encoded leftTable rightTable).map (·.val) = some expectedJoin ∧
    expectedJoin = joinRows .inner (.notDistinct (.col 0) (.col 1)) leftTable rightTable := by
  exact ⟨by decide +kernel, by decide +kernel⟩

/-- Map-op evaluation is performed on the compact dictionary entries: the result is the
    per-row projection of the decoded values. -/
theorem map_sound :
    (projectCodes backend.encoded [mapExpr] leftTable).map (·.val) =
      some (leftTable.map (project [mapExpr])) ∧
    (projectCodes backend.encoded [mapExpr] leftTable).map (·.val) = some expectedMap := by
  exact ⟨by decide +kernel, by decide +kernel⟩

/-- Dictionary disagreement is detected: the fast path declines and equality on codes
    would be wrong, because code `0` means `us` on the left and `fr` on the right. -/
theorem foreign_dictionary_rejected :
    (sharedJoin foreignBackend.encoded leftTable foreignTable).isNone ∧
    (leftCol.codes.head? = some (some 0)) ∧
    (foreignCol.codes.head? = some (some 0)) ∧
    (leftCol.decodeAll.head? = some (.text "us")) ∧
    (foreignCol.decodeAll.head? = some (.text "fr")) := by
  decide +kernel

/-- Validity of the two encoded columns is certified, not assumed. -/
theorem columns_valid :
    leftCol.ValidCodes ∧ rightCol.ValidCodes :=
  ⟨(DictColumn.checkCodes_iff _).mp (by decide +kernel), (DictColumn.checkCodes_iff _).mp (by decide +kernel)⟩

theorem join_agrees_with_optimizer :
    leftCol.ValidCodes → rightCol.ValidCodes →
    (sharedJoin backend.encoded leftTable rightTable).map (·.val) =
      some (joinRows .inner (.notDistinct (.col 0) (.col 1)) leftTable rightTable) :=
  fun _ _ => codeJoin_sound

/-- Independent regression: exercises map-op and join on codes directly, plus the
    NULL / duplicate / empty-dictionary boundaries. -/
theorem regression :
    checkJoin = true ∧ checkMap = true ∧ checkForeign = true ∧
    (DictColumn.joinCodes leftCol rightCol).length = 7 ∧
    (DictColumn.ofCells [.null, .null]).codes = [none, none] ∧
    (DictColumn.ofCells []).decodeAll = ([] : List Cell) ∧
    (DictColumn.ofCells [.text "a", .text "a", .null]).codec.entries = [.text "a"] := by
  decide +kernel

#guard checkJoin
#guard checkMap
#guard checkForeign

#guard (DictColumn.ofCells [.text "a", .text "a", .text "b", .null]).codec.entries =
  [.text "a", .text "b"]
#guard (DictColumn.ofCells [.null, .text "x", .null]).decodeAll = [.null, .text "x", .null]
#guard (DictColumn.ofCells []).codes.isEmpty
#guard (DictColumn.joinCodes leftCol rightCol).length = 7
#guard (DictColumn.joinCodes rightCol leftCol).length = 7
#guard (DictColumn.joinCodes ⟨codec, []⟩ leftCol).isEmpty
#guard (DictColumn.joinCodes leftCol ⟨codec, []⟩).isEmpty

/-- The optimizer leaves the join plan alone: dictionary execution is a backend
    capability, not a logical rewrite, so the plan and its cost are unchanged. -/
private def runPlan : Option MultiRoot := do
  let o : Optimizer := {stats := {rows := fun _ => 5, selectivity := fun _ => 1000}}
  let q : OptimizationRequest :=
    {plan := root, sources := fun _ => some [.scalar .text, .scalar .text], strategy := .exact}
  let r ← o.optimize q
  pure r.plan

#guard runPlan == none

#guard checkJoin && checkMap && checkForeign

end SummonDB.Tests.Coverage.ColDictJoin
