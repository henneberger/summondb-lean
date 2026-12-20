import SummonDB.Optimizer
import SummonDB.Verification.Coverage

/-!
# `col.vkey-join` — shared string-heap offset join (`vkeyjoin`)

There is no registered logical rewrite for this topic (`col.vkey-join` only appears
in the documentation of the dictionary encoding). The actual production behaviour is
the certified *physical* dictionary shortcut in `SummonDB/Storage/Encoding/Shared.lean`:

* `sharedJoin` recognizes two unary operands that expose a dictionary codec
  (`FilterAccess.dictionary`, i.e. a shared deduplicated string heap with its
  `ValidCodes` certificate) and, when both codecs are *literally* equal and injective,
  joins the two columns /directly on their compact integer codes/ (`DictColumn.joinCodes`)
  instead of decoding into the string heap and comparing strings.
* `Execution.runBatch` installs it for exactly the shape
  `.join .inner (.notDistinct (.col 0) (.col 1)) i j`; the fallback is the ordinary
  join, so every other shape (NULL-unsafe `=`, semi/anti, different codecs, ...) stays
  with the generic path.
* `DictCodec.decodeOpt_eq_iff` is the 1-to-1 bijection law that licenses the offset join.

Everything below is exercised against the real production `sharedJoin`, `runBatch`
(`Optimizer.optimize` + `OptimizationResult.execute`) and `Execution.encoded` field.
-/

namespace SummonDB.Tests.Coverage.ColVkeyJoin
open DAG Physical Storage Verification

/-- The NULL-safe unary join shape the `vkeyjoin` shortcut is registered for. -/
private def joinPred : Pred := .notDistinct (.col 0) (.col 1)

/-- The string-heap layout: offsets `0,1` name `vheap[0],vheap[1]`.
    Rows are `"uk"`, `"us"`, `"uk"`, NULL — the shared heap is deduplicated. -/
private def textColumn : DictColumn :=
  ⟨⟨[.text "us", .text "uk"]⟩, [some 1, some 0, some 1, none]⟩

private def textRows : Table := unaryRows textColumn.decodeAll

/-- A *second* column over the same heap, reached by a projection that keeps a
    non-trivial subsequence: `[some 1, none, some 0]`. -/
private def projColumn : DictColumn :=
  ⟨textColumn.codec, [some 1, none, some 0]⟩

private def projRows : Table := unaryRows projColumn.decodeAll

/-- A near miss: same distinct string set, but the heap was built in the other
    order (`offsets are not comparable across heaps`). -/
private def otherHeapColumn : DictColumn :=
  ⟨⟨[.text "uk", .text "us"]⟩, [none, some 0, some 1]⟩

private def otherHeapRows : Table := unaryRows otherHeapColumn.decodeAll

private def validText : textColumn.ValidCodes :=
  (DictColumn.checkCodes_iff _).mp (by decide)
private def validProj : projColumn.ValidCodes :=
  (DictColumn.checkCodes_iff _).mp (by decide)
private def validOther : otherHeapColumn.ValidCodes :=
  (DictColumn.checkCodes_iff _).mp (by decide)

/-- A backend whose `encoded` hook advertises the shared-heap dictionary access for
    `textRows` and `projRows`, and nothing else. -/
private def heapBackend : Execution :=
  { encoded := fun t =>
      if h : textRows = t then some (.dictionary textColumn validText h)
      else if h : projRows = t then some (.dictionary projColumn validProj h)
      else none }

/-! ## Registered-shape contract: the shortcut fires exactly on the shared heap -/

theorem sharedHeap_recognized :
    (sharedJoin heapBackend.encoded textRows textRows).isSome = true ∧
    (sharedJoin heapBackend.encoded textRows projRows).isSome = true ∧
    (sharedJoin heapBackend.encoded projRows textRows).isSome = true := by decide

/-- Negative boundaries: a different heap (even with the same string set), a column
    without any dictionary access, the empty table, and the empty-heap column. -/
private def emptyColumn : DictColumn := ⟨⟨[]⟩, []⟩
private def emptyHeapRows : Table := unaryRows emptyColumn.decodeAll

theorem notSharedHeap_rejected :
    emptyHeapRows = [] ∧
    (sharedJoin heapBackend.encoded textRows otherHeapRows).isNone = true ∧
    (sharedJoin heapBackend.encoded otherHeapRows textRows).isNone = true ∧
    (sharedJoin (Execution.mk).encoded textRows textRows).isNone = true ∧
    (sharedJoin (Execution.mk).encoded emptyHeapRows textRows).isNone = true ∧
    (sharedJoin heapBackend.encoded textRows emptyHeapRows).isNone = true := by decide

/-! ## The integer-offset join and the heap join agree -/

/-- The offset join joins codes; NULL codes match each other (`notDistinct`). -/
private def codeJoin : Table := textColumn.joinCodes textColumn

theorem offsetJoin_table :
    codeJoin = [[.text "uk", .text "uk"], [.text "us", .text "us"],
                [.text "uk", .text "uk"], [.null, .null]] := by decide

/-- 1-to-1 bijection: for the shared, deduplicated heap, integer-offset equality is
    exactly decoded-string equality (and the same holds for the `Option Nat` codes). -/
theorem offsetJoin_is_heapJoin :
    codeJoin = joinRows .inner joinPred textRows textRows ∧
    (∀ c1 c2 : Option Nat, c1 ∈ textColumn.codes → c2 ∈ textColumn.codes →
      (textColumn.codec.decodeOpt c1 = textColumn.codec.decodeOpt c2 ↔ c1 = c2)) ∧
    textColumn.codec.entries.Nodup ∧ Cell.null ∉ textColumn.codec.entries := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact textColumn.joinCodes_correct textColumn validText validText rfl ⟨by decide, by decide⟩
  · intro c1 c2 h1 h2
    exact DictCodec.decodeOpt_eq_iff ⟨by decide, by decide⟩ (validText c1 h1) (validText c2 h2)
  · decide
  · decide

/-! ## End-to-end through the real optimizer and the certified execution backend -/

/-- `join` of the shared heap with itself plus the two consumers of the repeated root. -/
private def sharedInput (right : Table) : MultiRoot :=
  ⟨[.join .inner joinPred 1 2, .scan "left", .scan "right"], [0, 1, 0]⟩

private def dataFor (right : Table) : DB := fun name =>
  if name == "left" then textRows else right

/-- Everything the optimizer may do to this graph, but with the dictionary backend. -/
private def opt : Optimizer :=
  { stats := { rows := fun _ => 4, selectivity := fun _ => 1000 } }

private def request (right : Table) (strategy : Strategy) : OptimizationRequest :=
  { plan := sharedInput right, sources := fun _ => some [.scalar .text], strategy }

/-- Explicit expected outputs, relative to the roots `[0, 1, 0]`. -/
private def expectedShared := [codeJoin, textRows, codeJoin]

theorem shortcut_selected :
    (sharedJoin heapBackend.encoded textRows textRows).map (·.val) = some codeJoin ∧
    codeJoin = joinRows .inner joinPred textRows textRows ∧
    -- matching heap but other codebook: no shortcut, and the generic join is *not*
    -- the offset join (codes 1 vs 0 decode to different strings).
    (sharedJoin heapBackend.encoded textRows otherHeapRows).isNone = true ∧
    joinRows .inner joinPred textRows otherHeapRows = [] ∧
    -- NULL-safe: NULL rows of the two sides would match under a plain `=`.
    joinRows .inner (.eq (.col 0) (.col 1)) [[.null]] [[.null]] = [] ∧
    joinRows .inner joinPred [[.null]] [[.null]] = [[.null, .null]] := by
  refine ⟨by decide, ?_, by decide, ?_, ?_, ?_⟩
  · exact textColumn.joinCodes_correct textColumn validText validText rfl ⟨by decide, by decide⟩
  · decide
  · decide
  · decide

/-- Empty data on both sides stays empty and still validates to the same schema. -/
private def emptyData : DB := fun _ => []

theorem empty_data_empty_result :
    (sharedInput textRows).eval emptyData = [[], [], []] ∧
    (sharedInput textRows).validate (fun _ => some [.scalar .text]) =
      some [[.scalar .text, .scalar .text], [.scalar .text], [.scalar .text, .scalar .text]] := by
  decide

/-- The optimizer preserves roots and their order/multiplicity, keeps the graph shape
    on this input, and the backend-computed result equals the heap semantics. -/
private def check (strategy : Strategy) (right : Table) (want : Table)
    (wantOther : Bool) : Bool := Id.run do
  let some r := opt.optimize (request right strategy) | return false
  let db := dataFor right
  let fires := (sharedJoin heapBackend.encoded textRows right).isSome == wantOther
  return r.plan.roots == (sharedInput right).roots &&
    r.plan == sharedInput right &&
    fires &&
    r.execute db heapBackend == [want, textRows, want] &&
    r.execute db heapBackend == r.execute db {} &&
    r.plan.validate (request right strategy).sources ==
      some [[.scalar .text, .scalar .text], [.scalar .text], [.scalar .text, .scalar .text]]

#guard check .exact textRows codeJoin true
#guard check (.bounded 1) textRows codeJoin true
#guard check (.hep 1) textRows codeJoin true
#guard check .exact otherHeapRows [] false

/-- Disabling every registered rule (the shortcut is not a registered rule, so this
    only pins the invariant "no logical rewrite changes the graph") leaves the plan
    and the backend-computed rows untouched. -/
#guard Id.run do
  let disabled := standardRegistry.rules.map (·.id)
  let q := { request textRows .exact with disabled }
  let some r := opt.optimize q | return false
  return r.plan == sharedInput textRows &&
    r.execute (dataFor textRows) heapBackend == expectedShared

/-! ## Independent regression over the physical layer alone -/

theorem regression :
    DictColumn.joinCodes textColumn textColumn =
      joinRows .inner (.notDistinct (.col 0) (.col 1)) textRows textRows ∧
    textRows = [[.text "uk"], [.text "us"], [.text "uk"], [.null]] ∧
    textColumn.codes = [some 1, some 0, some 1, none] ∧
    projColumn.codes = [some 1, none, some 0] ∧
    unaryRows projColumn.decodeAll = [[.text "uk"], [.null], [.text "us"]] ∧
    -- the shortcut is defined only for the registered join shape: this predicate and
    -- its `=` variant are what the code path distinguishes.
    joinPred == .notDistinct (.col 0) (.col 1) := by
  decide

/-! ## Evidence

`col.vkey-join` has no registered logical rule id, so the evidence names the real
production primitive (`SummonDB.Storage.sharedJoin`) and the optimizer's real
execution entry point (`SummonDB.Optimizer.optimize`).
-/

def evidence : Evidence :=
  ⟨"col.vkey-join", ``sharedJoin, ``offsetJoin_is_heapJoin, ``Optimizer.optimize,
   ``regression,
   "Shared deduplicated string-heap offsets joined as integer codes; mismatched heaps and NULL-safe equality boundaries"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.ColVkeyJoin
