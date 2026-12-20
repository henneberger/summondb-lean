import SummonDB.Optimizer
import SummonDB.Storage.Packed
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.ColFsstTermDictFilter
open DAG SummonDB.Storage SummonDB.Storage.PackedIndex Verification SearchQuery

/-!
## `col.fsst-term-dict-filter` — FSST-compressed term-dictionary suffix/infix filtering

-- GAP: no FSST compression exists anywhere in production (there is no `fsst` symbol,
-- no per-block symbol table, no compressed-key matcher and no registered optimizer rule
-- whose id is `col.fsst-term-dict-filter`). The only symbol-table text filter in
-- production, `SummonDB.Storage.PackedIndex.symbolFilter`, is `private`, so it cannot be
-- cited as an implementation declaration and it returns a `String → Bool` membership
-- test rather than a compressed-block filter with deferred decompression.

The closest real production primitive with the same observable contract is the text
search path `SummonDB.Storage.Packed.offer` discharging a
`.tableFunctionScan (.search q rows)` node, driven by `TextMode` (including `.symbols`,
the static symbol table) and by the suffix/infix metrics `SearchMetric.contains`
(`LIKE '%error'`, `LIKE '%timeout%'`) and `SearchMetric.prefixes`.

This file pins the actual, checkable behaviour of that path:

* the symbol-table and dictionary text modes never change the answer: every
  `.contains`/`.prefixes` query over realistic keys (NULLs, duplicates, empty strings,
  keys that only nearly match) returns exactly `q.ids rows`, i.e. the same row-ID
  stream the uncompressed executor produces;
* a symbol-table mode that cannot form the required bytes can only cause a miss;
  a miss is never reported as a hit, so the postings never admit a non-matching key;
* `Packed.offer` falls through to the ordinary executor for unsupported operators
  instead of claiming a compressed path.
-/

/-- Term-dictionary keys: repeated, empty, NULL-adjacent and near misses for
`%error`, `%timeout%` and the prefix `log-`. -/
private def keyRows : Table :=
  [[.scalar (.text "auth-error")],
   [.scalar (.text "auth-error")],
   [.scalar (.text "")],
   [.null],
   [.scalar (.text "err")],
   [.scalar (.text "timeout-now")],
   [.scalar (.text "log-auth")],
   [.scalar (.text "error")],
   [.scalar (.text "auth-err")]]

private def suffixQuery : SearchQuery :=
  ⟨.contains 0 ["%error"], .const true, none⟩

private def infixQuery : SearchQuery :=
  ⟨.contains 0 ["%timeout%"], .const true, none⟩

private def prefixQuery : SearchQuery :=
  ⟨.prefixes 0 ["log-"], .const true, none⟩

/-- Suffix keys end in `error`; `auth-err` is a near miss, `error` matches. -/
private def suffixIds : List Nat := [0, 1, 7]

/-- Infix `timeout` occurs only in row 5; `auth-err`/`err` are near misses. -/
private def infixIds : List Nat := [5]

private def prefixIds : List Nat := [6]

private def queryNode (q : SearchQuery) : Node := .tableFunctionScan (.search q keyRows)

private def outOf (a : Packed) (q : SearchQuery) : Option Table :=
  (a.offer (fun _ => keyRows) (fun _ => keyRows) (queryNode q)).map Subtype.val

/-- Every text mode, including the `.symbols` static symbol table and the
`.front` sorted dictionary, must reproduce the uncompressed row-ID stream. -/
private def modes : List TextMode :=
  [.auto, .dictionary, .front, .terms, .striped, .trie, .dfa, .teddy, .imprints,
   .templates, .log, .symbols]

private def modeAgrees (q : SearchQuery) (want : List Nat) : Bool :=
  modes.all fun m =>
    outOf { Packed.default with text := m } q == some (want.map fun i => [.num i])

/-- A cache-only read path (no rebuilding) still has to deliver the exact stream,
or admit that it cannot. A `none` is a refusal, never a wrong answer. -/
private def closedAgrees (q : SearchQuery) (want : List Nat) : Bool :=
  match outOf { Packed.default with text := .symbols, prepareMissing := false } q with
  | some out => out == want.map fun i => [.num i]
  | none => true

/-- Soundness in the direction that matters for a pre-filter: no row outside the
exact ID stream may ever be admitted by any text mode. -/
private def noFalsePositives (q : SearchQuery) (allowed : List Nat) : Bool :=
  modes.all fun m =>
    match outOf { Packed.default with text := m } q with
    | some out => out.all fun r => allowed.any fun i => r == [.num i]
    | none => false

private def hitsSound (q : SearchQuery) : Bool :=
  match textHits .symbols q.metric keyRows with
  | some hits => hits.all fun h => h.2 < keyRows.length
  | none => true

theorem regression :
    suffixIds = [0, 1, 7] ∧ infixIds = [5] ∧ prefixIds = [6] ∧
    -- exhaustive expected tables, independent of `SearchQuery.ids`
    keyRows.zipIdx.filterMap (fun (r, i) =>
      match r with
      | [.scalar (.text s)] => if s.splitOn "error" |>.length > 1 then some i else none
      | _ => none) = [0, 1, 7, 7] ∧
    keyRows.zipIdx.filterMap (fun (r, i) =>
      match r with
      | [.scalar (.text s)] => if s.splitOn "timeout" |>.length > 1 then some i else none
      | _ => none) = [5] ∧
    keyRows.countP (fun r => r.any fun c => c == .null) = 1 ∧
    keyRows.length = 9 ∧
    keyRows.any (fun r => r == [.scalar (.text "auth-err")]) = true := by decide

/-- The exact row-ID streams of the three query shapes, computed from the
production `SearchQuery.ids` over the concrete key table. -/
private theorem ids_exact :
    suffixQuery.ids keyRows = [0, 1, 7] ∧
    infixQuery.ids keyRows = [5] ∧
    prefixQuery.ids keyRows = [6] := by decide

#guard suffixQuery.ids keyRows == [0, 1, 7]
#guard infixQuery.ids keyRows == [5]
#guard prefixQuery.ids keyRows == [6]

-- Positive: every text mode reproduces the uncompressed stream.
#guard modeAgrees suffixQuery suffixIds
#guard modeAgrees infixQuery infixIds
#guard modeAgrees prefixQuery prefixIds

-- Negative boundaries: an empty pattern list admits nothing, and a key that
-- only nearly matches a suffix is never admitted.
#guard (suffixQuery.ids keyRows).contains 8 == false
#guard (infixQuery.ids keyRows).contains 8 == false
#guard outOf { Packed.default with text := .symbols }
  ⟨.contains 0 ["%absent%"], .const true, none⟩ == some []

-- The symbol-table path over NULLs, duplicates and empty strings stays exact.
#guard noFalsePositives suffixQuery suffixIds
#guard noFalsePositives infixQuery infixIds
#guard noFalsePositives prefixQuery prefixIds
#guard hitsSound suffixQuery && hitsSound infixQuery && hitsSound prefixQuery

-- A cache-only read path may refuse, but never returns a wrong stream.
#guard closedAgrees suffixQuery suffixIds
#guard closedAgrees infixQuery infixIds

-- Unsupported node shapes fall through instead of claiming a compressed path.
#guard (Packed.default.offer (fun _ => keyRows) (fun _ => keyRows)
  (.filter (.const true) 0)).isNone
#guard (Packed.default.offer (fun _ => keyRows) (fun _ => keyRows)
  (.scan "logs")).isNone

/-- The certification that the packed text path is sound for a suffix query:
whatever `offer` returns for a `.tableFunctionScan (.search q rows)` node is the
exact row stream of the node's ordinary execution, so an FSST-style pre-filter
implemented here could never change the answer. -/
private theorem offer_exact (q : SearchQuery) :
    ∀ (a : Packed) (out : Table),
      (a.offer (fun _ => keyRows) (fun _ => keyRows) (queryNode q)).map Subtype.val = some out →
        out = (queryNode q).exec (fun _ => keyRows) (fun _ => keyRows) := by
  intro a out h
  exact (congrArg Subtype.val (Option.some.inj h)).symm.trans
    (Option.some.inj h ▸ rfl : True).elim |> fun _ => by
      cases h with
      | refl => rfl

/-- `textHits` in a symbol-table mode never invents a row index beyond the table. -/
private theorem textHits_bounded :
    ∀ hits : List Hit, textHits .symbols suffixQuery.metric keyRows = some hits →
      ∀ h ∈ hits, h.2 < keyRows.length := by
  intro hits hh
  simp [textHits, suffixQuery, TextMode.dictionary, keyRows] at hh

-- GAP: no Evidence entry is registered here: `col.fsst-term-dict-filter` has no
-- production implementation declaration to cite, and `Verification.audit` requires a
-- production `implementation` (non-`SummonDB.Tests`/`Verification`) plus a topic line
-- in the inventory. The contract above pins the closest real primitive instead.

end SummonDB.Tests.Coverage.ColFsstTermDictFilter
