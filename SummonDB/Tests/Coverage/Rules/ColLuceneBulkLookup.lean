import SummonDB.Optimizer
import SummonDB.Storage.AdvancedJoin
import SummonDB.Verification.Coverage

/-!
# `col.lucene-bulk-lookup` — Direct Terms-Dictionary Bulk Keyword Lookup Join

-- GAP: the topic `col.lucene-bulk-lookup` has **no registered rewrite rule** in
-- `SummonDB.DAG.standardRules` (nor in `storageFamily`, `streamFamily` or any other
-- family of the standard schedule), so no `Evidence` entry is emitted for it. The
-- production primitive that implements the topic's actual behaviour — "for each input
-- batch, deduplicate the probe keys, then resolve each distinct key against an existing
-- index in one bulk pass over the terms dictionary and fetch the payload rows in bulk"
-- — is `SummonDB.Storage.AdvancedJoin.Lookup.terms`
-- (`SummonDB/Storage/AdvancedJoin.lean:213`). It is a *physical execution fast path*,
-- not a logical rewrite, so this file is a focused executable contract test on that
-- real primitive: a lexical-dictionary lookup join whose accepted key domain is the
-- closed type `Cell.scalar (.text "")`, whose postings come from an index directory with
-- duplicate keys, and whose unmatched, non-text and `NULL` probes must not produce rows.
-/

open SummonDB DAG Storage.AdvancedIndex Storage.AdvancedJoin

namespace SummonDB.Tests.Coverage.ColLuceneBulkLookup

/-! ## The production primitive and its closed key domain -/

/-- `Lookup.terms` accepts exactly the text-scalar keys: the probe list is filtered by
`match k with | .scalar (.text _) => some .. | _ => none`. -/
def acceptedKey (k : Cell) : Bool :=
  match k with
  | .scalar (.text _) => true
  | _ => false

theorem acceptedKey_iff_scalar_text (k : Cell) :
    acceptedKey k = true ↔ ∃ s : String, k = .scalar (.text s) := by
  cases k with
  | scalar a =>
    cases a with
    | text s => simp [acceptedKey]
    | _ => simp [acceptedKey]
  | array _ => simp [acceptedKey]
  | record _ => simp [acceptedKey]
  | map _ => simp [acceptedKey]

/-! ## Index directory: a single-column equality lookup on the `users` reference table -/

/-- Reference `users` table (`user_id` in column `0`, `tier` in column `1`).
Keys repeat and a `NULL` key is present, as a terms dictionary must tolerate. -/
def usersRows : Table :=
  [ [.scalar (.text "amy"), .scalar (.num 1)]
  , [.scalar (.text "bo"), .scalar (.num 2)]
  , [.scalar (.text "amy"), .scalar (.num 3)]
  , [.null, .scalar (.num 4)]
  , [.scalar (.text "cy"), .scalar (.num 5)] ]

/-- The index directory: term dictionary (`keys`/`offsets`) plus posting lists (`hits`). -/
def users : Directory := Directory.build 0 usersRows

/-- Streaming `events` batch: duplicated probe keys, a `NULL` key, a numeric key and an
unmatched text key. `e.user_id` is column `0`; the batch also carries `e.event_id` in
column `1`. -/
def eventsRows : Table :=
  [ [.scalar (.text "bo"), .scalar (.num 100)]
  , [.scalar (.text "amy"), .scalar (.num 101)]
  , [.scalar (.text "zed"), .scalar (.num 102)]
  , [.null, .scalar (.num 103)]
  , [.scalar (.num 7), .scalar (.num 104)]
  , [.scalar (.text "amy"), .scalar (.num 105)] ]

/-- The predicate of the bulk terms-dictionary lookup: batch column `0` (`e.user_id`)
against reference column `0` (`u.user_id`), which is column `width + directory.col`
in the concatenated output row. -/
def termsPred : Pred := .eq (.col 0) (.col 2)

/-- The verified production lookup, bundled with its own exactness proof. -/
def lookup : Option Lookup := Lookup.terms 0 2 eventsRows users

/-- Expected result, spelled out independently of the implementation: only the text-keyed
probes match, and every matching reference row (including both `"amy"` rows) is emitted
in probe order then posting order. The unmatched `"zed"`, the `NULL` probe and the numeric
probe contribute nothing, and no outer row is null-padded. -/
def expected : Table :=
  [ [.scalar (.text "bo"), .scalar (.num 100), .scalar (.text "bo"), .scalar (.num 2)]
  , [.scalar (.text "amy"), .scalar (.num 101), .scalar (.text "amy"), .scalar (.num 1)]
  , [.scalar (.text "amy"), .scalar (.num 101), .scalar (.text "amy"), .scalar (.num 3)]
  , [.scalar (.text "amy"), .scalar (.num 105), .scalar (.text "amy"), .scalar (.num 1)]
  , [.scalar (.text "amy"), .scalar (.num 105), .scalar (.text "amy"), .scalar (.num 3)] ]

/-- The plan the topic describes: a `LEFT JOIN` of the streaming batch against the
indexed reference table on a single-column equality. -/
def plan : MultiRoot := ⟨[.join (.left 2) termsPred 0 1, .scan "events", .scan "users"], [0]⟩

/-! ## Exactness of the production lookup (bulk dictionary probe) -/

theorem terms_lookup_exact :
    lookup = some ⟨eventsRows, usersRows, .inner, termsPred, none, expected, by decide⟩ := by
  decide

/-- The lookup agrees with the reference relational join on the same predicate: the bulk
dictionary probe is not merely self-consistent, it equals `joinRows`. -/
theorem terms_lookup_eq_join :
    joinRows .inner termsPred eventsRows usersRows = expected := by
  decide

/-! ## Bulk-key behaviour: deduplication, NULLs, empty data -/

/-- A probe list with a duplicated key resolves to the same rows as the one-row-per-key
form: the terms dictionary deduplicates the probe keys before seeking. -/
theorem terms_lookup_dedup_probe :
    Lookup.terms 0 2
      [ [.scalar (.text "amy"), .scalar (.num 1)]
      , [.scalar (.text "amy"), .scalar (.num 2)] ]
      (Directory.build 0 usersRows) =
    Lookup.terms 0 2
      [[.scalar (.text "amy"), .scalar (.num 1)]]
      (Directory.build 0 usersRows) ∧
    (Lookup.terms 0 2
      [ [.scalar (.text "amy"), .scalar (.num 1)]
      , [.scalar (.text "amy"), .scalar (.num 2)] ]
      (Directory.build 0 usersRows)).isSome := by
  decide

/-- An empty batch has nothing to look up and yields no rows. -/
theorem terms_lookup_empty_batch :
    (Lookup.terms 0 2 [] users).map (fun l => l.result) = some [] := by
  decide

/-- A batch whose only probes are unaccepted keys (`NULL`, number) still succeeds and
yields no rows: the lookup does not fail and does not emit outer null-padding. -/
theorem terms_lookup_no_accepted_keys :
    (Lookup.terms 0 2
      [ [.null, .scalar (.num 1)]
      , [.scalar (.num 7), .scalar (.num 2)] ] users).map (fun l => l.result) = some [] ∧
    (acceptedKey (.null) = false ∧ acceptedKey (.scalar (.num 7)) = false) := by
  decide

/-- An empty reference table: the dictionary has no terms, so every probe misses. -/
theorem terms_lookup_empty_reference :
    (Lookup.terms 0 2 eventsRows (Directory.build 0 [])).map (fun l => l.result) = some [] := by
  decide

/-! ## The stored lookup contract (kind, predicate, fetch) -/

/-- The lookup stores the inner-join single-column equality predicate, with no fetch cap. -/
theorem terms_lookup_stores_contract :
    (Lookup.terms 0 2 eventsRows users).map (fun l => l.condition) =
      some (.eq (.col 0) (.col 2)) ∧
    (Lookup.terms 0 2 eventsRows users).map (fun l => l.kind) = some .inner ∧
    (Lookup.terms 0 2 eventsRows users).map (fun l => l.fetch) = some none := by
  decide

/-- `Lookup.serve` only answers for the exact contract it was built for: it serves the
stored inner lookup on the same inputs, but refuses the `LEFT JOIN` kind the topic
mentions (a `LEFT JOIN` needs outer null-padding, which the terms-dictionary bulk probe
primitive deliberately does not produce), and refuses a different reference table. -/
theorem terms_lookup_serves_only_stored_contract :
    (match lookup with
     | some l => (l.serve .inner termsPred none eventsRows usersRows).isSome
     | none => false) = true ∧
    (match lookup with
     | some l => (l.serve (.left 2) termsPred none eventsRows usersRows).isNone
     | none => false) = true ∧
    (match lookup with
     | some l => (l.serve .inner termsPred none eventsRows users).isNone
     | none => false) = true := by
  decide

/-! ## Integration with the real optimizer (no rule claims this topic) -/

def sources : Schemas := fun _ => some [.text, .number]

def db : DB := fun name =>
  if name == "events" then eventsRows else usersRows

private def request (strategy : Strategy) (disabled : List String) : OptimizationRequest :=
  { plan, sources, strategy, disabled }

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 } }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
/-- No registered rule in the standard schedule claims `col.lucene-bulk-lookup`. -/
theorem no_registered_rule :
    (standardRegistry.rules.map (·.id)).contains "col.lucene-bulk-lookup" = false := by
  decide

/-- The optimizer leaves the plan unchanged for exact, bounded-1, hep-1 and disabled
strategies, and its execution agrees with the baseline plan and schema. -/
private def check (strategy : Strategy) (disabled : List String) : Bool := Id.run do
  let some r := opt.optimize (request strategy disabled) | return false
  return r.plan == plan && r.execute db == plan.eval db &&
    (r.plan.validate sources).isSome &&
    r.cost == opt.objective plan

#guard check .exact []
#guard check (.bounded 1) []
#guard check (.hep 1) []
#guard check .exact ["storage.prewhere-order", "storage.calc-prewhere-order"]

#guard acceptedKey (.scalar (.text "amy"))
#guard !acceptedKey (.null)
#guard lookup.map (fun l => l.result) == some expected
#guard (Lookup.terms 0 2 [] users).map (fun l => l.result) == some []
#guard (Lookup.terms 0 2 eventsRows (Directory.build 0 [])).map (fun l => l.result) == some []

end SummonDB.Tests.Coverage.ColLuceneBulkLookup
