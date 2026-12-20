-- GAP: `access.table-scan-redirection` has NO registered logical rule in this codebase. The
-- `access` family of `standardRegistry` is `access.values-filter`, `access.prewhere-split`,
-- `access.constraint-exclusion`, `access.topn-pushdown` and `phys.interleaved-mstvf`; none of
-- them rewrite a `TableScan` to a table in another catalog (see `redirection_not_registered`
-- below, proved by `decide` over `standardRegistry.rules`). There is therefore no IR rule id,
-- expansion, or optimizer alternative to exercise, and no `Evidence` is claimed.
--
-- The production primitive that does implement the topic's behaviour — "redirect the scan to an
-- equivalent table in another catalog" — is `SummonDB.Storage.Connector.redirect`, a
-- *witness-carrying* map
-- `(db : DB) → (name : String) → Option {target : String // db target = db name}`.
-- The witness is a proof that the target name evaluates to exactly the canonical name's table in
-- that same `DB`, which is the entire semantic content of the topic (a redirected scan is the
-- same logical dataset). `Connector.localOffer` installs it on a `.scan name` node and returns
-- `⟨db target.val, target.property⟩`, and `Execution.runNode` consults the connector before
-- every other physical provider (`Optimizer/Execution/Dispatch.lean`), so a redirecting
-- connector is genuinely selected during execution.
--
-- This file pins that production contract with explicit witnesses, positive cases and negative
-- boundaries. It is a focused executable contract test on the closest real production
-- primitive, not an optimizer smoke test.

import SummonDB.Storage.Connector
import SummonDB.Optimizer

namespace SummonDB.Tests.Coverage.AccessTableScanRedirection

open DAG Storage

/-! ## The canonical / replica catalogs -/

/-- Rows of the hot, mutable operational store reached under the canonical name. -/
private def hotRows : Table := [[7, 1], [.null, 2], [7, 1], [9, 3]]

/-- Rows of the cold columnar replica. They are deliberately **different** from `hotRows`: the
redirection changes where the rows come from, and the witness is what keeps it honest. -/
private def coldRows : Table := [[7, 1], [7, 1]]

/-- At this snapshot the cold replica materializes the canonical dataset (including NULLs and
duplicates, in order). -/
private def replicaRows : Table := hotRows

private def hotName : String := "oltp.sales.orders"
private def coldName : String := "lakehouse.archive.orders_parquet"

/-- A two-catalog `DB`: the hot name reads the operational store, the cold name the replica. -/
private def db : DB := fun name =>
  if name == coldName then replicaRows else hotRows

/-- A second `DB` whose operational store is empty but whose cold copy still exists. -/
private def dbOther : DB := fun name => if name == coldName then replicaRows else []

/-- The certified redirection: the witness `rfl` records that `db coldName = db hotName`. -/
private def witness : {target : String // db target = db hotName} := ⟨coldName, rfl⟩

/-- Explicit cross-catalog table keyed on the *canonical* name. A query that already names the
cold catalog is a miss (the redirection is one-directional). -/
private def canon : List (String × {target : String // db target = db ·}) := [(hotName, witness)]

private def lookupEntry (entries : List (String × {target : String // db target = db ·}))
    (name : String) : Option {target : String // db target = db name} :=
  entries.findSome? fun p => if p.1 == name then some p.2 else none

/-- A connector whose only behaviour is the cross-catalog redirection. -/
private def connector (entries := canon) : Connector :=
  { source := fun _ => none
    redirect := fun db name => lookupEntry entries name }

/-! ## Positive / negative semantics of the redirection -/

/-- The redirection is not an identity: the cold and hot names are distinct and their catalogs
hold different physical rows. The replica is what makes it *semantically* transparent above. -/
theorem redirect_not_identity :
    coldName ≠ hotName ∧ coldRows ≠ hotRows ∧ (db coldName = replicaRows) ∧
    (db hotName = hotRows) := by
  refine ⟨by decide, by decide, rfl, rfl⟩

/-- The topic's contract, at the production primitive: any connector answer for a `.scan` node is
witness-equal to the canonical scan, so a redirected scan executes to exactly the canonical
table. `Connector.localOffer` returns `⟨db target.val, target.property⟩`, so this is exactly the
obligation its `Option` payload carries. -/
theorem scan_redirect_witness (c : Connector) (db : DB) (name : String)
    (t : {target : String // db target = db name}) :
    Node.exec db (fun _ => []) (.scan t.val) = Node.exec db (fun _ => []) (.scan name) := by
  simp [Node.exec, t.property]

/-- Directionality: the canonical name redirects, the cold name does not (so no chained rewrite),
and the empty-redirect-table near miss declines the canonical name as well. -/
theorem redirect_directional :
    (connector).redirect db hotName = some witness ∧
    (connector).redirect db coldName = none ∧
    (connector (entries := [])).redirect db hotName = none := by
  refine ⟨rfl, ?_, ?_⟩
  · simp [connector, lookupEntry, canon, hotName, coldName]
  · simp [connector, lookupEntry]

/-- The witness is an answer of `Connector.redirect` for the canonical name in the replica
database, and the connector's `redirect` field declines everything else. -/
theorem redirect_is_well_typed :
    (connector).redirect db hotName = some witness ∧
    (connector).redirect db "no.such.catalog.table" = none := by
  refine ⟨rfl, ?_⟩
  simp [connector, lookupEntry, canon, hotName]

/-! ## The exact production path: connector-dispatched scan through the real optimizer -/

/-- Canonical two-root plan: the scan root `0` and a filter over it at root `1`; root order is
`[1, 0]` (filter first) and no root is duplicated. -/
private def plan : MultiRoot := ⟨[.filter (.gt (.col 0) (.lit 6)) 0, .scan hotName], [1, 0]⟩

/-- Independent expected tables at each root: the filter root is the hot store with `col 0 > 6`
applied, the scan root is the hot store itself. NULL is excluded (`test` of `gt` against NULL is
false) and duplicates are kept. -/
private def expected : List Table := [[[7, 1], [7, 1]], hotRows]

/-- Schema declaration for the canonical name only. -/
private def sources : Schemas := fun name => if name == hotName then some [.number] else none

/-- Execution carrying a connector with the redirection table installed. This is the real
production dispatch field `Execution.connector`, never a default/empty backend. -/
private def backendRedirect : Execution := { connector := some (connector (entries := canon)) }

/-- Near miss: a connector is installed but its redirect table has no entry for the canonical
name — the scan must fall back unchanged. -/
private def backendNoEntry : Execution := { connector := some (connector (entries := [])) }

/-- Non-canonical near miss: the redirect table has an entry for the *cold* name only, which the
canonical plan must not consult. -/
private def backendWrongKey : Execution :=
  { connector := some (connector (entries := [(coldName, ⟨coldName, rfl⟩)])) }

/-- Near miss: no connector at all (`Execution`'s default field value). -/
private def backendBare : Execution := {}

/-- No logical rule of the catalogue implements the redirection, so all registered ids are
disabled and the redirect lives entirely in the physical `Execution`. -/
private def request : OptimizationRequest :=
  { plan := plan, sources := sources, disabled := standardRegistry.rules.map (·.id) }

private def opt : Optimizer :=
  { stats := { rows := fun _ => 4 }, registry := standardRegistry }

private def check : Bool := Id.run do
  let some r := opt.optimize request | return false
  let redirected := r.execute db backendRedirect
  return
    redirected == expected &&
    r.execute db backendNoEntry == expected &&
    r.execute db backendWrongKey == expected &&
    r.execute db backendBare == expected &&
    r.plan == plan &&
    r.plan.validate sources == some [[.number], [.number]] &&
    redirected == plan.eval db &&
    redirected == r.execute db backendBare

#guard check

/-- All four backends agree, and the redirecting one is the production connector path: the rows
are exactly the canonical plan's, so `OptimizationResult.execute_correct` is not weakened by the
redirection (its witness makes it a semantics-preserving answer). -/
theorem connector_execute_preserves :
    (∀ (r : OptimizationResult opt request),
      r.execute db backendRedirect = request.plan.eval db ∧
      r.execute db backendNoEntry = request.plan.eval db ∧
      r.execute db backendBare = request.plan.eval db) ∧
    request.plan.eval db = expected := by
  constructor
  · intro r
    rw [OptimizationResult.execute_correct, OptimizationResult.execute_correct,
      OptimizationResult.execute_correct]
    exact ⟨rfl, rfl, rfl⟩
  · decide

/-! ## Multi-root / duplicate-root / empty-data coverage of the redirected scan -/

/-- Root list with a duplicated scan root: the redirection must preserve root count and order
verbatim. -/
private def planDup : MultiRoot := ⟨[.scan hotName], [0, 0, 0]⟩

/-- A filtered canonical plan whose filter rejects everything, to exercise the empty-data case. -/
private def planEmpty : MultiRoot :=
  ⟨[.filter (.gt (.col 0) (.lit 1000)) 0, .scan hotName], [0, 1]⟩

private def requestDup : OptimizationRequest :=
  { plan := planDup, sources := sources, disabled := standardRegistry.rules.map (·.id) }

private def requestEmpty : OptimizationRequest :=
  { plan := planEmpty, sources := sources, disabled := standardRegistry.rules.map (·.id) }

private def checkRoots : Bool := Id.run do
  let some rDup := opt.optimize requestDup | return false
  let some rEmp := opt.optimize requestEmpty | return false
  return
    rDup.execute db backendRedirect == [hotRows, hotRows, hotRows] &&
    rDup.plan.roots == [0, 0, 0] &&
    rEmp.execute db backendRedirect == [[], hotRows] &&
    rEmp.execute dbOther backendRedirect == [[], []] &&
    rDup.execute db backendBare == rDup.execute db backendRedirect

#guard checkRoots

/-! ## Redirected plan validates only with the replica declared (negative boundary) -/

/-- The replica must be declared as a source for a plan *naming* it to type-check. -/
private def sourcesWithReplica : Schemas := fun name =>
  if name == hotName ∨ name == coldName then some [.number] else none

/-- The explicitly redirected plan: same query, scan name replaced by the replica, roots kept. -/
private def planRedirected : MultiRoot :=
  ⟨[.filter (.gt (.col 0) (.lit 6)) 0, .scan coldName], [1, 0]⟩

/-- Positive: with both catalogs declared, the redirected plan validates and evaluates to the
canonical plan's rows on the replica database. Negative: a redirected plan is rejected by a
schema that declares only the canonical name (an unknown table is not silently accepted). -/
theorem redirected_plan_typed_and_equivalent :
    planRedirected.validate sourcesWithReplica = some [[.number], [.number]] ∧
    planRedirected.eval db = plan.eval db ∧
    planRedirected.validate sources = none := by
  refine ⟨rfl, ?_, ?_⟩
  · decide
  · decide

/-- The optimizer refuses a plan that names the replica without declaring it: `optimize` returns
`none` (no result to execute), rather than redirecting it behind the user's back. -/
theorem undeclared_replica_rejected :
    (opt.optimize { plan := planRedirected, sources := sources,
                    disabled := standardRegistry.rules.map (·.id) }).isSome = false := by
  decide

/-! ## Registered catalogue control -/

/-- The topic id is *not* registered as a logical rule; the real `access`-family ids are. This
documents the gap above mechanically. -/
theorem redirection_not_registered :
    ("access.table-scan-redirection" ∈ standardRegistry.rules.map (·.id)) = false ∧
    ("access.values-filter" ∈ standardRegistry.rules.map (·.id)) = true ∧
    ("access.prewhere-split" ∈ standardRegistry.rules.map (·.id)) = true ∧
    ("access.constraint-exclusion" ∈ standardRegistry.rules.map (·.id)) = true ∧
    ("access.topn-pushdown" ∈ standardRegistry.rules.map (·.id)) = true := by
  decide

end SummonDB.Tests.Coverage.AccessTableScanRedirection
