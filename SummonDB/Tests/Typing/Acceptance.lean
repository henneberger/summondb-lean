import Lean
import SummonDB.Metadata.Schema

namespace SummonDB.Tests.Typing.Acceptance

open SummonDB

/-!
# Semantic Type Preservation Acceptance Suite

Verifies:
1. Public theorem signatures and zero unexpected axioms across the preservation chain.
2. Malformed declared data (negative control showing necessity of `DB.Conforms`).
3. Unreferenced sources (both undeclared DB tables and malformed declared unused tables).
4. Invalid offsets (graph references, root offsets, column bounds, window defaults).
5. Nullable arrays, all-NULL arrays, heterogeneous literal rejection, and map unnesting.
6. Shared-producer diamond DAG with duplicate roots in nontrivial order, NULLs, and duplicates.
7. Empty root lists (`MultiRoot.empty` and nonempty graph with `roots := []`).
8. Empty grouped inputs (global, grouped, and grouping-sets aggregates).
9. Extended operators (`repeatUnion`, `asofJoin`, `matchRows`, `tableModify`).
-/

/-! ## 1. Public theorem signature checks -/

section Signatures

example {db : DB} {sources : Schemas} {g : DAG.Graph} {s : Schema}
    (hdb : db.Conforms sources) (h : DAG.validate sources g = some s) :
    (DAG.eval db g).all s.accepts = true :=
  DAG.validate_sound hdb h

example {db : DB} {sources : Schemas} {m : DAG.MultiRoot} {ss : List Schema}
    (hdb : db.Conforms sources) (h : m.validate sources = some ss) :
    List.Forall₂ Table.Conforms (m.eval db) ss :=
  DAG.MultiRoot.validate_sound hdb h

example {db : DB} {sources : Schemas} (hdb : db.Conforms sources)
    (g : DAG.Graph) (i : Nat) {s : Schema}
    (h : DAG.read (DAG.tabulate (DAG.Node.schema sources) g) i = some s) :
    (DAG.read (DAG.tables db g) i).Conforms s :=
  DAG.schemaProperty_correct hdb g i h

end Signatures

/-! ## 2. Axiom audit for the entire preservation chain -/

#print axioms Cell.type_sound
#print axioms Expr.type_sound
#print axioms project_sound
#print axioms WindowFn.type_sound
#print axioms DAG.Node.schema_sound
#print axioms DAG.schemaProperty_correct
#print axioms DAG.validate_sound
#print axioms DAG.MultiRoot.validate_sound

open Lean in
run_cmd do
  let env ← getEnv
  let targets : List Name := [
    ``SummonDB.Cell.type_sound,
    ``SummonDB.Expr.type_sound,
    ``SummonDB.project_sound,
    ``SummonDB.WindowFn.type_sound,
    ``SummonDB.DAG.Node.schema_sound,
    ``SummonDB.DAG.schemaProperty_correct,
    ``SummonDB.DAG.validate_sound,
    ``SummonDB.DAG.MultiRoot.validate_sound
  ]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for decl in targets do
    let (_, st) := ((CollectAxioms.collect decl).run env).run {}
    for ax in st.axioms do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"

/-! ## 3. Shared fixtures -/

private def baseSources : Schemas
  | "nums" => some [.number, .scalar .text]
  | "empty_src" => some [.number, .scalar .text]
  | "arrs" => some [.array .number]
  | "maps" => some [.map .text .number]
  | "edges" => some [.number, .number]
  | "events" => some [.number, .scalar .text]
  | _ => none

private def goodDB : DB
  | "nums" => [
      [.num 1, .text "a"],
      [.null, .text "a"],
      [.num 1, .text "a"],
      [.num 3, .null]
    ]
  | "empty_src" => []
  | "arrs" => [
      [.array [.null, .num 1, .null, .num 2]],
      [.null],
      [.array []]
    ]
  | "maps" => [
      [.map [(.text "k1", .null), (.null, .num 7)]]
    ]
  | "edges" => [
      [.num 1, .num 2],
      [.num 2, .num 3]
    ]
  | "events" => [
      [.num 10, .text "e1"],
      [.num 20, .text "e2"]
    ]
  -- Unreferenced undeclared table with arbitrary rows does not violate `goodDB.Conforms baseSources`.
  | "undeclared_extra" => [[.text "arbitrary", .array [.bool true]]]
  | _ => []

private theorem goodDB_conforms : goodDB.Conforms baseSources := by
  intro name s hsrc
  by_cases h1 : name = "nums"
  · subst h1; simp only [baseSources, Option.some.injEq] at hsrc; subst hsrc; rfl
  by_cases h2 : name = "empty_src"
  · subst h2; simp only [baseSources, Option.some.injEq] at hsrc; subst hsrc; rfl
  by_cases h3 : name = "arrs"
  · subst h3; simp only [baseSources, Option.some.injEq] at hsrc; subst hsrc; rfl
  by_cases h4 : name = "maps"
  · subst h4; simp only [baseSources, Option.some.injEq] at hsrc; subst hsrc; rfl
  by_cases h5 : name = "edges"
  · subst h5; simp only [baseSources, Option.some.injEq] at hsrc; subst hsrc; rfl
  by_cases h6 : name = "events"
  · subst h6; simp only [baseSources, Option.some.injEq] at hsrc; subst hsrc; rfl
  simp [baseSources, h1, h2, h3, h4, h5, h6] at hsrc

/-! ## 4. Negative control: malformed declared data -/

private def badDB : DB
  | "nums" => [[.text "not_a_number", .text "a"]]
  | s => goodDB s

theorem malformed_declared_data_not_conforms : ¬ badDB.Conforms baseSources := by
  intro h
  have hbad := h "nums" [.number, .scalar .text] rfl
  unfold Table.Conforms at hbad
  revert hbad
  decide

#guard DAG.validate baseSources [.scan "nums"] == some [.number, .scalar .text]
#guard (DAG.eval badDB [.scan "nums"]).all (Schema.accepts [.number, .scalar .text]) == false

/-! ## 5. Unreferenced sources -/

private def sourcesWithUnused : Schemas
  | "unused_bad" => some [.number]
  | s => baseSources s

private def dbWithMalformedUnused : DB
  | "unused_bad" => [[.text "bad"]]
  | s => goodDB s

-- An unreferenced declared source that is malformed still breaks `DB.Conforms`.
theorem malformed_unused_declared_source_rejected :
    ¬ dbWithMalformedUnused.Conforms sourcesWithUnused := by
  intro h
  have hbad := h "unused_bad" [.number] rfl
  unfold Table.Conforms at hbad
  revert hbad
  decide

-- Conversely, an undeclared table in `goodDB` ("undeclared_extra") does not break `goodDB_conforms`.
#guard (DAG.eval goodDB [.scan "nums"]).all (Schema.accepts [.number, .scalar .text]) == true

/-! ## 6. Invalid offsets and rejected cases -/

-- Out-of-bounds node reference in graph
#guard DAG.validate baseSources [.filter (.const true) 3] == none

-- Out-of-bounds root offset in MultiRoot
#guard (DAG.MultiRoot.mk [.scan "nums"] [0, 5]).validate baseSources == none

-- Out-of-bounds column index in projection
#guard DAG.validate baseSources [.project [.col 5] 0, .scan "nums"] == none

-- Invalid lag/lead default value rejected by `WindowFn.type?`
#guard (WindowFn.lag 0 1 (.text "wrong_type")).type? [.number, .scalar .text] [] == none
#guard (WindowFn.lead 5 1 .null).type? [.number, .scalar .text] [] == none

-- Heterogeneous array literal rejected by `Cell.type?` and `DAG.validate`
#guard (Cell.array [.num 1, .text "oops"]).type? == none
#guard DAG.validate baseSources [.project [.lit (.array [.num 1, .text "oops"])] 0, .scan "nums"] == none

-- Negative step=0 series rejected
#guard DAG.validate baseSources [.tableFunctionScan (.series 1 5 0)] == none

/-! ## 7. Nullable arrays and map unnesting -/

#guard (Cell.array [.null, .num 1, .null, .num 2]).type? == some (.array .number)
#guard (Cell.array [.null, .null]).type? == some (.array .null)
#guard (Cell.map [(.text "k1", .null), (.null, .num 7)]).type? == some (.map .text .number)

private def unnestArrGraph : DAG.Graph :=
  [.uncollect 0 true 0, .scan "arrs"]

#guard DAG.validate baseSources unnestArrGraph == some [.scalar .number, .number]
#guard DAG.eval goodDB unnestArrGraph ==
  [[.null, .num 1], [.num 1, .num 2], [.null, .num 3], [.num 2, .num 4]]

theorem unnestArr_sound :
    (DAG.eval goodDB unnestArrGraph).all (Schema.accepts [.scalar .number, .number]) = true :=
  DAG.validate_sound goodDB_conforms (by decide)

private def unnestMapGraph : DAG.Graph :=
  [.uncollect 0 false 0, .scan "maps"]

#guard DAG.validate baseSources unnestMapGraph == some [.scalar .text, .scalar .number]
#guard DAG.eval goodDB unnestMapGraph == [[.text "k1", .null], [.null, .num 7]]

theorem unnestMap_sound :
    (DAG.eval goodDB unnestMapGraph).all (Schema.accepts [.scalar .text, .scalar .number]) = true :=
  DAG.validate_sound goodDB_conforms (by decide)

/-! ## 8. Shared-producer diamond with duplicate roots in nontrivial order -/

-- Graph layout (newest at offset 0):
--   offset 4: scan "nums"                                -> [.number, .scalar .text]
--   offset 3: filter (const true) 0  (refs offset 4)     -> [.number, .scalar .text]
--   offset 2: project [.add (.col 0) (.lit 10), .col 1] 0 (refs offset 3) -> [.number, .scalar .text]
--   offset 1: window (lag col 0 default null, rowNumber) 1 (refs offset 3) -> [.number, .scalar .text, .number, .number]
--   offset 0: project [.col 2, .col 3] 0 (refs offset 1)  -> [.number, .number]
private def diamondGraph : DAG.Graph := [
  .project [.col 2, .col 3] 0,
  .window {
    partitionBy := [1],
    order := [{ col := 0 }],
    functions := [.lag 0 1 .null, .rowNumber]
  } 1,
  .project [.add (.col 0) (.lit 10), .col 1] 0,
  .filter (.const true) 0,
  .scan "nums"
]

-- Duplicate root 2 in nontrivial order [2, 0, 2, 3], sharing producer at offset 3.
private def diamondMultiRoot : DAG.MultiRoot :=
  ⟨diamondGraph, [2, 0, 2, 3]⟩

private def diamondExpectedSchemas : List Schema := [
  [.number, .scalar .text],
  [.number, .number],
  [.number, .scalar .text],
  [.number, .scalar .text]
]

#guard diamondMultiRoot.validate baseSources == some diamondExpectedSchemas
#guard (diamondMultiRoot.eval goodDB).length == 4
#guard (diamondMultiRoot.eval goodDB)[0]? == (diamondMultiRoot.eval goodDB)[2]?

theorem diamondMultiRoot_sound :
    List.Forall₂ Table.Conforms (diamondMultiRoot.eval goodDB) diamondExpectedSchemas :=
  DAG.MultiRoot.validate_sound goodDB_conforms (by decide)

/-! ## 9. Empty root lists -/

#guard DAG.MultiRoot.empty.validate baseSources == some []

theorem empty_multiRoot_sound :
    List.Forall₂ Table.Conforms (DAG.MultiRoot.empty.eval goodDB) [] :=
  DAG.MultiRoot.validate_sound goodDB_conforms rfl

private def noRootsNonemptyGraph : DAG.MultiRoot := ⟨diamondGraph, []⟩

#guard noRootsNonemptyGraph.validate baseSources == some []

theorem noRoots_nonempty_graph_sound :
    List.Forall₂ Table.Conforms (noRootsNonemptyGraph.eval goodDB) [] :=
  DAG.MultiRoot.validate_sound goodDB_conforms (by decide)

/-! ## 10. Empty grouped inputs -/

-- Global aggregate on empty input: 1 row with COUNT = 0, SUM = NULL
private def emptyGlobalAgg : DAG.Graph := [
  .aggregate {
    keys := [],
    calls := [{ fn := .count }, { fn := .sum (.col 0) }]
  } 0,
  .scan "empty_src"
]

#guard DAG.validate baseSources emptyGlobalAgg == some [.number, .number]
#guard DAG.eval goodDB emptyGlobalAgg == [[.num 0, .null]]

theorem emptyGlobalAgg_sound :
    (DAG.eval goodDB emptyGlobalAgg).all (Schema.accepts [.number, .number]) = true :=
  DAG.validate_sound goodDB_conforms (by decide)

-- Grouped aggregate on empty input: 0 rows, still conforms to nonempty schema
private def emptyGroupedAgg : DAG.Graph := [
  .aggregate {
    keys := [.col 1],
    calls := [{ fn := .count }, { fn := .avg (.col 0) }]
  } 0,
  .scan "empty_src"
]

#guard DAG.validate baseSources emptyGroupedAgg == some [.scalar .text, .number, .number]
#guard DAG.eval goodDB emptyGroupedAgg == []

theorem emptyGroupedAgg_sound :
    (DAG.eval goodDB emptyGroupedAgg).all (Schema.accepts [.scalar .text, .number, .number]) = true :=
  DAG.validate_sound goodDB_conforms (by decide)

-- Grouping sets (empty + nonempty) on empty input: emits 1 NULL-key row
private def emptyGroupingSetsAgg : DAG.Graph := [
  .aggregate {
    keys := [.col 1],
    sets := some [[], [0]],
    calls := [{ fn := .count }, { fn := .min (.col 0) }]
  } 0,
  .scan "empty_src"
]

#guard DAG.validate baseSources emptyGroupingSetsAgg == some [.scalar .text, .number, .number]
#guard DAG.eval goodDB emptyGroupingSetsAgg == [[.null, .num 0, .null]]

theorem emptyGroupingSetsAgg_sound :
    (DAG.eval goodDB emptyGroupingSetsAgg).all (Schema.accepts [.scalar .text, .number, .number]) = true :=
  DAG.validate_sound goodDB_conforms (by decide)

/-! ## 11. Extended operators: repeatUnion, asofJoin, matchRows, tableModify -/

private def repeatUnionGraph : DAG.Graph := [
  .repeatUnion {
    all := false,
    limit := 3,
    condition := .eq (.col 1) (.col 2),
    project := [.col 0, .col 3]
  } 0 0,
  .scan "edges"
]

#guard DAG.validate baseSources repeatUnionGraph == some [.number, .number]
#guard DAG.eval goodDB repeatUnionGraph == [[.num 1, .num 2], [.num 2, .num 3], [.num 1, .num 3]]

theorem repeatUnion_sound :
    (DAG.eval goodDB repeatUnionGraph).all (Schema.accepts [.number, .number]) = true :=
  DAG.validate_sound goodDB_conforms (by decide)

private def asofGraph : DAG.Graph := [
  .asofJoin {
    leftTime := 0,
    rightTime := 0,
    condition := .const true,
    rightWidth := some 2
  } 0 1,
  .scan "nums",
  .scan "events"
]

#guard DAG.validate baseSources asofGraph ==
  some [.number, .scalar .text, .number, .scalar .text]

theorem asof_sound :
    (DAG.eval goodDB asofGraph).all
      (Schema.accepts [.number, .scalar .text, .number, .scalar .text]) = true :=
  DAG.validate_sound goodDB_conforms (by decide)

private def matchRowsGraph : DAG.Graph := [
  .matchRows [.const true, .const true] 0,
  .scan "events"
]

#guard DAG.validate baseSources matchRowsGraph ==
  some [.number, .scalar .text, .number, .scalar .text]
#guard DAG.eval goodDB matchRowsGraph ==
  [[.num 10, .text "e1", .num 20, .text "e2"]]

theorem matchRows_sound :
    (DAG.eval goodDB matchRowsGraph).all
      (Schema.accepts [.number, .scalar .text, .number, .scalar .text]) = true :=
  DAG.validate_sound goodDB_conforms (by decide)

private def tableModifyGraph : DAG.Graph := [
  .tableModify "nums" (.update (.const true) [.add (.col 0) (.lit 1), .col 1]) 0,
  .scan "nums"
]

#guard DAG.validate baseSources tableModifyGraph == some [.number, .scalar .text]

theorem tableModify_sound :
    (DAG.eval goodDB tableModifyGraph).all (Schema.accepts [.number, .scalar .text]) = true :=
  DAG.validate_sound goodDB_conforms (by decide)

end SummonDB.Tests.Typing.Acceptance
