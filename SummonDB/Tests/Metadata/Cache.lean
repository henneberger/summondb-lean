import SummonDB.Metadata.Cache.Plan

namespace SummonDB.Tests.Metadata.Cache
open DAG

private def sources : Schemas := fun name => if name = "input" then some [.number] else none
private def tailGraph : Graph := [.filter (.const true) 0, .values [.number] [[1],[2]]]
private def base : MultiRoot := ⟨.union true 0 0 :: tailGraph, [0, 1, 0]⟩
private def cached := Analysis.build sources base
private def edit : MultiRoot := ⟨.project [] 0 :: .tableSpool 0 :: tailGraph, [0, 2, 0]⟩
private def reroot : MultiRoot := ⟨base.graph, [2, 0, 2, 1]⟩
private def replaced : MultiRoot := ⟨[.filter (.const true) 0, .scan "input"], [0]⟩

#guard cached.validate == some [[.number], [.number], [.number]]
#guard (cached.lookup 2).2.1 == .exact 2
#guard (cached.lookup 2).2.2.1 == some 1
#guard cached.nodupAt 2
#guard Transfer.sharedLength base.graph edit.graph == 2
#guard Transfer.sharedLength base.graph reroot.graph == 3
#guard Transfer.sharedLength base.graph replaced.graph == 0
#guard (cached.refresh reroot).entries == cached.entries
#guard (cached.refresh edit).entries.drop 2 == cached.entries.drop 1
#guard (cached.refresh edit).validate == some [[], [.number], []]
#guard (cached.refresh replaced).lookup 0 == (Analysis.build sources replaced).lookup 0
#guard (cached.refresh ⟨base.graph, [3]⟩).validate == none
#guard (cached.refresh ⟨.scan "missing" :: tailGraph, [1]⟩).validate == none
#guard (cached.refresh ⟨[.tableSpool 1], []⟩).validate == none
#guard (cached.refresh .empty).validate == some []

example (m u : MultiRoot) (a : Analysis sources m) :
    (a.refresh u).validate = u.validate sources :=
  (a.refresh u).validate_eq

example (m u : MultiRoot) (a : Analysis sources m) (i : Nat) (db : DB) :
    ((a.refresh u).lookup i).2.1.holds (read (tables db u.graph) i) :=
  ((a.refresh u).lookup_sound db i).1

example (xs ys zs : Graph) :
    (ys ++ zs).length - Transfer.sharedLength (xs ++ zs) (ys ++ zs) ≤ ys.length :=
  Transfer.changedLength_le xs ys zs

/-! ## Refresh Agreement: Insertion, Replacement, Compaction, and Single-Leaf Edit -/

-- 1. Insertion (prepending nodes shifts all prior offsets by `xs.length`).
private def insertedPrefix : Graph := [.project [.col 0] 0, .tableSpool 0]
private def insertedPlan : MultiRoot := ⟨insertedPrefix ++ base.graph, [0, 2, 3, 2]⟩

#guard (cached.refresh insertedPlan).lookup (0 + insertedPrefix.length) == cached.lookup 0
#guard (cached.refresh insertedPlan).lookup (1 + insertedPrefix.length) == cached.lookup 1
#guard (cached.refresh insertedPlan).lookup (2 + insertedPrefix.length) == cached.lookup 2
#guard (cached.refreshReuse insertedPlan).entries == (Analysis.build sources insertedPlan).entries
#guard (Analysis.refreshReuseStats base insertedPlan).reusedNodes == base.graph.length
#guard (Analysis.refreshReuseStats base insertedPlan).recomputedNodes == insertedPrefix.length

-- 2. Compaction with dead nodes, repeated roots, and shared descendants.
-- Graph (6 nodes):
--   0: union true 0 1       (refs 1, 2 — live diamond top)
--   1: filter (.gt (.col 0) (.lit 0)) 2  (ref 4 — live left branch)
--   2: project [.col 0] 1   (ref 4 — live right branch, shares node 4!)
--   3: filter (.const false) 0  (ref 4 — DEAD node!)
--   4: values [.number] [[1], [2]] (shared descendant)
--   5: scan "input"         (DEAD leaf!)
private def compactablePlan : MultiRoot :=
  ⟨[.union true 0 1,
    .filter (.gt (.col 0) (.lit 0)) 2,
    .project [.col 0] 1,
    .filter (.const false) 0,
    .values [.number] [[1], [2]],
    .scan "input"], [0, 2, 0]⟩

private def compactableA := Analysis.build sources compactablePlan
private def compactedOpt := compactablePlan.compactChecked

#guard compactedOpt.isSome
#guard match compactedOpt with
  | some c =>
    c.plan.graph.length == 4 &&
    c.plan.roots == [0, 2, 0] &&
    (compactableA.refresh c.plan).entries == (Analysis.build sources c.plan).entries &&
    (compactableA.refreshReuse c.plan).entries == (Analysis.build sources c.plan).entries &&
    (Analysis.refreshReuseStats compactablePlan c.plan).reusedNodes == 4 &&
    (Analysis.refreshReuseStats compactablePlan c.plan).recomputedNodes == 0 &&
    (match c.mapOffset 0, c.mapOffset 2, c.mapOffset 4 with
     | some q0, some q2, some q4 =>
       (compactableA.refresh c.plan).lookup q0 == compactableA.lookup 0 &&
       (compactableA.refresh c.plan).lookup q2 == compactableA.lookup 2 &&
       (compactableA.refresh c.plan).lookup q4 == compactableA.lookup 4
     | _, _, _ => false)
  | none => false

-- 3. Replacement with different length (shifting indices and breaking common suffix).
-- Multi-branch DAG (7 nodes):
--   0: union true 0 2         (refs 1, 3)
--   1: project [.col 0] 0     (ref 2 — branch A)
--   2: filter (.gt (.col 0) (.lit 1)) 3  (ref 6 — branch A over leaf 6)
--   3: project [.col 0] 0     (ref 4 — branch B, unaffected!)
--   4: tableSpool 0           (ref 5 — branch B, unaffected!)
--   5: values [.number] [[10], [20]] (leaf B, unaffected!)
--   6: values [.number] [[1], [2], [3]] (leaf A)
private def multiBranch : MultiRoot :=
  ⟨[.union true 0 2,
    .project [.col 0] 0,
    .filter (.gt (.col 0) (.lit 1)) 3,
    .project [.col 0] 0,
    .tableSpool 0,
    .values [.number] [[10], [20]],
    .values [.number] [[1], [2], [3]]], [0, 3]⟩

-- Replace node 2 (targetId = 4, since 7 - 1 - 2 = 4) with a 2-node replacement (tableSpool + filter),
-- shifting indices above it while leaving branch B (nodes 3, 4, 5) untouched.
private def replaceBranchA : Expansion where
  apply _ n := ⟨[.tableSpool 0, n], 0⟩
  sound _ _ _ := rfl

private def rebuiltB := replaceBranchA.rebuild (some 4) multiBranch.graph
private def replacedPlan : MultiRoot := ⟨rebuiltB.graph, [rebuiltB.translate 0, rebuiltB.translate 3]⟩
private def multiA := Analysis.build sources multiBranch

#guard rebuiltB.graph.length == 8
-- Unaffected branch B nodes (3, 4, 5) keep identical cached entries at translated offsets!
#guard (multiA.refresh replacedPlan).lookup (rebuiltB.translate 3) == multiA.lookup 3
#guard (multiA.refresh replacedPlan).lookup (rebuiltB.translate 4) == multiA.lookup 4
#guard (multiA.refresh replacedPlan).lookup (rebuiltB.translate 5) == multiA.lookup 5
#guard (multiA.refreshReuse replacedPlan).entries == (Analysis.build sources replacedPlan).entries
#guard (Analysis.refreshReuseStats multiBranch replacedPlan).reusedNodes == 5
#guard (Analysis.refreshReuseStats multiBranch replacedPlan).recomputedNodes == 3

-- 4. Measurement: nodes recomputed after ONE leaf edit (leaf A at index 6).
-- Editing leaf A at the bottom of the graph breaks common suffix (`sharedLength = 0`),
-- so suffix-only `Transfer.refresh` recomputes all 7 nodes, whereas `refreshReuse`
-- reuses the entire unaffected branch B (3 nodes) and recomputes only leaf A + its 3 ancestors (4 nodes).
private def leafEditedPlan : MultiRoot :=
  ⟨[.union true 0 2,
    .project [.col 0] 0,
    .filter (.gt (.col 0) (.lit 1)) 3,
    .project [.col 0] 0,
    .tableSpool 0,
    .values [.number] [[10], [20]],
    .values [.number] [[1], [2], [3], [4]]], [0, 3]⟩

#guard Transfer.buildSteps leafEditedPlan.graph == 7
#guard Transfer.sharedLength multiBranch.graph leafEditedPlan.graph == 0
#guard Transfer.refreshSteps multiBranch.graph leafEditedPlan.graph == 7
#guard Analysis.refreshReuseStats multiBranch leafEditedPlan ==
  { totalNodes := 7, reusedNodes := 3, recomputedNodes := 4 }
#guard (multiA.refreshReuse leafEditedPlan).entries == (Analysis.build sources leafEditedPlan).entries
#guard (multiA.refreshReuse leafEditedPlan).lookup 3 == multiA.lookup 3
#guard (multiA.refreshReuse leafEditedPlan).lookup 4 == multiA.lookup 4
#guard (multiA.refreshReuse leafEditedPlan).lookup 5 == multiA.lookup 5
#guard (multiA.refreshReuse leafEditedPlan).cardAt 6 == CardBound.exact 4

/-! ## Cached Schema Soundness (Positive & Negative Control) -/

example (db : DB) (hdb : db.Conforms sources) :
    (read (tables db replaced.graph) 0).Conforms [.number] :=
  (cached.refresh replaced).lookup_schema_sound hdb 0 (by decide)

/-- Negative control: without `DB.Conforms`, a cached schema `some [.number]` does NOT hold
for a malformed database storing text in a numeric column. -/
theorem cached_schema_requires_db_conforms :
    let badDB : DB := fun name => if name = "input" then [[.scalar (.text "oops")]] else []
    (cached.refresh replaced).schemaAt 0 = some [.number] ∧
    ¬ (read (tables badDB replaced.graph) 0).Conforms [.number] := by
  refine ⟨by decide, ?_⟩
  intro h
  have : ((read (tables (fun name => if name = "input" then [[.scalar (.text "oops")]] else [])
      replaced.graph) 0).all (Schema.accepts [.number])) = true := h
  revert this; decide

end SummonDB.Tests.Metadata.Cache
