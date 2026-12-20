import SummonDB.Optimizer
import SummonDB.Physical.Join.Adaptive
import SummonDB.Physical.Join.Kinds
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.PhysRightSemiJoin
open SummonDB SummonDB.DAG SummonDB.Physical

/-!
# Right Semi Join (hash the outer side, probe with the inner side)

`phys.right-semi-join`. There is no rewrite-rule registration for this topic: it is a
physical operator choice. The production implementation is

* `Physical.Adaptive.rightSemi` — builds the hash index on the **outer** (left) table
  `l.eraseDups`, scans the large inner (right) side `r`, collects the matched outer rows into
  a deduplicated mark table, and finally filters `l` by membership in that mark table, so each
  matching `l` row is emitted **at most once** even when `r` holds duplicate matches;
* `Physical.Adaptive.offer` — decides at runtime whether the right semi join is used:
  `l.length < r.length && l.length ≤ cfg.broadcastLimit` (small outer, huge inner); otherwise
  the standard left hash semi join `indexedEquiSemiJoin` is used, which must return the same
  rows.

`EquiIndex.domainFilter` (`execEquiJoin` `.indexLookup` case for `.semi`) is the logical-side
analogue for a small outer side; this file pins the adaptive physical path, its fallback,
its boundary conditions and its exact semantics.
-/

/-- Boundary policy under test: the right semi join is chosen only for an outer side of
    at most 3 rows that is strictly smaller than the inner side. -/
private def cfg : Adaptive := { broadcastLimit := 3 }

private def keyEq : Pred := .eq (.col 0) (.col 2)
private def semiGraph : Graph := [.join .semi keyEq 0 1, .scan "l", .scan "r"]
private def semiNode : Node := .join .semi keyEq 0 1

/-! ## Independent expected tables -/

/-- Outer (small) side: two matchable keys plus a NULL key that can never match. -/
private def small : Table := [[1, 10], [2, 20], [.null, 30]]

/-- Inner (huge) side: every key repeated, including two duplicates of key `1` and one NULL key. -/
private def big : Table :=
  [[1, 100], [2, 200], [1, 300], [.null, 400], [2, 500], [2, 600]]

/-- Exactly the outer rows with at least one match: `[1,10]` and `[2,20]`, each once,
    in outer order, carrying the outer row's own values. -/
private def expectedSmall : Table := [[1, 10], [2, 20]]

private def smallDb : DB := fun name => if name == "l" then small else big

/-! ## Semantics of the right semi join -/

-- Positive: the swapped build/probe roles produce the existence semijoin rows.
#guard Adaptive.rightSemi 2 keyEq small big == expectedSmall
-- Positive: the production theorem states it equals the logical semijoin.
#guard Adaptive.rightSemi 2 keyEq small big == joinRows .semi keyEq small big
-- Negative control: it is NOT an inner join (no right-hand columns, duplicates collapsed).
#guard Adaptive.rightSemi 2 keyEq small big != joinRows .inner keyEq small big
-- Duplicate right matches for key 1 (twice) and key 2 (three times) emit each outer row once.
#guard (Adaptive.rightSemi 2 keyEq small big).length == 2
#guard (Adaptive.rightSemi 2 keyEq small big).eraseDups == Adaptive.rightSemi 2 keyEq small big
-- Empty data: no matches, and an empty outer side, are both empty results.
#guard Adaptive.rightSemi 2 keyEq small [] == []
#guard Adaptive.rightSemi 2 keyEq [] big == []
-- Negative: NULL outer keys can never match, even with duplicate NULL inner keys.
#guard Adaptive.rightSemi 2 keyEq [[.null, 30]] big == []

/-! ## Adaptive decision: small outer side selects the right semi join -/

-- Positive: `offer` returns exactly the right-semi-join result for a small outer side.
private def getOf (d : DB) : Nat → Table
  | 0 => d "l"
  | _ => d "r"

private def offered (c : Adaptive) (d : DB) (n : Node) : Option Table :=
  (Adaptive.offer c d (getOf d) n).map Subtype.val

#guard offered cfg smallDb semiNode == some expectedSmall
#guard offered cfg smallDb semiNode == some (semiNode.exec smallDb (getOf smallDb))
#guard semiNode.exec smallDb (getOf smallDb) == expectedSmall

-- Negative controls: the mirrored small inner side is not reached through the right semi
-- join path, and non-semi-ish nodes are never offered this plan.
#guard offered cfg smallDb (.join .semi keyEq 1 0) != some expectedSmall
#guard offered cfg smallDb (.join .semi keyEq 1 0) == some (joinRows .semi keyEq big small)
#guard offered cfg smallDb (.join .anti keyEq 0 1) == none
#guard offered cfg smallDb (.filter (.gt (.col 0) (.lit 0)) 0) == none

-- Boundary: exactly `broadcastLimit` outer rows against a strictly larger inner side still
-- takes the right semi join; the unmatched outer row is dropped.
private def edgeLeft : Table := [[1, 10], [2, 20], [3, 30]]
private def edgeRight : Table := [[1, 1], [2, 2], [2, 3], [4, 4], [4, 5], [4, 6], [5, 7]]
private def edgeDb : DB := fun name => if name == "l" then edgeLeft else edgeRight

#guard offered cfg edgeDb semiNode == some [[1, 10], [2, 20]]
#guard Adaptive.rightSemi 2 keyEq edgeLeft edgeRight == [[1, 10], [2, 20]]
-- Boundary/negative: a 3-row outer side beyond `broadcastLimit` no longer takes the adaptive
-- right semi join; it falls back to the left hash semi join with identical rows.
#guard (Adaptive.offer { broadcastLimit := 2 } edgeDb (getOf edgeDb) semiNode).isSome == true
#guard (Adaptive.offer { broadcastLimit := 0 } edgeDb (getOf edgeDb)
    semiNode).map Subtype.val == some (joinRows .semi keyEq edgeLeft edgeRight)

-- Boundary: equal-length inner/outer sides do not trigger the right semi join (strict `<`),
-- and a shorter inner side falls back to the standard left hash semi join (build on right).
private def fallbackLeft : Table := [[1, 10], [2, 20], [2, 21], [3, 30]]
private def fallbackRight : Table := [[1, 100], [2, 200]]
private def fallbackDb : DB := fun name => if name == "l" then fallbackLeft else fallbackRight
private def equalLeft : Table := [[1, 10], [2, 20]]
private def equalRight : Table := [[2, 200], [1, 100]]
private def equalDb : DB := fun name => if name == "l" then equalLeft else equalRight

#guard offered cfg fallbackDb semiNode == some [[1, 10], [2, 20], [2, 21]]
#guard offered cfg fallbackDb semiNode ==
  some (indexedEquiSemiJoin (extractEquiSpec 2 keyEq) fallbackLeft fallbackRight)
#guard offered cfg fallbackDb semiNode == some (joinRows .semi keyEq fallbackLeft fallbackRight)
#guard offered cfg equalDb semiNode == some (joinRows .semi keyEq equalLeft equalRight)

-- Negative: a semi join predicate without an eligible equality key is never offered a plan.
private def probeLeft : Table := [[1, 10], [2, 20]]
private def probeRight : Table := [[1, 1], [2, 2], [3, 3], [4, 4], [5, 5]]

#guard offered cfg (fun name => if name == "l" then probeLeft else probeRight)
    (.join .semi (.gt (.col 0) (.col 2)) 0 1) == none
#guard offered cfg smallDb (.join .semi (.or keyEq (.gt (.col 0) (.lit 5))) 0 1) == none

/-! ## Logical/physical cross-check over the same inputs -/

-- The shipped left hash semi join and a supplied matching index agree with the right semi join.
private def buildIdx : EquiIndex := EquiIndex.build [0] big

#guard indexedEquiSemiJoin (extractEquiSpec 2 keyEq) small big == expectedSmall
#guard buildIdx.probeSemi (extractEquiSpec 2 keyEq) small == expectedSmall
#guard execEquiJoin .semi (.hashIndex (extractEquiSpec 2 keyEq)) none keyEq small big ==
  expectedSmall
#guard execEquiJoin .semi (.indexLookup (extractEquiSpec 2 keyEq)) (some buildIdx) keyEq
    small (big.eraseDups) == expectedSmall

/-- Independent expected table for the logical semijoin over the same inputs. -/
theorem logical_semi : joinRows .semi keyEq small big = expectedSmall := by decide

/-- Soundness of the right semi join: swapping build and probe roles preserves left-semi-join
    semantics for any outer table of the assumed width. -/
theorem sound (l r : Table) (hw : ∀ a ∈ l, a.length = 2) :
    Adaptive.rightSemi 2 keyEq l r = joinRows .semi keyEq l r :=
  Adaptive.rightSemi_eq 2 keyEq l r hw

/-- Independent regression on the shipped operator and the shipped adaptive decision. -/
theorem regression :
    Adaptive.rightSemi 2 keyEq small big = expectedSmall ∧
    Adaptive.rightSemi 2 keyEq small big ≠ joinRows .inner keyEq small big ∧
    (Adaptive.rightSemi 2 keyEq small big).length = small.length - 1 := by
  have h := Adaptive.rightSemi_eq 2 keyEq small big (by decide)
  rw [h]
  decide

private def opt : Optimizer :=
  { stats := { rows := fun _ => 6, selectivity := fun _ => 1000 },
    registry := (Registry.create []).get (by decide) }

private def checkE2E (strategy : Strategy) : Bool := Id.run do
  let plan : MultiRoot := ⟨semiGraph, [0, 1, 0]⟩
  let sources : Schemas := fun _ => some [.number, .number]
  let req : OptimizationRequest := { plan, sources, strategy }
  let some r := opt.optimize req | return false
  return r.execute smallDb { adaptive := some cfg } == [expectedSmall, small, expectedSmall] &&
    r.plan.validate sources == plan.validate sources &&
    r.cost <= opt.objective plan

#guard checkE2E .exact
#guard checkE2E (.bounded 1)
#guard checkE2E (.hep 1)

def evidence : Verification.Evidence :=
  ⟨"phys.right-semi-join", ``Adaptive.offer, ``sound, ``Optimizer.optimize, ``regression,
   "Adaptive right semi join builds on the small outer side and probes the inner side, " ++
   "emitting each matching outer row once end-to-end through Optimizer.optimize and execute"⟩

run_cmd do
  if let .error msg := Verification.audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.PhysRightSemiJoin
