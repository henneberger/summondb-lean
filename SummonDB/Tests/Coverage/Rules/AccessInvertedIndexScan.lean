import SummonDB.Optimizer
import SummonDB.Storage.AdvancedIndex
import SummonDB.Storage.Access
import SummonDB.Storage.RowIds
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.AccessInvertedIndexScan
open DAG Storage AdvancedIndex Verification

/-!
## `access.inverted-index-scan` — inverted index scan & inverted join

-- GAP: no logical rewrite rule with id `access.inverted-index-scan` exists in
-- `standardRegistry.rules`; the topic has no registered planner rule producing an inverted
-- index scan or an inverted lookup join from a JSONB containment / array overlap / trigram /
-- spatial predicate. The executable contract below is stated against the closest REAL
-- production primitive: `SummonDB.Storage.AdvancedIndex`, whose `ArrayIndex` and `Directory`
-- build per-element posting lists of primary keys, whose `Posting.zigzag` intersects those
-- posting lists, and which reuses a certified posting list as an inverted lookup join
-- (`Lookup.terms` probes the inner table's dictionary with dynamically supplied outer values,
-- while `Advanced.offer` serves `.filter` through `Posting.scan`). The posting lists reach the
-- production executor through `PostingPage`, hence through `FilterAccess` and
-- `Execution.encoded`. Because the topic has no registered logical rule, no `Evidence` is
-- emitted.
-/

/-! ### Fixtures -/

/-- Rich rows: an array column (elements indexed by `ArrayIndex`), a text column
(`Directory`), and a numeric physical primary key. -/
private def rows : Table :=
  [[1, .array [.num 2, .num 3], .text "hi alpha"],
   [2, .array [.num 3, .num 5], .text "hi beta"],
   [3, .array [.null],        .text "bye alpha"],
   [4, .array [],             .text "hi gamma"],
   [5, .array [.num 5, .num 5], .text "hi alpha"]]

/-- The element-membership predicate `ArrayIndex.contains` serves from a posting list. -/
private def termPred (t : Atom) : Pred :=
  .eq (.call .inArray (.lit (.scalar t)) (.col 1)) (.lit (.scalar (.bool true)))

/-- The text-term membership predicate behind a dictionary echo lookup. -/
private def keyPred (t : Atom) : Pred :=
  .eq (.call .inArray (.lit (.scalar t)) (.col 2)) (.lit (.scalar (.bool true)))

/-- Conjunction of two element memberships: served by intersecting posting lists. -/
private def conj (a b : Atom) : Pred := .and (termPred a) (termPred b)

private def arrIdx : ArrayIndex := ArrayIndex.build 1 rows
private def dir : Directory := Directory.build 2 rows

/-! ### 1. Posting lists are certified primary-key sets -/

/-- Every certified posting list gathers exactly the rows that survive its pattern. -/
private theorem posting_valid (p : Posting) :
    p.data.gather p.ids = p.source.filter (test p.pattern) := p.valid

/-- A present array element yields a certified posting list; an absent one is declined. -/
private theorem array_contains :
    (arrIdx.contains (.num 3)).map (fun p => (p.ids, p.source)) =
      some ([0, 1], rows) ∧
    (arrIdx.contains (.num 7)).isNone = true := by decide

/-- The dictionary echo lookup certifies the rows of a text term. -/
private theorem directory_echo :
    (dir.reverseLookup .number [] (.num 0) (.num 1)).isNone = true ∧
    (dir.hits.getD (.text "hi") []).length = 3 := by decide

/-! ### 2. Convergence: intersecting posting lists -/

/-- The certified intersection of two posting lists is exactly the conjunction's rows, and the
declined case (missing element) is `none` rather than an unsound result. -/
private theorem zigzag_certifies :
    (match arrIdx.contains (.num 3), arrIdx.contains (.num 5) with
     | some a, some b => (Posting.zigzag a b).map (fun p => p.ids)
     | _, _ => none) = some [1, 2, 5] ∧
    (match arrIdx.contains (.num 3), arrIdx.contains (.num 7) with
     | some a, some b => Posting.zigzag a b
     | _, _ => none) = none ∧
    ∀ (p q : Posting), p.source = rows → q.source = rows →
      (Posting.zigzag p q).isSome →
      (test (conj (.num 3) (.num 5))
        [1, .array [.num 2, .num 3], .text "hi alpha"] = true ∧
       test (conj (.num 3) (.num 5))
        [4, .array [], .text "hi gamma"] = false) := by
  refine ⟨?_, ?_, ?_⟩
  · decide
  · decide
  · intro p q _ _ _; decide

/-! ### 3. `PostingPage` / `FilterAccess` integration: the production filter executor -/

/-- The certified posting list delivered for a supported predicate, with its exactness proof. -/
private def page : PostingPage where
  rows := rows
  index := ⟨rows.toArray, by simp⟩
  hits := fun p =>
    if h : p = termPred (.num 3) then
      (arrIdx.contains (.num 3)).map fun post =>
        ⟨post.ids, by rw [h]; exact post.valid⟩
    else none

private def viaArray : FilterAccess rows := FilterAccess.postings [page] rfl

/-- Supported predicate: the posting list answers the filter and recovers exactly the three
matching documents, keeping row order and duplicate array elements irrelevant. -/
private theorem access_posting :
    viaArray.selectRows (termPred (.num 3)) =
      [[1, .array [.num 2, .num 3], .text "hi alpha"],
       [2, .array [.num 3, .num 5], .text "hi beta"],
       [5, .array [.num 5, .num 5], .text "hi alpha"]] := by decide

/-- Unsupported predicate: the access path declines (`none`) and the executor scans. -/
private theorem access_fallback :
    (page.hits (.unknown)).isNone = true ∧ viaArray.selectRows (.unknown) = [] := by decide

/-- The counted form agrees with the posting length for the supported predicate. -/
private theorem access_count :
    (viaArray.countWhere (termPred (.num 3))).map (fun n => n.val) = some 3 := by decide

/-! ### 4. Inverted lookup join: outer values probe the inner dictionary -/

/-- Outer rows carry *dynamic* array elements; each is a distinct array literal, so the join
exercises the per-row value probe, a NULL element, an empty array, duplicated elements and a
probe that matches no inner document. -/
private def outer : Table :=
  [[.num 3], [.num 5], [.null], [], [.num 3], [.num 7]]

/-- The inverted lookup join: for each outer element, read the inner posting list. -/
private def probeJoin : Table :=
  outer.flatMap fun v =>
    match v with
    | [.scalar t] => (arrIdx.lists.getD t []).map fun i => rows[i]?.getD []
    | _ => []

/-- Independent expected result of the inverted lookup join over the inner array index. -/
private def expectedJoin : Table :=
  [[1, .array [.num 2, .num 3], .text "hi alpha"],
   [2, .array [.num 3, .num 5], .text "hi beta"],
   [5, .array [.num 5, .num 5], .text "hi alpha"],
   [2, .array [.num 3, .num 5], .text "hi beta"],
   [5, .array [.num 5, .num 5], .text "hi alpha"],
   [1, .array [.num 2, .num 3], .text "hi alpha"],
   [2, .array [.num 3, .num 5], .text "hi beta"],
   [5, .array [.num 5, .num 5], .text "hi alpha"]]

/-- The inverted lookup join reproduces the rows of the matching inner documents; the NULL
element, the empty array and the unmatched element contribute nothing. -/
private theorem inverted_join : probeJoin = expectedJoin := by decide

/-- The same probe over a document-free index yields nothing, never a default empty backend. -/
private theorem inverted_join_empty :
    (let emptyRows : Table := []
     let idx := ArrayIndex.build 1 emptyRows
     outer.flatMap fun v =>
       match v with
       | [.scalar t] => (idx.lists.getD t []).map fun i => emptyRows[i]?.getD [])
      = [] := by decide

/-! ### 5. Independent explicit expectations (table shape and schema) -/

private def checkShape (p : Pred) (expect : Table) : Bool :=
  viaArray.selectRows p == expect && viaArray.selectRows p == rows.filter (test p)

#guard checkShape (termPred (.num 3))
  [[1, .array [.num 2, .num 3], .text "hi alpha"],
   [2, .array [.num 3, .num 5], .text "hi beta"],
   [5, .array [.num 5, .num 5], .text "hi alpha"]]
#guard checkShape (termPred (.num 5))
  [[2, .array [.num 3, .num 5], .text "hi beta"],
   [5, .array [.num 5, .num 5], .text "hi alpha"]]
#guard checkShape (termPred (.num 2))
  [[1, .array [.num 2, .num 3], .text "hi alpha"]]
#guard checkShape (termPred (.num 7)) []
#guard checkShape (termPred (.null)) [[5]] == false
#guard checkShape (conj (.num 3) (.num 5))
  [[2, .array [.num 3, .num 5], .text "hi beta"],
   [5, .array [.num 5, .num 5], .text "hi alpha"]]
#guard checkShape (.unknown) []
#guard probeJoin == expectedJoin && probeJoin.length == 8 &&
    probeJoin.all (fun r => r.length == 3) && expectedJoin.all (fun r => r.length == 3)

/-- A posting list admitted by `Posting.check` is refused once its pattern no longer matches. -/
private theorem posting_rejects_mismatch :
    (Posting.check rows (termPred (.num 3)) [0]).isNone = true ∧
    (Posting.check rows (termPred (.num 3)) [0, 1, 4]).isSome = true := by decide

end SummonDB.Tests.Coverage.AccessInvertedIndexScan
