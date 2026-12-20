import SummonDB.DAG.Inputs
import SummonDB.Rewrite.Registry.Core
import SummonDB.Metadata.Ordering.TopK

namespace SummonDB
namespace DAG

/-- `access.topn-pushdown` (connector-level Top-N pushdown).

Resolves the `ORDER BY ... LIMIT N` (`sort keys offset (some fetch)`) directly into the
connector access path it reads, so the remote source performs the ordering and returns at
most `N` rows (single pushdown, local `TopN` removed):

* `values s rows`  — the complete relation is already in the plan, so the bounded top-K
  slice is computed in place whenever the schema sorts on every key and accepts every row
  (`topKSlice`, the verified bounded top-K of `TopK.lean`);
* `tableSpool j`   — the connector stream is already materialised in a spool: the sort is
  re-installed under the spool, so ordering/fetch executes on the connector side.

Both branches are exact: no ordering, tie, `NULLS FIRST`/`NULLS LAST`, or `OFFSET`
semantics are weakened, and the surrounding plan (any local filter, shard merge or second
consumer) is left untouched by `Expansion.rebuild`. -/
def topFetchExpansion : Expansion where
  apply g n := match n with
    | .sort (k :: ks) offset (some fetch) i =>
      match prior g i with
      | .tableSpool j => ⟨[.tableSpool 0, .sort (k :: ks) offset (some fetch) j], 0⟩
      | .values s rows =>
        if s.sortable (k :: ks) && rows.all s.accepts then
          .keep (.values s (topKSlice (k :: ks) offset fetch rows))
        else .keep n
      | _ => .keep n
    | _ => .keep n
  sound := by
    intro db g n
    cases n with
    | sort keys offset fetch i =>
      cases keys with
      | nil => rfl
      | cons k ks =>
        cases fetch with
        | none => rfl
        | some count =>
          dsimp only
          cases hpr : prior g i with
          | tableSpool j =>
            change limitRows (some count) ((orderRows (k :: ks) (read (tables db g) j)).drop offset) =
              limitRows (some count) ((orderRows (k :: ks) (read (tables db g) i)).drop offset)
            rw [← prior_exec db g i, hpr]
            rfl
          | values s rows =>
            dsimp only
            split
            · next hok =>
              simp only [Bool.and_eq_true] at hok
              have hchild : read (tables db g) i = rows := by
                have := prior_exec db g i
                rw [hpr] at this
                exact this.symm
              have hc : KeysComparable (· ∈ rows) (k :: ks) :=
                keysComparable_of_sortable_accepts s (k :: ks) rows hok.1 hok.2
              change topKSlice (k :: ks) offset count rows =
                limitRows (some count) ((orderRows (k :: ks) (read (tables db g) i)).drop offset)
              rw [hchild]
              exact topKSlice_eq_sort_slice (List.cons_ne_nil k ks) offset count rows hc
            · rfl
          | _ => rfl
    | _ => rfl

def TopFetchTopicRule : Rule :=
  .ofExpansion
    ⟨"access.topn-pushdown", "access", [.explore], 45,
      fun | .sort (_ :: _) _ (some _) _ => true | _ => false⟩
    topFetchExpansion

/-- Every point of the `access.topn-pushdown` expansion preserves all root results of a
`MultiRoot` for every database. -/
theorem topFetchExpansion_preserves (db : DB) (m : MultiRoot) :
    (MultiRoot.rebuild topFetchExpansion none m).eval db = m.eval db :=
  MultiRoot.rebuild_correct topFetchExpansion none db m

/-- The pass of this topic preserves all root results of a `MultiRoot` for every database. -/
theorem topFetchPass_preserves (db : DB) (m : MultiRoot) :
    ((topFetchExpansion.toPass "access.topn-pushdown").run m).eval db = m.eval db :=
  topFetchExpansion_preserves db m

/-- Two applications of the topic pass (the rule's fixed point) still agree with the
original multi-root plan on every database. -/
theorem topFetchPass_idempotent (db : DB) (m : MultiRoot) :
    ((topFetchExpansion.toPass "access.topn-pushdown").run
      ((topFetchExpansion.toPass "access.topn-pushdown").run m)).eval db = m.eval db := by
  rw [topFetchPass_preserves, topFetchPass_preserves]

end DAG
end SummonDB
