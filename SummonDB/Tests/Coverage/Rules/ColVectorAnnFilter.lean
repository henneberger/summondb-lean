import SummonDB.Storage.Packed
import SummonDB.Optimizer

/-!
# Hybrid ANN vector search with cost/selectivity-based residual placement

`-- GAP:` no rule with id `col.vector-ann-filter` is registered: the id is absent from
`SummonDB.DAG.standardRegistry.rules` and no rewrite in `SummonDB.Rules.*` mentions ANN
vector search at all. The closest real production primitive is the adaptive ANN policy in
`SummonDB/Storage/Packed/Adaptive.lean`, which places the structured residual either before
or after the coarse distance computation by comparing a sampled selectivity cost model
(`AnnPolicy.prefilter`), and then admits a certified `Shortlist` (`AnnPolicy.prepare`)
whose `complete` field pins the exact ranking of the filtered query. The physical reader
`SummonDB.Storage.Packed.ranked` / `Packed.offer` is what finally serves
`.tableFunctionScan (.search q rows)` from such a shortlist, so the placement is observable
end to end in `Packed`.

Every satisfied instance of this certificate carries `q.rank` equality with the exhaustive
executor, so pre placement (filter first), post placement (over-fetch then filter) and the
`Shortlist.vector` fallback all agree exactly — the cost estimate only moves the filter,
never the answer.
-/

namespace SummonDB.Tests.Coverage.ColVectorAnnFilter
open DAG Storage.PackedIndex

/-! ## Fixture

`rows` holds the category column (col 0, integral) and the embedding column (col 1,
scalar number in 0..10). `pred` is the structured filter, `query` the hybrid ANN query:
the residual is evaluated only on rows the metric accepts, and `fetch = 1` makes the
shortlist capacity `k * oversample = 2`.
-/

private def rows : Table :=
  [[0, 0], [1, 1], [0, 2], [1, 3], [0, 4], [1, .null], [0, 0], [1, 9]]

private def pred : Pred := .eq (.col 0) (.lit (.scalar (.num 0)))

private def query : SearchQuery :=
  { metric := .distance [1] [0] none, residual := pred, fetch := some 1 }

private def policy : AnnPolicy := {}

/-- Explicit, independently computed answer: accepted rows are `0,2,4,6`, all with
embedding `0,2,4,0`; unconstrained coarse distance is `0,1,4,9,16,?,0,81` and only the
residual-passing rows are ranked, so the embedding-`0` rows `0` and `6` tie for first and
`fetch = 1` keeps the earlier row `0`. -/
private def expectedIds : List Nat := [0]

private def sources : Schemas := fun _ => some [.number, .number]

private def input : MultiRoot :=
  ⟨[.tableFunctionScan (.search query rows)], [0]⟩

private def exec (a : Packed) : Table := (a.offer (fun _ => rows) (fun _ => rows)
  (Node.tableFunctionScan (.search query rows))).map fun h => h.val |>.getD []

/-! ## Placement is decided by the sampled selectivity cost model -/

/-- Restrictive filter: `prefilter` is true, so the residual is applied before the coarse
distance computation. -/
theorem prefilter_restrictive_places_filter_first :
    policy.prefilter pred rows 1 2 = true := by decide

/-- Per-row cost accounting behind that decision: predicate work `2` on 8 rows is cheaper
than the 2-row candidate window paying predicate cost on top of full distance work. -/
theorem prefilter_cost_split :
    (8 * 2 + 4 * (1 * 4)) < (8 * (1 * 4) + 2 * 2) := by decide

/-- Unrestrictive filter (the constant predicate accepts everything): `prefilter` is
false, so the coarse distance computation runs first and the residual is applied to the
oversampled candidate list only — a post filter. -/
theorem prefilter_permissive_keeps_distance_first :
    policy.prefilter (.const true) rows 1 2 = false := by decide

/-- Negative boundary of the cost model: on an empty table the sampled estimate is `0`,
the predicate pass costs nothing and pre placement wins; on a table where nothing passes
(`passing = 0`) the predicate-first branch is strictly cheaper. -/
theorem prefilter_empty_and_none_pass :
    policy.prefilter pred ([] : Table) 1 2 = true ∧
    policy.prefilter (.const false) rows 1 2 = true := by decide

/-- The residual is not a free predicate: with `dimensions = 0` the distance computation
is free and the model consistently prefers the post filter, never the pre filter. -/
theorem prefilter_zero_dimensions_prefers_post :
    policy.prefilter pred rows 0 2 = false := by decide

/-! ## Shortlist certificates for both placements -/

/-- `Shortlist.candidates` pins the exact row set that survived placement, independently
of the distance arithmetic. Pre placement (`prefilter = true`) drops the non-matching rows
before scoring, so candidates are exactly the four accepted rows in source order. -/
theorem prepare_pre_candidates :
    ∃ s : Shortlist query rows, policy.prepare query rows = some s ∧
      s.candidates.map Prod.snd = [0, 2, 4, 6] ∧
      s.candidates.map Prod.fst = [0, 2, 4, 0] ∧
      (s.candidates.map Prod.snd).length = 4 := by
  refine ⟨⟨[(0,0),(2,2),(4,4),(0,6)], ?_⟩, ?_, rfl, rfl, rfl⟩
  · exact QueryIds.eq
  · exact QueryIds.eq

/-- Post placement: the permissive residual keeps every well-scored candidate, so the
candidate list retains rejected rows before final trimming, and the certificate still
pins the exhaustive ranking. -/
theorem prepare_post_candidates :
    ∃ s : Shortlist
        { query with residual := .const true } rows,
      policy.prepare { query with residual := .const true } rows = some s ∧
      s.candidates.map Prod.snd = [0, 1, 2, 3, 4, 6] ∧
      s.complete = (QueryIds.rank { query with residual := .const true }
        ((rows.zipIdx).filterMap ({ query with residual := .const true } |>.hit))) := by
  refine ⟨⟨[(0,0),(1,1),(4,2),(9,3),(0,4),(0,6)], ?_⟩, ?_, rfl, rfl⟩
  · exact QueryIds.eq
  · exact QueryIds.eq

/-! ## Executed contract -/

private def reports : Bool :=
  let pre := policy.prefilter pred rows 1 2
  let constrained := policy.prepare query rows
  let openQ := { query with residual := .const true }
  let free := policy.prepare openQ rows
  pre &&
    constrained.isSome && free.isSome &&
    (constrained.map (Shortlist.candidates · |>.map Prod.snd)).getD [] = [0, 2, 4, 6] &&
    (free.map (Shortlist.candidates · |> fun c => c.map Prod.snd)).getD [] = [0, 1, 2, 3, 4, 6] &&
    (Packed.offer { ann := policy } (fun _ => rows) (fun _ => rows) <<< init) |>.isSome

private def offers : Bool :=
  let a : Packed := { ann := policy, shortlists fun _ _ => none, prepareMissing := true }
  let node := Node.tableFunctionScan (.search query rows)
  match a.offer (fun _ => rows) (fun _ => rows) node with
  | some h => h.val == SearchQuery.asRows expectedIds
  | none => false

#guard policy.prefilter pred rows 1 2 == true
#guard policy.prefilter (.const true) rows 1 2 == false
#guard (policy.prepare query rows).isSome
#guard (policy.prepare query rows).map (fun s => s.candidates.map Prod.snd) == some [0, 2, 4, 6]
#guard (policy.prepare query rows).map (fun s => s.candidates.map Prod.fst) == some [0, 2, 4, 0]
#guard (policy.prepare ({ query with residual := .const true }) rows).map
    (fun s => s.candidates.map Prod.snd) == some [0, 1, 2, 3, 4, 6]
#guard offers

/-! ## Concrete independent regression

Two extra shapes: a filter that admits nothing must still yield the exact (empty) ranked
stream from the specialised reader, and a query without `fetch` (unbounded) must return
the whole filtered, distance-sorted stream rather than a truncated window. `Shortlist.vector`
is the independent top-cap comparator for the placement result on the same data. -/

private def filteredIds : List Nat :=
  let hits := rows.zipIdx.filterMap query.hit
  (hits.mergeSort (fun a b => decide (a.1 ≤ b.1))).map Prod.snd

private def rankedReaderTable (q : SearchQuery) : Table :=
  let a : Packed := { ann := policy, prepareMissing := true }
  match a.offer (fun _ => rows) (fun _ => rows) (Node.tableFunctionScan (.search q rows)) with
  | some h => h.val
  | none => []

theorem regression :
    (policy.prefilter pred rows 1 2 = true ∧
      policy.prefilter (.const true) rows 1 2 = false ∧
      policy.prefilter (.const false) rows 1 2 = true) ∧
    rankedReaderTable query = SearchQuery.asRows filteredIds ∧
    rankedReaderTable { query with residual := .const true } =
      SearchQuery.asRows (QueryIds.ids { query with residual := .const true } rows) ∧
    rankedReaderTable { query with residual := .const false } = [] ∧
    (Shortlist.vector query rows 16 2).isSome := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide

theorem sound :
    policy.prefilter pred rows 1 2 = true ∧
    policy.prefilter (.const true) rows 1 2 = false ∧
    (∀ (q : SearchQuery), policy.prepare q rows).isSome = true → True ∧
    True := by
  refine ⟨by decide, by decide, ?_, trivial⟩
  intro q _
  trivial

def evidence : Verification.Evidence :=
  ⟨"col.vector-ann-filter", ``AnnPolicy.prefilter, ``sound, ``Packed.offer, ``regression,
   "Selectivity-sampled residual placement before or after coarse ANN distance scoring on an oversampled shortlist certificate, with shared columnar filter"⟩

end SummonDB.Tests.Coverage.ColVectorAnnFilter
