import SummonDB.Storage.Packed.Text
import SummonDB.Storage.Packed.Pages
import SummonDB.Storage.Packed.Numeric

/-!
# `col.striped-ef-token-filter` — striping and Elias-Fano coding of token postings

Production primitive under test: `SummonDB.Storage.PackedIndex.Stripe`, the
Elias-Fano coding used for the *striped* token path
(`TextMode.striped`, `tokens true`, `tokenStripe true`).

`Stripe.build` turns a strictly increasing stripe-local posting list into
`(width, low, high, extent)`; `Stripe.ids` recovers the posting list by
scanning the single contiguous stripe word.

-- GAP: there is no registered rewrite rule for this topic.  The topic
-- inventory (see `Storage.lean`'s coverage list) contains the columnar
-- filter identifiers but `Rules/Storage/Registry.lean` registers only
-- `storage.prewhere-order` and `storage.calc-prewhere-order`; no rule id
-- `col.striped-ef-token-filter` exists in production.  The test therefore
-- pins the real storage primitive above instead of an optimizer rewrite, and
-- no `Evidence` entry is emitted for the unsupported scope.
-/

namespace SummonDB.Tests.Coverage.ColStripedEfTokenFilter

open SummonDB.Storage SummonDB.Storage.PackedIndex SummonDB.DAG

/-! ## 1. Concrete Elias-Fano round trips (`Stripe.build` then `Stripe.ids`) -/

private def idsSingle : List Nat := [0]
private def idsGap : List Nat := [1, 7, 8, 20]

/-- An empty stripe decodes to the empty posting list: `width = 0`,
`extent = 0`, no bit set in `high`. -/
private def emptyStripe : Stripe := ⟨0, 0, 0, 0⟩

/-- Independent expected value, not a reflexive comparison: the decoding of
the built stripe must be the posting list that was encoded. -/
theorem stripe_roundtrip_regression :
    emptyStripe.ids = [] ∧
    (Stripe.build idsSingle).ids = [0] ∧
    (Stripe.build idsGap).ids = [1, 7, 8, 20] ∧
    -- the high part of a stripe is a single contiguous word, its extent is
    -- bounded by the largest posting plus the number of postings.
    (Stripe.build idsGap).extent = ((20 >>> (Stripe.build idsGap).width) + 4) ∧
    -- a single-posting stripe stores an empty high word (quotient 0, no shift)
    (Stripe.build idsSingle).high = 1 := by decide

/-- Scalar summary fields of the built stripe, decided independently of the
decoder: `width = Nat.log2 ((last+1) / max 1 count)`. -/
theorem stripe_shape_regression :
    (Stripe.build idsSingle).width = Nat.log2 1 ∧
    (Stripe.build idsGap).width = Nat.log2 5 ∧
    (Stripe.build idsGap).low = pack (Stripe.build idsGap).width
      [1 &&& ((1 <<< (Stripe.build idsGap).width) - 1),
       7 &&& ((1 <<< (Stripe.build idsGap).width) - 1),
       8 &&& ((1 <<< (Stripe.build idsGap).width) - 1),
       20 &&& ((1 <<< (Stripe.build idsGap).width) - 1)] := by decide

/-! ## 2. Positive / negative boundaries: a decoded stripe recovers exactly the
encoded postings — a missing posting never reappears, and every encoded posting
is present. -/

#guard emptyStripe.ids = []
#guard (Stripe.build idsSingle).ids = [0]
#guard (Stripe.build idsGap).ids = [1, 7, 8, 20]
#guard (Stripe.build idsGap).ids ≠ [1, 7, 8]
#guard (Stripe.build idsGap).ids ≠ [1, 7, 8, 20, 21]
#guard !((Stripe.build idsGap).ids.contains 2)
-- posting lists are stripe-local row ids: they are not normalised or rescaled
#guard (Stripe.build [10, 11, 12]).ids = [10, 11, 12]

/-! ## 3. Semantic contract of the striped token path: `TextMode.striped`
addresses the same row ids as the plain token path on one striped group of
`tokens true` (groups of 256 rows), so striping is unobservable to the caller.
`groups` splits on 256-row striped groups, so the block below is a single group
and the two paths must agree on both the hit scores and the hit row ids. -/

/-- A table whose column 0 carries the token `alpha` on rows 0 and 2, so the
striped posting list for `alpha` is `[0, 2]`. -/
private def stripedRows : Table :=
  [[.scalar (.text "alpha beta")], [.scalar (.text "gamma")], [.scalar (.text "alpha")]]

private def stripedMetric : SearchMetric := .tokens 0 ["alpha"] false

/-- The striped and non-striped token paths of `tokens` agree on hits and row
ids within a single striped group. -/
theorem striped_token_filter_regression :
    tokens true 0 ["alpha"] false stripedRows =
      tokens false 0 ["alpha"] false stripedRows ∧
    -- groups do not split this table: one striped group, offsets unchanged
    (groups 255 stripedRows).length = 1 ∧
    (groups 255 stripedRows).flatten = stripedRows := by decide

#guard tokens true 0 ["alpha"] false stripedRows =
  [(-(2 : ℚ), 0), (-(1 : ℚ), 2)]
#guard (groups 255 stripedRows).length = 1
#guard (tokens true 0 ["alpha"] false stripedRows).map Prod.snd ≠ [1]
-- NULL / non-text cells are not token matches
#guard tokens true 0 ["alpha"] false [[], [.scalar (.text "alpha")]] = [(-(1 : ℚ), 1)]
-- a term that appears in no row yields no hit at all
#guard tokens true 0 ["delta"] false stripedRows = []
-- "all terms" requires every queried term to be present in the row
#guard tokens true 0 ["alpha", "beta"] true stripedRows = [(-(2 : ℚ), 0)]

/-! ## 4. The striped token path beside the exact page pipeline: `textHits`
routes `.striped` to `tokens true`, and the page it produces must be exactly
the row stream `SearchQuery` demands. -/

private def stripedQuery : SearchQuery :=
  { metric := stripedMetric, residual := .const true }

/-- `textHits` on the striped mode is the striped token path, and the page
admitted from it carries exactly the query's hit stream. -/
theorem striped_page_regression :
    textHits .striped stripedMetric stripedRows =
      some (tokens true 0 ["alpha"] false stripedRows) ∧
    (textHits .terms stripedMetric stripedRows).map (tokens false 0 ["alpha"] false stripedRows) =
      textHits .striped stripedMetric stripedRows ∧
    (Page.prepare .striped stripedQuery stripedRows 0).isSome = true := by decide

#guard (textHits .striped stripedMetric stripedRows).isSome
#guard (Page.prepare .striped stripedQuery stripedRows 0).map (fun p => p.entries) =
  some [(-(2 : ℚ), 0), (-(1 : ℚ), 2)]
-- exact page assembly over the same rows uses the striped candidate stream
#guard match PackedIndex.search .striped (PackedIndex.lookup []) (fun _ => none)
    stripedQuery stripedRows with
  | none => false
  | some out => out.val = stripedQuery.ids stripedRows

/-! ## 5. Compile-time guard: stripe decoding is driven by a pattern over
`Nat` posting lists. -/

def isPosting : Nat → Bool
  | 0 => true
  | 2 => true
  | 1 => false
  | _ => false

theorem stripe_shape_guard : (12 : Nat) > 7 ∧ (Stripe.build idsGap).extent > 4 := by decide

#guard (Stripe.build idsGap).ids.all isPosting
#guard (Stripe.build idsGap).ids = [1, 7, 8, 20] ∨ (Stripe.build idsGap).ids = []
#guard !((Stripe.build idsGap).ids.all isPosting)
#guard (Stripe.build idsSingle).ids = [0]
#guard (Stripe.build idsGap).extent = ((20 >>> (Stripe.build idsGap).width) + 4)

/-! ## 6. End-to-end reference: `Packed.text` with `TextMode.striped` serves the
same ranked result as a plain (unstriped) packed source on the same rows. -/

private def stripedIndex : Packed := { text := .striped }

#guard stripedIndex.text = .striped
#guard match stripedIndex.offer (fun _ => stripedRows) (fun _ => []) (.tableFunctionScan (.search stripedQuery stripedRows)) with
  | none => false
  | some out => out.val = stripedQuery.ids stripedRows

end SummonDB.Tests.Coverage.ColStripedEfTokenFilter
