import SummonDB.Tests.Integration.Analytical

namespace SummonDB.Tests.Integration

def analyticalTopics : List (String × String × String) :=
  [ ("setop.join-distribute", "setop.join-distribute",
      "Distribute inner, semi, anti and left joins over a left UNION ALL in exact row order")
  , ("setop.union-distinct", "setop.union-distinct",
      "Remove DISTINCT for disjoint unique literal rows or certified unique branches with complementary filters")
  , ("agg.filter-extract", "agg.filter-extract",
      "Move an identical FILTER on every call to the input of a global aggregate")
  , ("sort.subquery-drop", "aggregate.reduce",
      "Eliminate order-only producers beneath a global aggregation")
  , ("sort.elim", "sort.elim",
      "Remove satisfied ordering over literal rows, retaining OFFSET and FETCH")
  , ("sort.ordered-append", "sort.elim",
      "Remove sorting after UNION ALL of two VALUES inputs whose concatenation already has the required order")
  , ("agg.distinct-to-groupby", "agg.distinct-to-groupby",
      "Convert UNION DISTINCT of equal certified nonzero widths to grouping all columns over UNION ALL")
  , ("agg.groupby-elim", "agg.groupby-elim",
      "Eliminate full-row grouping without aggregate calls when input uniqueness and nonzero width are certified")
  , ("agg.two-phase", "agg.two-phase",
      "Local decomposable aggregates before single exchange over UNION ALL with final rollup after gather")
  , ("agg.scalar-aggregate-merge", "agg.scalar-aggregate-merge",
      "Fuse cross-joined scalar aggregates sharing one input and retain each call filter")
  , ("agg.state-class-split", "agg.state-class-split",
      "Split a leading additive scalar call from nonadditive calls with a shared input and singleton cross join")
  , ("agg.minmax-index", "agg.minmax-index",
      "Answer global COUNT(*) from an unconditional certified exact row count")
  , ("agg.grouping-sets", "agg.grouping-sets",
      "Expand multiple grouping sets to ordered UNION ALL over shared input, including repeated groups")
  , ("sort.topk-repartition-pushdown", "sort.topk-repartition-pushdown",
      "Move global ordered OFFSET/FETCH before a hash exchange under exact exchange semantics")
  , ("sort.order-preserving-variants", "sort.order-preserving-variants",
      "Substitute SortExchange for a full ordering over an exchange")
  , ("agg.eager", "agg.eager",
      "Push full-row key-only grouping below a semi or anti join")
  , ("agg.pullup", "agg.pullup",
      "Pull full-row key-only grouping above a selective semi or anti join")
  , ("setop.intersect-except-join", "setop.intersect-except-join",
      "Lower DISTINCT INTERSECT and EXCEPT to full-row grouping and null-safe semi or anti join with equal certified positive widths")
  , ("agg.groupby-reduce", "agg.groupby-reduce",
      "Remove repeated grouping expressions and reconstruct the original output with a projection")
  , ("agg.groupby-reorder", "agg.groupby-reorder",
      "Align grouping keys with the sorted input prefix and restore the projected column order")
  , ("agg.distinct-reorder", "agg.groupby-reorder",
      "Reorder key-only grouping on a presorted input while restoring projected DISTINCT column order")
  , ("win.topn", "win.topn",
      "Push FETCH 1 below an unpartitioned ROW_NUMBER equal to one filter, preserving stable ordering")
  , ("agg.merge-stacked", "agg.merge-stacked",
      "Eliminate unfiltered global SUM, AVG, MIN or MAX over one scalar global aggregate result")
  , ("win.prune", "win.prune",
      "Drop all window functions under a projection restricted to certified input columns while preserving row ordering")
  , ("win.to-agg", "win.to-agg",
      "Replace unordered, unpartitioned whole-frame aggregate windows with a shared global aggregate and inner cross join") ]

end SummonDB.Tests.Integration
