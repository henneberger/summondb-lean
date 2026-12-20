import SummonDB.Tests.Integration.Reuse

namespace SummonDB.Tests.Integration

def reuseTopics : List (String × String × String) :=
  [ ("mat.result-cache", "mat.result-cache",
      "Reuse an exact result from a prior spool in this execution")
  , ("mat.partial", "mat.partial",
      "Read a spooled filter and execute only the residual projection")
  , ("mat.mv-rewrite", "mat.mv-rewrite",
      "Read a scalar measure from a materialized two-measure summary")
  , ("mat.residual-agg-factor", "mat.residual-agg-factor",
      "Reuse a spooled scalar aggregate and compute remaining calls separately")
  , ("mat.lattice-tiles", "mat.lattice-tiles",
      "Read the first grouping set from a materialized tile and compute remaining levels")
  , ("mat.param-sink", "mat.param-sink",
      "Read the scalar sink for an identical bound equality filter")
  , ("merge.view", "merge.view",
      "Merge an outer filter into a projected derived table across a spool")
  , ("mat.stream-semijoin", "mat.stream-semijoin",
      "Lower unbounded correlated NOT EXISTS to a commit-aware anti join")
  , ("mat.oppo-plan", "mat.oppo-plan",
      "Choose a scan or equality filter for a bound nullable parameter")
  , ("mat.parameterized-lookup-plan", "mat.parameterized-lookup-plan",
      "Bind a singleton parameter relation to a point predicate for a known-width input")
  , ("mat.sink-coalesce", "mat.sink-coalesce",
      "Share a disjunctive sink across two UNION ALL filters with ordered residuals") ]

end SummonDB.Tests.Integration
