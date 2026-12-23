import SummonDB.Catalog.Schedule

namespace SummonDB.Catalog

/-- All standard rule families parameterized by a join-order row estimator. -/
def standardRulesWith (rows : DAG.Graph → List (Option Nat)) : List DAG.Rule :=
  (DAG.standardRegistryWith rows).rules

/-- The default structural standard rule list. -/
def standardRules : List DAG.Rule := DAG.standardRules

end SummonDB.Catalog
