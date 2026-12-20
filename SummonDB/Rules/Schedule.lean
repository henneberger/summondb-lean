import SummonDB.Rewrite.Scheduling.HEP
import SummonDB.Rules.Predicate.Registry
import SummonDB.Rules.Aggregate.Registry
import SummonDB.Rules.Join.Registry
import SummonDB.Rules.Sort.Registry
import SummonDB.Rules.SetOperation.Factor
import SummonDB.Rules.Recursion.Registry
import SummonDB.Rules.Materialization.Registry

namespace SummonDB.DAG

def standardRules : List Rule :=
  normalizationRules ++ aggregateRules ++ joinRules ++ sortRules ++ recursionRules ++
    filterRules ++ sharingRules ++ explorationRules ++ [factorUnionAlternative]

def standardRegistry : Registry :=
  (Registry.create standardRules).get (by decide)

end SummonDB.DAG
