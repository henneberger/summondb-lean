import SummonDB.Rules.Predicate.Filter

namespace SummonDB.DAG

def scalarNormalizeLocal := filterReduction.localRule

def scalarNormalize := scalarNormalizeLocal.toPass "scalarNormalize"

end SummonDB.DAG
