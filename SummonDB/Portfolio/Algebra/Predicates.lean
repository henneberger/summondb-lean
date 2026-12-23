/- Port of ~/orchiddb/cypher-lean @ 42a2cfa, CypherLean/Factorization/Predicates.lean. -/
namespace SummonDB.Portfolio.Algebra

def and3 : Option Bool → Option Bool → Option Bool
  | some false, _ => some false
  | _, some false => some false
  | some true, some true => some true
  | _, _ => none

def or3 : Option Bool → Option Bool → Option Bool
  | some true, _ => some true
  | _, some true => some true
  | some false, some false => some false
  | _, _ => none

end SummonDB.Portfolio.Algebra
