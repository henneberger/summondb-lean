import SummonDB.Rules.Predicate.Normalize

namespace SummonDB.Tests.Rules.Scalar.Boundary
open DAG

private def selfEq : Pred := .eq (.col 0) (.col 0)

#guard (filterReduction.visit selfEq).eval [.null] == none
#guard (filterReduction.condition selfEq).eval [.null] == some false
#guard (filterReduction.condition (.neg selfEq)).eval [.null] != some true
#guard filterReduction.condition .unknown == .const false
#guard (filterReduction.visit .unknown).eval [] == none

private def x : Expr := .abs (.col 0)
private def y : Expr := .abs (.col 1)
private def z : Expr := .abs (.col 2)
private def impossible : Pred :=
  .and (.notDistinct x y) (.and (.eq y z) (.and (.eq x (.lit 3)) (.eq z (.lit 9))))

#guard impossible.unsatisfiable
#guard impossible.normalizeFilter == .const false
#guard scalarNormalizeLocal.apply [] (.join .inner impossible 0 1) ==
  .join .inner (.const false) 0 1
#guard scalarNormalizeLocal.apply [] (.filter (.neg .unknown) 0) == .filter (.const false) 0

end SummonDB.Tests.Rules.Scalar.Boundary
