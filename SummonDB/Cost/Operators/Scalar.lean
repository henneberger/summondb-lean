import SummonDB.IR.Predicates.Core
import SummonDB.IR.Aggregates.Core

namespace SummonDB

def Expr.work : Expr → Nat
  | .abs a => 1 + a.work
  | .add a b | .mul a b | .call _ a b => 1 + a.work + b.work
  | _ => 1

def Pred.work : Pred → Nat
  | .const _ | .unknown => 1
  | .isNull a => 1 + a.work
  | .notDistinct a b | .gt a b | .eq a b => 1 + a.work + b.work
  | .and a b | .or a b => 1 + a.work + b.work
  | .neg a => 1 + a.work

def Aggregate.work : Aggregate → Nat
  | .count => 1
  | .avg e | .sum e | .countExpr e | .min e | .max e => e.work + 1

end SummonDB
