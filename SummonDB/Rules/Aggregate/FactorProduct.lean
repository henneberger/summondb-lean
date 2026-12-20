import SummonDB.Rewrite.Registry.Core
import SummonDB.Metadata.Cardinality.Join

namespace SummonDB.DAG

private def countProduct (g : Graph) (spec : Grouping) (i : Nat) : Replacement :=
  let keep := Replacement.keep (.aggregate spec i)
  if spec = globalGroup [.count] then
    match prior g i with
    | .join .inner (.const true) a b =>
      ⟨[.project [.mul (.col 0) (.col 1)] 0, .join .inner (.const true) 0 1,
        .aggregate spec (a+1), .aggregate spec b], 0⟩
    | _ => keep
  else keep

private theorem countRows (r : Table) :
    (globalGroup [.count]).run r = [[Cell.num r.length]] := by
  simp [globalGroup, Grouping.run, project, AggCall.run, orderRows, test, Pred.eval,
        Truth.accept, Aggregate.eval, count]

def factorProduct : Expansion where
  apply g n := match n with
    | .aggregate spec i => countProduct g spec i
    | _ => .keep n
  sound db g n := by
    cases n with
    | aggregate spec i =>
      change (countProduct g spec i).result db g = spec.run (read (tables db g) i)
      unfold countProduct
      dsimp only
      split
      · next h =>
        subst spec
        split
        · next a b hi =>
          rw [← prior_exec db g i, hi]
          let l := read (tables db g) a
          let r := read (tables db g) b
          let c := globalGroup [.count]
          change (joinRows .inner (.const true) (c.run l) (c.run r)).map
            (project [.mul (.col 0) (.col 1)]) = c.run (joinRows .inner (.const true) l r)
          unfold c
          rw [countRows, countRows, countRows, inner_join_length_of_true (by rfl)]
          simp [joinRows, test, Pred.eval, Truth.accept, project, Expr.eval, Row.atCol,
            Cell.arith, Cell.num, Cell.number?, capNat]
        · rfl
      · rfl
    | _ => rfl

def factorProductRule : Rule :=
  .ofExpansion ⟨"agg.factor-product", "aggregate", [.explore], 30,
    fun | .aggregate spec _ => spec == globalGroup [.count] | _ => false⟩ factorProduct

end SummonDB.DAG
