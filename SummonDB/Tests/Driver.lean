import SummonDB.Optimizer

namespace SummonDB.Tests
open DAG

def singletonResult (o : Optimizer) (sources : Schemas) (g : Graph) (width : Option Nat := none) :=
  o.optimize {plan := .single g, sources, strategy := width.elim .exact Strategy.bounded}

def singletonPlan (o : Optimizer) (sources : Schemas) (g : Graph) (width : Option Nat := none) :=
  (singletonResult o sources g width).map (·.plan.first)

def numericSources : Schemas := fun _ => some [.number]

def selectedGraph (o : Optimizer) (g : Graph) (width : Option Nat := none)
    (sources : Schemas := numericSources) :=
  (singletonPlan o sources g width).getD []

def fixtureRule (p : Pass) : DAG.Rule :=
  .ofPass ⟨p.name, "fixture", [.explore], 0, fun _ => true⟩ (fun _ => p)

def fixtureRegistry (rs : List Pass) (h : (Registry.create (rs.map fixtureRule)).isSome) :=
  (Registry.create (rs.map fixtureRule)).get h

def aggregateNumbers (o : Optimizer) (fs : List Aggregate) (g : Graph) (db : DB)
    (width : Option Nat := none) :=
  numericResult (eval db (selectedGraph o (globalAggregate fs g) width))

end SummonDB.Tests
