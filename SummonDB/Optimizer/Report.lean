import SummonDB.Optimizer.Checked
import SummonDB.Search.Certificate

namespace SummonDB.Optimizer
open DAG

def checkedReport (o : Optimizer) (sources : Schemas) (g : MultiRoot)
    (width : Option Nat := none) : Option (DP.RunResult MultiRoot) :=
  (MultiRoot.validate sources g).map fun s =>
    search (admissibleCost o sources s g) g o.passes width

theorem checkedReport_plan (o : Optimizer) (sources : Schemas) (g : MultiRoot)
    (width : Option Nat) :
    (o.checkedReport sources g width).map DP.RunResult.plan = o.checked sources g width := by
  simp only [checkedReport, checked, Option.map_map, Function.comp_def,
    search_plan_eq_solve, optimize]

theorem checkedReport_optimal (o : Optimizer) (sources : Schemas) (g u : MultiRoot)
    (width : Option Nat) (r : DP.RunResult MultiRoot)
    (hr : o.checkedReport sources g width = some r) (hc : r.certificate.complete)
    (path : Reachable o.passes g u) (schema : MultiRoot.validate sources u = MultiRoot.validate sources g) :
    o.objective r.plan ≤ o.objective u := by
  have hp := o.checkedReport_plan sources g width
  rw [hr] at hp
  obtain ⟨_, s, hg, hu⟩ := checked_sound o sources g _ width hp.symm
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp hr
  rw [hg] at ht
  cases ht
  have hb := search_complete_optimal (admissibleCost o sources s g) g u o.passes width none hc path
  simp only [admissibleCost] at hu
  simpa only [admissibleCost, hu, schema, hg, if_true] using hb

end SummonDB.Optimizer
