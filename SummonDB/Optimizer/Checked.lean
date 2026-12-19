import SummonDB.Search.Bounded
import SummonDB.Optimizer
import SummonDB.Metadata.Schema

namespace SummonDB.Optimizer

open DAG

def admissibleCost (o : Optimizer) (sources : Schemas) (s : Schema)
    (g u : Graph) : Nat :=
  if validate sources u = some s then o.cost [] u else o.cost [] g + 1

def checked (o : Optimizer) (sources : Schemas) (g : Graph)
    (width : Option Nat := none) : Option Graph :=
  (validate sources g).map fun s =>
    optimize (admissibleCost o sources s g) g o.passes width

private theorem result (o : Optimizer) (sources : Schemas) (g out : Graph)
    (width : Option Nat) (h : o.checked sources g width = some out) :
    ∃ s, validate sources g = some s ∧ validate sources out = some s ∧
      out = optimize (admissibleCost o sources s g) g o.passes width ∧
      o.cost [] out ≤ o.cost [] g := by
  obtain ⟨s, hg, rfl⟩ := Option.map_eq_some_iff.mp h
  have hc := optimize_le (admissibleCost o sources s g) g o.passes width
  generalize he : optimize (admissibleCost o sources s g) g o.passes width = u at hc ⊢
  simp only [admissibleCost, hg, if_true] at hc
  split at hc
  · next hu =>
      exact ⟨s, hg, hu, he.symm, hc⟩
  · omega

theorem checked_sound (o : Optimizer) (sources : Schemas) (g out : Graph)
    (width : Option Nat) (h : o.checked sources g width = some out) :
    Equivalent out g ∧ ∃ schema, validate sources g = some schema ∧
      validate sources out = some schema := by
  obtain ⟨s, hg, hu, rfl, _⟩ := result o sources g out width h
  exact ⟨fun db => optimize_sound _ _ _ _ db, s, hg, hu⟩

theorem checked_reachable (o : Optimizer) (sources : Schemas) (g out : Graph)
    (width : Option Nat) (h : o.checked sources g width = some out) :
    Reachable o.passes g out := by
  obtain ⟨_, _, _, rfl, _⟩ := result o sources g out width h
  exact optimize_mem _ _ _ _

theorem checked_le (o : Optimizer) (sources : Schemas) (g out : Graph)
    (width : Option Nat) (h : o.checked sources g width = some out) :
    o.cost [] out ≤ o.cost [] g := by
  obtain ⟨_, _, _, _, hc⟩ := result o sources g out width h
  exact hc

theorem checked_optimal_of_fits (o : Optimizer) (sources : Schemas) (g out u : Graph)
    (width : Nat) (h : o.checked sources g (some width) = some out)
    (fits : DP.ExactFrontierFits width (o.passes.map step) [g])
    (path : Reachable o.passes g u) (schema : validate sources u = validate sources g) :
    o.cost [] out ≤ o.cost [] u := by
  obtain ⟨s, hg, hu, eq, _⟩ := result o sources g out _ h
  have hc := DP.solve_optimal_of_fits (admissibleCost o sources s g) width _ _ u fits path
  unfold optimize at eq
  rw [← eq] at hc
  simpa only [admissibleCost, hu, schema, hg, if_true] using hc

theorem checked_optimal (o : Optimizer) (sources : Schemas) (g out u : Graph)
    (h : o.checked sources g = some out) (path : Reachable o.passes g u)
    (schema : validate sources u = validate sources g) :
    o.cost [] out ≤ o.cost [] u := by
  obtain ⟨s, hg, hu, eq, _⟩ := result o sources g out none h
  have hc := optimal (admissibleCost o sources s g) g u o.passes path
  rw [← eq] at hc
  simpa only [admissibleCost, hu, schema, hg, if_true] using hc

theorem checked_exact_le_bounded (o : Optimizer) (sources : Schemas) (g best beam : Graph)
    (width : Nat) (he : o.checked sources g = some best)
    (hb : o.checked sources g (some width) = some beam) :
    o.cost [] best ≤ o.cost [] beam := by
  obtain ⟨_, _, hg, hu⟩ := checked_sound o sources g beam _ hb
  exact checked_optimal o sources g best beam he (checked_reachable o sources g beam _ hb)
    (hu.trans hg.symm)

end SummonDB.Optimizer
