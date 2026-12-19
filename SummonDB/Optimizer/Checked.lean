import SummonDB.Search.Bounded
import SummonDB.Optimizer
import SummonDB.Metadata.Schema

namespace SummonDB.Optimizer

open DAG

def admissibleCost (o : Optimizer) (sources : Schemas) (s : List Schema)
    (g : MultiRoot) : MultiRoot → Nat :=
  let fallback := o.objective g + 1
  fun u => if MultiRoot.validate sources u = some s then o.objective u else fallback

def checked (o : Optimizer) (sources : Schemas) (g : MultiRoot)
    (width : Option Nat := none) : Option MultiRoot :=
  (MultiRoot.validate sources g).map fun s =>
    optimize (admissibleCost o sources s g) g o.passes width

def checkedGraph (o : Optimizer) (sources : Schemas) (g : Graph)
    (width : Option Nat := none) :=
  (o.checked sources (.single g) width).map MultiRoot.first

private theorem result (o : Optimizer) (sources : Schemas) (g out : MultiRoot)
    (width : Option Nat) (h : o.checked sources g width = some out) :
    ∃ s, MultiRoot.validate sources g = some s ∧ MultiRoot.validate sources out = some s ∧
      out = optimize (admissibleCost o sources s g) g o.passes width ∧
      o.objective out ≤ o.objective g := by
  obtain ⟨s, hg, rfl⟩ := Option.map_eq_some_iff.mp h
  have hc := optimize_le (admissibleCost o sources s g) g o.passes width
  generalize he : optimize (admissibleCost o sources s g) g o.passes width = u at hc ⊢
  simp only [admissibleCost, hg, if_true] at hc
  split at hc
  · next hu =>
      exact ⟨s, hg, hu, he.symm, hc⟩
  · omega

theorem checked_sound (o : Optimizer) (sources : Schemas) (g out : MultiRoot)
    (width : Option Nat) (h : o.checked sources g width = some out) :
    MultiRoot.Equivalent out g ∧ ∃ schema, MultiRoot.validate sources g = some schema ∧
      MultiRoot.validate sources out = some schema := by
  obtain ⟨s, hg, hu, rfl, _⟩ := result o sources g out width h
  exact ⟨fun db => optimize_sound _ _ _ _ db, s, hg, hu⟩

theorem checked_valid (o : Optimizer) (sources : Schemas) (g out : MultiRoot)
    (width : Option Nat) (h : o.checked sources g width = some out) : out.valid := by
  obtain ⟨_, _, hu, _⟩ := result o sources g out width h
  exact MultiRoot.validate_valid hu

theorem checked_reachable (o : Optimizer) (sources : Schemas) (g out : MultiRoot)
    (width : Option Nat) (h : o.checked sources g width = some out) :
    Reachable o.passes g out := by
  obtain ⟨_, _, _, rfl, _⟩ := result o sources g out width h
  exact optimize_mem _ _ _ _

theorem checked_le (o : Optimizer) (sources : Schemas) (g out : MultiRoot)
    (width : Option Nat) (h : o.checked sources g width = some out) :
    o.objective out ≤ o.objective g := by
  obtain ⟨_, _, _, _, hc⟩ := result o sources g out width h
  exact hc

theorem checked_optimal_of_fits (o : Optimizer) (sources : Schemas) (g out u : MultiRoot)
    (width : Nat) (h : o.checked sources g (some width) = some out)
    (fits : DP.ExactFrontierFits width (o.passes.map MultiRoot.step) [g])
    (path : Reachable o.passes g u) (schema : MultiRoot.validate sources u = MultiRoot.validate sources g) :
    o.objective out ≤ o.objective u := by
  obtain ⟨s, hg, hu, eq, _⟩ := result o sources g out _ h
  have hc := DP.solve_optimal_of_fits (admissibleCost o sources s g) width _ _ u fits path
  unfold optimize at eq
  rw [← eq] at hc
  simpa only [admissibleCost, hu, schema, hg, if_true] using hc

theorem checked_optimal (o : Optimizer) (sources : Schemas) (g out u : MultiRoot)
    (h : o.checked sources g = some out) (path : Reachable o.passes g u)
    (schema : MultiRoot.validate sources u = MultiRoot.validate sources g) :
    o.objective out ≤ o.objective u := by
  obtain ⟨s, hg, hu, eq, _⟩ := result o sources g out none h
  have hc := optimal (admissibleCost o sources s g) g u o.passes path
  rw [← eq] at hc
  simpa only [admissibleCost, hu, schema, hg, if_true] using hc

theorem checked_exact_le_bounded (o : Optimizer) (sources : Schemas) (g best beam : MultiRoot)
    (width : Nat) (he : o.checked sources g = some best)
    (hb : o.checked sources g (some width) = some beam) :
    o.objective best ≤ o.objective beam := by
  obtain ⟨_, _, hg, hu⟩ := checked_sound o sources g beam _ hb
  exact checked_optimal o sources g best beam he (checked_reachable o sources g beam _ hb)
    (hu.trans hg.symm)

end SummonDB.Optimizer
