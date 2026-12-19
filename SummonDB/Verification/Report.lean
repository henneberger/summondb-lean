import SummonDB.Search.Certificate
import SummonDB.Verification.Path

namespace SummonDB.DAG

/-- Execute up to `maxSteps` passes on DAG `g` via the single `DP.states` / `DP.solve` engine,
    returning frontier measurements and a completeness/bound certificate. -/
def searchPrefix (c : MultiRoot → Nat) (g : MultiRoot) (rs : List Pass)
    (width : Option Nat := none) (maxSteps : Nat := rs.length)
    (lb : Option (List (MultiRoot → MultiRoot) → MultiRoot → Nat) := none) : DP.RunResult MultiRoot :=
  DP.runPrefix c (rs.map MultiRoot.step) g width maxSteps lb

/-- Execute the full pass schedule `rs` on DAG `g` with frontier measurements and a completeness
    certificate via `DP.states` / `DP.solve`. -/
def search (c : MultiRoot → Nat) (g : MultiRoot) (rs : List Pass)
    (width : Option Nat := none)
    (lb : Option (List (MultiRoot → MultiRoot) → MultiRoot → Nat) := none) : DP.RunResult MultiRoot :=
  DP.run c (rs.map MultiRoot.step) g width lb

theorem searchPrefix_plan_eq_solve (c : MultiRoot → Nat) (g : MultiRoot) (rs : List Pass)
    (width : Option Nat) (k : Nat) (lb : Option (List (MultiRoot → MultiRoot) → MultiRoot → Nat)) :
    (searchPrefix c g rs width k lb).plan = DP.solve c ((rs.take k).map MultiRoot.step) g width := by
  unfold searchPrefix
  rw [DP.runPrefix_plan, List.map_take]

theorem search_plan_eq_solve (c : MultiRoot → Nat) (g : MultiRoot) (rs : List Pass)
    (width : Option Nat) (lb : Option (List (MultiRoot → MultiRoot) → MultiRoot → Nat)) :
    (search c g rs width lb).plan = DP.solve c (rs.map MultiRoot.step) g width :=
  DP.run_plan c (rs.map MultiRoot.step) g width lb

theorem search_reachable (c : MultiRoot → Nat) (g : MultiRoot) (rs : List Pass)
    (width : Option Nat) (lb : Option (List (MultiRoot → MultiRoot) → MultiRoot → Nat)) :
    Reachable rs g (search c g rs width lb).plan :=
  DP.runPrefix_mem c (rs.map MultiRoot.step) g width (rs.map MultiRoot.step).length lb

theorem search_sound (c : MultiRoot → Nat) (g : MultiRoot) (rs : List Pass)
    (width : Option Nat) (lb : Option (List (MultiRoot → MultiRoot) → MultiRoot → Nat))
    (db : DB) : MultiRoot.eval db (search c g rs width lb).plan = MultiRoot.eval db g :=
  (path_correct rs g _ (search_reachable c g rs width lb)).1 db

theorem search_valid (c : MultiRoot → Nat) (g : MultiRoot) (rs : List Pass)
    (width : Option Nat) (lb : Option (List (MultiRoot → MultiRoot) → MultiRoot → Nat))
    (hg : MultiRoot.valid g) : MultiRoot.valid (search c g rs width lb).plan :=
  (path_correct rs g _ (search_reachable c g rs width lb)).2 hg

theorem search_le_input (c : MultiRoot → Nat) (g : MultiRoot) (rs : List Pass)
    (width : Option Nat) (lb : Option (List (MultiRoot → MultiRoot) → MultiRoot → Nat)) :
    c (search c g rs width lb).plan ≤ c g := by
  have := DP.runPrefix_le_input c (rs.map MultiRoot.step) g width (rs.map MultiRoot.step).length lb
  rwa [DP.runPrefix_cost] at this

theorem search_complete_iff_fits (c : MultiRoot → Nat) (g : MultiRoot) (rs : List Pass) (w : Nat)
    (lb : Option (List (MultiRoot → MultiRoot) → MultiRoot → Nat)) :
    (search c g rs (some w) lb).certificate.complete = true ↔
      DP.ExactFrontierFits w (rs.map MultiRoot.step) [g] :=
  DP.run_complete_iff_fits c (rs.map MultiRoot.step) g w lb

theorem searchPrefix_reachable (c : MultiRoot → Nat) (g : MultiRoot) (rs : List Pass)
    (width : Option Nat) (k : Nat) (lb : Option (List (MultiRoot → MultiRoot) → MultiRoot → Nat)) :
    Reachable rs g (searchPrefix c g rs width k lb).plan :=
  DP.runPrefix_mem c (rs.map MultiRoot.step) g width k lb

theorem searchPrefix_sound (c : MultiRoot → Nat) (g : MultiRoot) (rs : List Pass)
    (width : Option Nat) (k : Nat) (lb : Option (List (MultiRoot → MultiRoot) → MultiRoot → Nat))
    (db : DB) : MultiRoot.eval db (searchPrefix c g rs width k lb).plan = MultiRoot.eval db g :=
  (path_correct rs g _ (searchPrefix_reachable c g rs width k lb)).1 db

theorem searchPrefix_valid (c : MultiRoot → Nat) (g : MultiRoot) (rs : List Pass)
    (width : Option Nat) (k : Nat) (lb : Option (List (MultiRoot → MultiRoot) → MultiRoot → Nat))
    (hg : MultiRoot.valid g) : MultiRoot.valid (searchPrefix c g rs width k lb).plan :=
  (path_correct rs g _ (searchPrefix_reachable c g rs width k lb)).2 hg

theorem searchPrefix_le_input (c : MultiRoot → Nat) (g : MultiRoot) (rs : List Pass)
    (width : Option Nat) (k : Nat) (lb : Option (List (MultiRoot → MultiRoot) → MultiRoot → Nat)) :
    c (searchPrefix c g rs width k lb).plan ≤ c g := by
  have := DP.runPrefix_le_input c (rs.map MultiRoot.step) g width k lb
  rwa [DP.runPrefix_cost] at this

theorem searchPrefix_mono (c : MultiRoot → Nat) (g : MultiRoot) (rs : List Pass)
    (width : Option Nat) (lb : Option (List (MultiRoot → MultiRoot) → MultiRoot → Nat))
    {k₁ k₂ : Nat} (hk : k₁ ≤ k₂) :
    c (searchPrefix c g rs width k₂ lb).plan ≤ c (searchPrefix c g rs width k₁ lb).plan := by
  have := DP.runPrefix_mono c (rs.map MultiRoot.step) g width lb hk
  rwa [DP.runPrefix_cost, DP.runPrefix_cost] at this

theorem search_complete_optimal (c : MultiRoot → Nat) (g u : MultiRoot) (rs : List Pass)
    (width : Option Nat) (lb : Option (List (MultiRoot → MultiRoot) → MultiRoot → Nat))
    (hc : (search c g rs width lb).certificate.complete = true) (h : Reachable rs g u) :
    c (search c g rs width lb).plan ≤ c u := by
  have := DP.run_complete_optimal c (rs.map MultiRoot.step) g u width lb hc h
  rwa [DP.run_cost, ← search_plan_eq_solve c g rs width lb] at this

theorem search_complete_eq_exact_cost (c : MultiRoot → Nat) (g : MultiRoot) (rs : List Pass)
    (width : Option Nat) (lb : Option (List (MultiRoot → MultiRoot) → MultiRoot → Nat))
    (hc : (search c g rs width lb).certificate.complete = true) :
    c (DP.solve c (rs.map MultiRoot.step) g width) = c (DP.solve c (rs.map MultiRoot.step) g none) :=
  DP.run_complete_eq_exact_cost c (rs.map MultiRoot.step) g width lb hc

theorem search_fits_eq_exact_cost (c : MultiRoot → Nat) (g : MultiRoot) (rs : List Pass) (w : Nat)
    (hfit : DP.ExactFrontierFits w (rs.map MultiRoot.step) [g]) :
    c (DP.solve c (rs.map MultiRoot.step) g (some w)) = c (DP.solve c (rs.map MultiRoot.step) g none) :=
  DP.solve_cost_eq_exact_of_fits c w (rs.map MultiRoot.step) g hfit

theorem searchPrefix_lowerBound_sound (c : MultiRoot → Nat) (g : MultiRoot) (rs : List Pass)
    (width : Option Nat) (k : Nat) (lb : Option (List (MultiRoot → MultiRoot) → MultiRoot → Nat))
    (hlb : ∀ bound, lb = some bound → DP.AdmissibleBound c bound)
    {lo : Nat} (hlo : (searchPrefix c g rs width k lb).certificate.lowerBound = some lo) :
    ∀ u, Reachable rs g u → lo ≤ c u :=
  DP.runPrefix_lowerBound_sound c (rs.map MultiRoot.step) g width k lb hlb hlo

end SummonDB.DAG
