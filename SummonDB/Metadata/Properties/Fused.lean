import SummonDB.Metadata.Properties.Equivalence
import SummonDB.Metadata.Cache.Refresh
import SummonDB.Metadata.Cardinality
import SummonDB.Metadata.Facts

namespace SummonDB.DAG

/-!
# Fused Relational Facts Property

Combines cardinality bounds, row width, row predicates, duplicate-freedom, non-null columns,
strict candidate keys, equality classes, and functional dependencies into a single bottom-up
`Property` pass so `Analysis` and `ConstrainedAnalysis` never require a second full DAG traversal.
-/

/-- Certified structural and relational facts derived per DAG node in a single pass. -/
structure RelationalFacts where
  nonNull : NonNullCols := []
  keys : KeySet := []
  eqClasses : EqClasses := []
  fds : FDSet := []
  deriving Repr, DecidableEq, Inhabited

def RelationalFacts.holds (rf : RelationalFacts) (t : Table) : Prop :=
  rf.nonNull.holds t ∧ rf.keys.holds t ∧ rf.eqClasses.holds t ∧ rf.fds.holds t

/-- Single-pass fused property payload for `Analysis` and `ConstrainedAnalysis`. -/
abbrev FusedFacts := CardBound × Option Nat × Option Pred × Bool × RelationalFacts

/-- Single-pass transfer deriving all certified facts together, sharing certified row widths
across non-null, key, equality-class, and functional-dependency transfers. -/
def fusedFactsProperty (cs : TableConstraints := TableConstraints.none) : Property FusedFacts where
  derive get n :=
    let getC := fun i => (get i).1
    let getW := fun i => (get i).2.1
    let getP := fun i => (get i).2.2.1
    let getD := fun i => (get i).2.2.2.1
    let getN := fun i => (get i).2.2.2.2.nonNull
    let getK := fun i => (get i).2.2.2.2.keys
    let getE := fun i => (get i).2.2.2.2.eqClasses
    let getF := fun i => (get i).2.2.2.2.fds
    ( (cardProperty cs.bounds).derive getC n,
      rowWidthProperty.derive getW n,
      rowPredProperty.derive getP n,
      nodupTableProperty.derive getD n,
      { nonNull := nonNullStep cs getW getN n
        keys := keysStep cs getW getN getK n
        eqClasses := eqClassStep getW getE n
        fds := fdStep cs getW getF n } )
  requires := cs.holds
  holds entry t :=
    (cardProperty cs.bounds).holds entry.1 t ∧
    rowWidthProperty.holds entry.2.1 t ∧
    rowPredProperty.holds entry.2.2.1 t ∧
    nodupTableProperty.holds entry.2.2.2.1 t ∧
    entry.2.2.2.2.holds t
  empty := by
    refine ⟨(cardProperty cs.bounds).empty, rowWidthProperty.empty,
      rowPredProperty.empty, nodupTableProperty.empty, ?_, ?_, ?_, ?_⟩
    all_goals intro _ h; cases h
  sound db hcs a b hab n := by
    have hC : ∀ i, (cardProperty cs.bounds).holds (a i).1 (b i) := fun i => (hab i).1
    have hW : ∀ i, rowWidthProperty.holds (a i).2.1 (b i) := fun i => (hab i).2.1
    have hP : ∀ i, rowPredProperty.holds (a i).2.2.1 (b i) := fun i => (hab i).2.2.1
    have hD : ∀ i, nodupTableProperty.holds (a i).2.2.2.1 (b i) := fun i => (hab i).2.2.2.1
    have hN : ∀ i, (a i).2.2.2.2.nonNull.holds (b i) := fun i => (hab i).2.2.2.2.1
    have hK : ∀ i, (a i).2.2.2.2.keys.holds (b i) := fun i => (hab i).2.2.2.2.2.1
    have hE : ∀ i, (a i).2.2.2.2.eqClasses.holds (b i) := fun i => (hab i).2.2.2.2.2.2.1
    have hF : ∀ i, (a i).2.2.2.2.fds.holds (b i) := fun i => (hab i).2.2.2.2.2.2.2
    refine ⟨(cardProperty cs.bounds).sound db hcs.1 _ b hC n,
      rowWidthProperty.sound db trivial _ b hW n,
      rowPredProperty.sound db trivial _ b hP n,
      nodupTableProperty.sound db trivial _ b hD n,
      ⟨nonNullStep_sound cs db hcs _ _ b hW hN n,
       keysStep_sound cs db hcs _ _ _ b hW hN hK n,
       eqClassStep_sound db _ _ b hW hE n,
       fdStep_sound cs db hcs _ _ b hW hF n⟩⟩

/-- Number of node transfer evaluations performed by `tabulate` on a graph `g`. -/
def Transfer.buildSteps (g : Graph) : Nat := g.length

/-- Number of node transfer evaluations performed by `Transfer.refresh` from `g` to `u`. -/
def Transfer.refreshSteps (g u : Graph) : Nat := u.length - Transfer.sharedLength g u

theorem Transfer.refreshSteps_le_buildSteps (g u : Graph) :
    Transfer.refreshSteps g u ≤ Transfer.buildSteps u :=
  Nat.sub_le _ _

/-- Number of node evaluations for `k` independent bottom-up traversals vs 1 combined traversal. -/
def Transfer.independentSteps (k : Nat) (g : Graph) : Nat := k * g.length

theorem Transfer.combined_le_independent {k : Nat} (hk : 1 ≤ k) (g : Graph) :
    Transfer.buildSteps g ≤ Transfer.independentSteps k g := by
  simpa [Transfer.buildSteps, Transfer.independentSteps] using Nat.mul_le_mul_right g.length hk

end SummonDB.DAG
