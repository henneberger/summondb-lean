import SummonDB.DAG.Reuse.Transport
import SummonDB.DAG.Compaction.Dense
import SummonDB.DAG.Dependencies.Unaffected
import SummonDB.Metadata.Properties.Fused
import SummonDB.Metadata.Schema.Transport

namespace SummonDB.DAG

/-!
# Reference-Respecting Metadata Transfers

Certifies that schema inference and every fused metadata transfer respect `Node.mapRefs` and
depend only on `Node.refs`. This unlocks `tabulateReuse`, `findReuseMap`, compaction transport,
`Expansion.rebuild` transport, and unaffected-node invariance for `Analysis` and
`ConstrainedAnalysis`.
-/

theorem Transfer.pair_refRespecting {α β : Type}
    {p : Transfer α} {q : Transfer β}
    (hp : RefRespecting p) (hq : RefRespecting q) :
    RefRespecting (Transfer.pair p q) where
  mapRefs get f n := by
    simp only [Transfer.pair]
    exact Prod.ext (hp.mapRefs (Prod.fst ∘ get) f n) (hq.mapRefs (Prod.snd ∘ get) f n)
  congr get₁ get₂ n h := by
    simp only [Transfer.pair]
    exact Prod.ext
      (hp.congr (Prod.fst ∘ get₁) (Prod.fst ∘ get₂) n fun r hr => congrArg Prod.fst (h r hr))
      (hq.congr (Prod.snd ∘ get₁) (Prod.snd ∘ get₂) n fun r hr => congrArg Prod.snd (h r hr))

theorem refRespecting_schema (sources : Schemas) : RefRespecting (Node.schema sources) where
  mapRefs get f n := by
    cases n with
    | tableFunctionScan fn => cases fn <;> rfl
    | _ => rfl
  congr get₁ get₂ n h := Node.schema_congr sources n get₁ get₂ h

theorem refRespecting_cardBound (bounds : TableBounds) :
    RefRespecting (Node.cardBound bounds) where
  mapRefs get f n := by cases n <;> rfl
  congr get₁ get₂ n h := by
    cases n <;> simp only [Node.refs, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq] at h <;>
      dsimp only [Node.cardBound]
    all_goals first | rfl | rw [h] | rw [h.1, h.2]

theorem refRespecting_rowWidth : RefRespecting rowWidthProperty.derive where
  mapRefs get f n := by cases n <;> rfl
  congr get₁ get₂ n h := by
    cases n <;> simp only [Node.refs, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq] at h <;>
      dsimp only [rowWidthProperty]
    all_goals first | rfl | rw [h] | rw [h.1, h.2] | rw [h.1]

theorem refRespecting_rowPred : RefRespecting rowPredProperty.derive where
  mapRefs get f n := by
    cases n with
    | join k _ _ _ => cases k <;> rfl
    | correlate k _ _ _ _ => cases k <;> rfl
    | _ => rfl
  congr get₁ get₂ n h := by
    cases n with
    | join k _ _ _ =>
      simp only [Node.refs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq] at h
      cases k <;> simp [rowPredProperty, h.1]
    | correlate k _ _ _ _ =>
      simp only [Node.refs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq] at h
      cases k <;> simp [rowPredProperty, h.1]
    | _ =>
      simp only [Node.refs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq] at h
      dsimp only [rowPredProperty]
      try (first | rfl | rw [h] | rw [h.1, h.2] | rw [h.1])

theorem refRespecting_nodupTable : RefRespecting nodupTableProperty.derive where
  mapRefs get f n := by
    cases n with
    | union all _ _ | intersect all _ _ | minus all _ _ => cases all <;> rfl
    | join k _ _ _ => cases k <;> rfl
    | correlate k _ _ _ _ => cases k <;> rfl
    | _ => rfl
  congr get₁ get₂ n h := by
    cases n with
    | union all _ _ | intersect all _ _ | minus all _ _ =>
      simp only [Node.refs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq] at h
      cases all <;> simp [nodupTableProperty, h.1]
    | join k _ _ _ =>
      simp only [Node.refs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq] at h
      cases k <;> simp [nodupTableProperty, h.1]
    | correlate k _ _ _ _ =>
      simp only [Node.refs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq] at h
      cases k <;> simp [nodupTableProperty, h.1]
    | _ =>
      simp only [Node.refs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq] at h
      dsimp only [nodupTableProperty]
      try (first | rfl | rw [h])

private theorem nonNullStep_mapRefs (cs : TableConstraints)
    (getW : Nat → Option Nat) (getN : Nat → NonNullCols) (f : Nat → Nat) (n : Node) :
    nonNullStep cs getW getN (n.mapRefs f) = nonNullStep cs (getW ∘ f) (getN ∘ f) n := by
  cases n <;> rfl

private theorem nonNullStep_congr (cs : TableConstraints)
    (getW₁ getW₂ : Nat → Option Nat) (getN₁ getN₂ : Nat → NonNullCols) (n : Node)
    (hW : ∀ r ∈ n.refs, getW₁ r = getW₂ r)
    (hN : ∀ r ∈ n.refs, getN₁ r = getN₂ r) :
    nonNullStep cs getW₁ getN₁ n = nonNullStep cs getW₂ getN₂ n := by
  cases n <;> simp only [Node.refs, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq] at hW hN <;>
    dsimp only [nonNullStep]
  all_goals first | rfl | rw [hW, hN] | rw [hN] | rw [hW.1, hN.1, hN.2] | rw [hN.1, hN.2] | rw [hN.1]

private theorem keysStep_mapRefs (cs : TableConstraints)
    (getW : Nat → Option Nat) (getN : Nat → NonNullCols) (getK : Nat → KeySet)
    (f : Nat → Nat) (n : Node) :
    keysStep cs getW getN getK (n.mapRefs f) =
      keysStep cs (getW ∘ f) (getN ∘ f) (getK ∘ f) n := by
  cases n with
  | tableFunctionScan fn => cases fn <;> rfl
  | union all _ _ => cases all <;> rfl
  | _ => rfl

private theorem keysStep_congr (cs : TableConstraints)
    (getW₁ getW₂ : Nat → Option Nat) (getN₁ getN₂ : Nat → NonNullCols)
    (getK₁ getK₂ : Nat → KeySet) (n : Node)
    (hW : ∀ r ∈ n.refs, getW₁ r = getW₂ r)
    (hN : ∀ r ∈ n.refs, getN₁ r = getN₂ r)
    (hK : ∀ r ∈ n.refs, getK₁ r = getK₂ r) :
    keysStep cs getW₁ getN₁ getK₁ n = keysStep cs getW₂ getN₂ getK₂ n := by
  cases n with
  | tableFunctionScan fn => cases fn <;> rfl
  | union all _ _ =>
    simp only [Node.refs, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq] at hW hN hK
    cases all <;> simp [keysStep, hW.1, hW.2]
  | _ =>
    simp only [Node.refs, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq] at hW hN hK
    dsimp only [keysStep]
    try (first | rfl | rw [hK] | rw [hW.1, hK.1, hK.2] | rw [hW.1, hK.1])

private theorem eqClassStep_mapRefs
    (getW : Nat → Option Nat) (getE : Nat → EqClasses) (f : Nat → Nat) (n : Node) :
    eqClassStep getW getE (n.mapRefs f) = eqClassStep (getW ∘ f) (getE ∘ f) n := by
  cases n <;> rfl

private theorem eqClassStep_congr
    (getW₁ getW₂ : Nat → Option Nat) (getE₁ getE₂ : Nat → EqClasses) (n : Node)
    (hW : ∀ r ∈ n.refs, getW₁ r = getW₂ r)
    (hE : ∀ r ∈ n.refs, getE₁ r = getE₂ r) :
    eqClassStep getW₁ getE₁ n = eqClassStep getW₂ getE₂ n := by
  cases n <;> simp only [Node.refs, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq] at hW hE <;>
    dsimp only [eqClassStep]
  all_goals first | rfl | rw [hE] | rw [hW.1, hE.1, hE.2] | rw [hE.1]

private theorem fdStep_mapRefs (cs : TableConstraints)
    (getW : Nat → Option Nat) (getF : Nat → FDSet) (f : Nat → Nat) (n : Node) :
    fdStep cs getW getF (n.mapRefs f) = fdStep cs (getW ∘ f) (getF ∘ f) n := by
  cases n <;> rfl

private theorem fdStep_congr (cs : TableConstraints)
    (getW₁ getW₂ : Nat → Option Nat) (getF₁ getF₂ : Nat → FDSet) (n : Node)
    (hW : ∀ r ∈ n.refs, getW₁ r = getW₂ r)
    (hF : ∀ r ∈ n.refs, getF₁ r = getF₂ r) :
    fdStep cs getW₁ getF₁ n = fdStep cs getW₂ getF₂ n := by
  cases n <;> simp only [Node.refs, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq] at hW hF <;>
    dsimp only [fdStep]
  all_goals first | rfl | rw [hF] | rw [hW.1, hF.1, hF.2] | rw [hF.1]

theorem refRespecting_fusedFacts (cs : TableConstraints) :
    RefRespecting (fusedFactsProperty cs).derive where
  mapRefs get f n := by
    dsimp only [fusedFactsProperty]
    refine Prod.ext ((refRespecting_cardBound cs.bounds).mapRefs _ f n)
      (Prod.ext (refRespecting_rowWidth.mapRefs _ f n)
        (Prod.ext (refRespecting_rowPred.mapRefs _ f n)
          (Prod.ext (refRespecting_nodupTable.mapRefs _ f n) ?_)))
    dsimp only
    congr 1
    · exact nonNullStep_mapRefs cs _ _ f n
    · exact keysStep_mapRefs cs _ _ _ f n
    · exact eqClassStep_mapRefs _ _ f n
    · exact fdStep_mapRefs cs _ _ f n
  congr get₁ get₂ n h := by
    have hC : ∀ r ∈ n.refs, (get₁ r).1 = (get₂ r).1 := fun r hr => congrArg Prod.fst (h r hr)
    have hW : ∀ r ∈ n.refs, (get₁ r).2.1 = (get₂ r).2.1 := fun r hr => congrArg (fun x => x.2.1) (h r hr)
    have hP : ∀ r ∈ n.refs, (get₁ r).2.2.1 = (get₂ r).2.2.1 := fun r hr => congrArg (fun x => x.2.2.1) (h r hr)
    have hD : ∀ r ∈ n.refs, (get₁ r).2.2.2.1 = (get₂ r).2.2.2.1 := fun r hr => congrArg (fun x => x.2.2.2.1) (h r hr)
    have hN : ∀ r ∈ n.refs, (get₁ r).2.2.2.2.nonNull = (get₂ r).2.2.2.2.nonNull :=
      fun r hr => congrArg (fun x => x.2.2.2.2.nonNull) (h r hr)
    have hK : ∀ r ∈ n.refs, (get₁ r).2.2.2.2.keys = (get₂ r).2.2.2.2.keys :=
      fun r hr => congrArg (fun x => x.2.2.2.2.keys) (h r hr)
    have hE : ∀ r ∈ n.refs, (get₁ r).2.2.2.2.eqClasses = (get₂ r).2.2.2.2.eqClasses :=
      fun r hr => congrArg (fun x => x.2.2.2.2.eqClasses) (h r hr)
    have hF : ∀ r ∈ n.refs, (get₁ r).2.2.2.2.fds = (get₂ r).2.2.2.2.fds :=
      fun r hr => congrArg (fun x => x.2.2.2.2.fds) (h r hr)
    dsimp only [fusedFactsProperty]
    refine Prod.ext ((refRespecting_cardBound cs.bounds).congr _ _ n hC)
      (Prod.ext (refRespecting_rowWidth.congr _ _ n hW)
        (Prod.ext (refRespecting_rowPred.congr _ _ n hP)
          (Prod.ext (refRespecting_nodupTable.congr _ _ n hD) ?_)))
    dsimp only
    congr 1
    · exact nonNullStep_congr cs _ _ _ _ n hW hN
    · exact keysStep_congr cs _ _ _ _ _ _ n hW hN hK
    · exact eqClassStep_congr _ _ _ _ n hW hE
    · exact fdStep_congr cs _ _ _ _ n hW hF

theorem refRespecting_analysisTransfer (sources : Schemas) (cs : TableConstraints) :
    RefRespecting (Transfer.pair (Node.schema sources) (fusedFactsProperty cs).derive) :=
  Transfer.pair_refRespecting (refRespecting_schema sources) (refRespecting_fusedFacts cs)

end SummonDB.DAG
