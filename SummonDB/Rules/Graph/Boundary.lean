import SummonDB.Rules.Graph.Pruning
import SummonDB.Rules.Recursion.Laws
import SummonDB.DAG.Inputs

namespace SummonDB.Rules.Graph.Boundary
open SummonDB.DAG Pruning

/-- Bind the invariant start key once, before traversal. Duplicate demand keys
do not duplicate paths and NULL demand keys cannot match through SQL equality. -/
theorem bindBefore (s : Iteration) (c w : Nat) (hlen : s.project.length = w)
    (hc : c < w) (hkey : s.project[c]? = some (.col c)) (seed edges demand : Table)
    (hw : ∀ r ∈ seed, r.length = w) :
    let p := Pred.eq (.col c) (.col w)
    joinRows .semi p (s.run seed edges) demand =
      s.run (joinRows .semi p seed demand) edges := by
  let allowed := fun a : Row =>
    !(demand.filter fun b => test (.eq (.col c) (.col w)) (a ++ b)).isEmpty
  apply Recursion.Iteration.run_filter_stable s allowed w hlen _ seed edges hw
  intro a b ha
  let out := SummonDB.project s.project (a ++ b)
  have ho : out.length = w := by simp [out, SummonDB.project, hlen]
  have eq : Row.atCol out c = Row.atCol a c := by
    simp [out, Row.atCol, SummonDB.project, List.getElem?_map, hkey, Expr.eval,
      List.getElem?_append_left (show c < a.length by omega)]
  unfold allowed
  congr 2
  apply List.filter_congr
  intro d _
  have key (x : Row) (hx : x.length = w) :
      Row.atCol (x ++ d) c = Row.atCol x c ∧ Row.atCol (x ++ d) w = Row.atCol d 0 := by
    simp [Row.atCol, List.getElem?_append_left (show c < x.length by omega),
      List.getElem?_append_right (show x.length ≤ w by omega), hx]
  simp only [test, Pred.eval, Expr.eval]
  rw [(key out ho).1, (key out ho).2, (key a ha).1, (key a ha).2, eq]

def magicSets : Expansion where
  apply g n := match n with
    | .join .semi (.eq (.col c) (.col w)) k d =>
      match prior g k with
      | .repeatUnion s i j =>
        if s.project.length = w ∧ c < w ∧ s.project[c]? = some (.col c) ∧
            read (tabulate rowWidthProperty.derive g) i = some w then
          ⟨[.repeatUnion s 0 (j+1), .join .semi (.eq (.col c) (.col w)) i d], 0⟩
        else .keep n
      | _ => .keep n
    | _ => .keep n
  sound := by
    intro db g n
    split
    · next c w k d =>
      split
      · next s i j hk =>
        split
        · next h =>
          obtain ⟨hlen, hc, hkey, hw⟩ := h
          simp only [Replacement.result, List.cons_append, List.nil_append, tables_cons,
            read_cons, Node.exec]
          rw [← prior_exec db g k, hk, Node.exec]
          exact (bindBefore s c w hlen hc hkey _ (read (tables db g) j) (read (tables db g) d)
            (rowWidthProperty.correct db trivial g i w hw)).symm
        · rfl
      · rfl
    · rfl

private def newBoundary (g : Graph) (i : Nat) (p : Pred) : Bool :=
  match prior g i with
  | .filter q _ => !conjunctsEntail q p
  | _ => true

/-- Copy a terminal constraint to the initial boundary of a quantified
pattern when it guards every outgoing hop. Keep the terminal check, since
a final step may produce a row that is ineligible for further expansion. -/
def copyBoundary : Expansion where
  apply g n := match n with
    | .calc p es k =>
      match prior g k with
      | .repeatUnion s i j =>
        let w := s.project.length
        if s.limit > 0 ∧ newBoundary g i p ∧ predColsBelow w p ∧
            conjunctsEntail s.condition p ∧ read (tabulate rowWidthProperty.derive g) i = some w then
          ⟨[.calc p es 0, .repeatUnion s 0 (j+1), .filter p i], 0⟩
        else .keep n
      | _ => .keep n
    | _ => .keep n
  sound := by
    intro db g n
    split
    · next p es k =>
      split
      · next s i j hk =>
        dsimp only
        split
        · next h =>
          obtain ⟨_, _, cols, entail, hw⟩ := h
          simp only [Replacement.result, List.cons_append, List.nil_append, tables_cons,
            read_cons, Node.exec]
          rw [← prior_exec db g k, hk, Node.exec]
          exact congrArg (List.map (SummonDB.project es))
            (filter_iteration_run_seed_prune s p s.project.length cols entail _ (read (tables db g) j)
              (rowWidthProperty.correct db trivial g i _ hw) rfl)
        · rfl
      · rfl
    · rfl

/-- The output type tags of a step cannot be the source tags of any step.
This also handles NULL and contradictory guards through the predicate prover. -/
private def terminal (s : Iteration) : Bool :=
  match rowPredProperty.derive (fun _ => none) (.project s.project 0) with
  | some p => predColsBelow s.project.length p && predUnsatisfiable (.and p s.condition)
  | none => false

private theorem terminal_false (s : Iteration) (h : terminal s) (x y : Row) :
    test s.condition (SummonDB.project s.project x ++ y) = false := by
  unfold terminal at h
  split at h
  · next p hp =>
    simp only [Bool.and_eq_true] at h
    have fact : test p (SummonDB.project s.project x) = true :=
      rowPredProperty.sound (fun _ => []) trivial (fun _ => none) (fun _ => [x])
        (fun _ _ he => by cases he) (.project s.project 0) p hp _ (List.mem_cons_self ..)
    have hw : (SummonDB.project s.project x).length = s.project.length := by simp [SummonDB.project]
    have keep : test p (SummonDB.project s.project x ++ y) = true := by
      unfold test at fact ⊢
      rw [pred_eval_append_left _ _ p (hw ▸ h.1), fact]
    have hu := predUnsatisfiable_sound _ h.2 (SummonDB.project s.project x ++ y)
    rwa [test_and, keep, Bool.true_and] at hu
  · cases h

theorem capTerminal (s : Iteration) (ht : terminal s) (h : 1 < s.limit) (seed edges : Table) :
    ({s with limit := 1} : Iteration).run seed edges = s.run seed edges := by
  let step := fun d => (joinRows .inner s.condition d edges).map (SummonDB.project s.project)
  have stop (d t : Table) (hd : ∀ x ∈ d, x ∈ step t) : step d = [] := by
    suffices eq : joinRows .inner s.condition d edges = [] by simp [step, eq]
    apply List.filter_eq_nil_iff.mpr
    intro z hz
    obtain ⟨a, ha, hz⟩ := List.mem_flatMap.mp hz
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hz
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp (hd a ha)
    rw [terminal_false s ht x b]; decide
  suffices go : ∀ (acc d : Table) (n : Nat),
      iterateRows.go s.all step acc d 1 = iterateRows.go s.all step acc d (n+2) by
    unfold Iteration.run iterateRows
    rw [show s.limit = s.limit - 2 + 2 by omega]
    exact go _ _ _
  intro acc d n
  let fresh := if s.all then step d else (step d).eraseDups.filter (!acc.contains ·)
  have hf : step fresh = [] := by
    apply stop fresh d
    intro x hx
    unfold fresh at hx
    split at hx
    · exact hx
    · exact SetEq.mem_eraseDups.mp (List.mem_filter.mp hx).1
  have done : iterateRows.go s.all step (acc ++ fresh) fresh (n+1) = acc ++ fresh := by
    rw [iterateRows.go]
    split
    · rfl
    · dsimp only
      rw [hf]
      have hn : (if s.all then ([] : Table) else ([] : Table).eraseDups.filter
          (!(acc ++ fresh).contains ·)) = [] := by split <;> rfl
      rw [hn, List.append_nil, Recursion.iterateRows_go_nil_delta]
  conv => lhs; rw [iterateRows.go]
  conv => rhs; rw [iterateRows.go]
  split
  · rfl
  · exact done.symm

def schemaReduce : Expansion where
  apply _ n := match n with
    | .repeatUnion s i j =>
      if 1 < s.limit ∧ terminal s then .keep (.repeatUnion {s with limit := 1} i j)
      else .keep n
    | _ => .keep n
  sound := by
    intro db g n
    split
    · next s i j =>
      split
      · next h => exact capTerminal s h.2 h.1 (read (tables db g) i) (read (tables db g) j)
      · rfl
    · rfl

end SummonDB.Rules.Graph.Boundary
