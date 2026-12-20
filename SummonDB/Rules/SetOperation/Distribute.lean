import SummonDB.Rewrite.Expansion
import SummonDB.DAG.Inputs
import SummonDB.Metadata.Facts
import SummonDB.Metadata.Iteration

namespace SummonDB.DAG

def distributiveJoin : JoinKind → Bool
  | .inner | .semi | .anti | .left _ => true
  | _ => false

theorem joinRows_union_left (k : JoinKind) (hk : distributiveJoin k = true) (p : Pred)
    (a b c : Table) : joinRows k p (a ++ b) c = joinRows k p a c ++ joinRows k p b c := by
  cases k <;> simp_all [distributiveJoin, joinRows, List.flatMap_append, List.filter_append]

def joinDistributeRule : Expansion where
  apply g n := match n with
    | .join k p i j =>
      if distributiveJoin k then
        match prior g i with
        | .union true a b =>
          ⟨[.union true 0 1, .join k p (a+1) (j+1), .join k p b j], 0⟩
        | _ => .keep n
      else .keep n
    | _ => .keep n
  sound db g n := by
    cases n with
    | join k p i j =>
      dsimp only
      split
      · next hk =>
        split
        · next a b hi =>
          change joinRows k p (read (tables db g) a) (read (tables db g) j) ++
            joinRows k p (read (tables db g) b) (read (tables db g) j) =
            joinRows k p (read (tables db g) i) (read (tables db g) j)
          rw [← prior_exec db g i, hi, ← joinRows_union_left k hk]
          rfl
        · rfl
      · rfl
    | _ => rfl

private inductive DisjointBranch
  | vals (s : Schema) (rows : Table)
  | filt (p : Pred) (a : Nat)
  | other

private def classifyDisjoint : Node → DisjointBranch
  | .values s rows => .vals s rows
  | .filter p a => .filt p a
  | _ => .other

private theorem classifyDisjoint_vals {n : Node} {s : Schema} {rows : Table}
    (h : classifyDisjoint n = .vals s rows) : n = .values s rows := by
  cases n with
  | values _ _ => cases h; rfl
  | _ => cases h

private theorem classifyDisjoint_filt {n : Node} {p : Pred} {a : Nat}
    (h : classifyDisjoint n = .filt p a) : n = .filter p a := by
  cases n with
  | filter _ _ => cases h; rfl
  | _ => cases h

private def disjointBranches (g : Graph) (i j : Nat) : Bool :=
  match classifyDisjoint (prior g i), classifyDisjoint (prior g j) with
  | .vals _ a, .vals _ b => (a ++ b).eraseDups == a ++ b
  | .filt p _, .filt q _ =>
    (q == .neg p || p == .neg q) &&
      read (tabulate nodupTableProperty.derive g) i &&
      read (tabulate nodupTableProperty.derive g) j
  | _, _ => false

theorem disjointBranches_sound (db : DB) (g : Graph) (i j : Nat)
    (h : disjointBranches g i j = true) :
    (read (tables db g) i ++ read (tables db g) j).eraseDups =
      read (tables db g) i ++ read (tables db g) j := by
  unfold disjointBranches at h
  split at h
  · next _ a _ b hi hj =>
      rw [← prior_exec db g i, ← prior_exec db g j,
        classifyDisjoint_vals hi, classifyDisjoint_vals hj]
      exact eq_of_beq h
  · next p a q b hi hj =>
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
      apply eraseDups_eq_self_of_nodup
      refine List.nodup_append.mpr ⟨nodupTableProperty.correct db trivial g i h.1.2,
        nodupTableProperty.correct db trivial g j h.2, ?_⟩
      rw [← prior_exec db g i, ← prior_exec db g j,
        classifyDisjoint_filt hi, classifyDisjoint_filt hj]
      intro r hr hs
      have hp := (List.mem_filter.mp hr).2
      have hq := (List.mem_filter.mp hs).2
      rcases h.1.1 with rfl | rfl
      · simp only [test, Pred.eval] at hp hq
        cases he : p.eval r <;> simp [he, Truth.accept, Truth.neg] at hp hq
        simp_all
      · simp only [test, Pred.eval] at hp hq
        cases he : q.eval r <;> simp [he, Truth.accept, Truth.neg] at hp hq
        simp_all
  · contradiction

def unionDistinctRule : Expansion where
  apply g n := match n with
    | .union false i j => if disjointBranches g i j then .keep (.union true i j) else .keep n
    | _ => .keep n
  sound db g n := by
    cases n with
    | union all i j =>
      cases all
      · dsimp only
        split
        · next h => exact (disjointBranches_sound db g i j h).symm
        · rfl
      · rfl
    | _ => rfl

end SummonDB.DAG
