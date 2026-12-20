import SummonDB.Rules.Graph.Snapshot
import SummonDB.Rules.Graph.BoundedReuse
import SummonDB.Rules.Join.UniqueElim
import SummonDB.Rules.JoinOrder.Algebra
import SummonDB.Metadata.Properties.Keys

namespace SummonDB.Rules.Graph.Frontier
open SummonDB.DAG Snapshot BoundedReuse

/-- Build a distinct, reusable relationship side before frontier iteration.
The first matching edge wins in the same order as the original transition. -/
def invariantBuild : Expansion where
  apply g n := match n with
    | .repeatUnion s i j =>
      match prior g j with
      | .tableSpool _ | .union false .. => .keep n
      | _ =>
        if s.all = false ∧ 1 < s.limit then
          ⟨[.repeatUnion s (i+2) 0, .tableSpool 0, .union false j j], 0⟩
        else .keep n
    | _ => .keep n
  sound := by
    intro db g n
    split
    · next s i j =>
      split
      · rfl
      · rfl
      · split
        · next h =>
          change s.run (read (tables db g) i)
            (read (tables db g) j ++ read (tables db g) j).eraseDups = _
          rw [eraseDups_append_self]
          exact distinct_edges s h.1 _ _
        · rfl
    · rfl

private def depthGroups : Grouping := 
  { keys := [.col 0], calls := [{fn := .min (.col 1)}] }

private theorem minimum {xs : List ℚ} {q : ℚ} (h : xs.min? = some q) :
    q ∈ xs ∧ ∀ x ∈ xs, q ≤ x := by
  cases xs with
  | nil => cases h
  | cons x xs =>
    rw [List.min?_cons', Option.some.injEq] at h
    subst q
    induction xs generalizing x with
    | nil => simp
    | cons y ys ih =>
      rw [List.foldl_cons]
      obtain ⟨hm,hl⟩ := ih (min x y)
      constructor
      · rcases List.mem_cons.mp hm with h | h
        · rw [h]
          rcases le_total x y with a | a
          · simp [min_eq_left a]
          · simp [min_eq_right a]
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
      · have hn := hl _ (List.mem_cons_self ..)
        intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · exact le_trans hn (min_le_left _ _)
        rcases List.mem_cons.mp hb with rfl | hb
        · exact le_trans hn (min_le_right _ _)
        · exact hl _ (List.mem_cons_of_mem _ hb)

private theorem minErase (xs : Table) (e : Expr) :
    (numbers e xs.eraseDups).min? = (numbers e xs).min? := by
  have hm (q : ℚ) : q ∈ numbers e xs.eraseDups ↔ q ∈ numbers e xs := by
    simp [numbers, List.mem_filterMap, SetEq.mem_eraseDups]
  cases h : (numbers e xs.eraseDups).min? with
  | none =>
    have he := List.min?_eq_none_iff.mp h
    symm
    apply List.min?_eq_none_iff.mpr
    exact List.eq_nil_iff_forall_not_mem.mpr fun q hq => by
      have := (hm q).mpr hq
      rw [he] at this
      cases this
  | some x =>
    cases k : (numbers e xs).min? with
    | none =>
      have he := List.min?_eq_none_iff.mp k
      have := (hm x).mp ((minimum h).1)
      rw [he] at this
      cases this
    | some y =>
      exact congrArg some (le_antisymm
        ((minimum h).2 y ((hm y).mpr ((minimum k).1)))
        ((minimum k).2 x ((hm x).mp ((minimum h).1))))

private theorem keyErase (xs : Table) (f : Row → Row) :
    (xs.eraseDups.map f).eraseDups = (xs.map f).eraseDups := by
  have h (ys : Table) : (ys.flatMap fun y => [f y]) = ys.map f := by
    induction ys <;> simp_all
  simpa only [h] using Recursion.eraseDups_flatMap_eraseDups (fun y => [f y]) xs

private theorem groupErase (xs : Table) : depthGroups.run xs.eraseDups = depthGroups.run xs := by
  simp only [depthGroups, Grouping.run, keyErase, List.map_cons, List.map_nil, AggCall.run,
    orderRows, List.isEmpty_nil, ↓reduceIte, Bool.false_eq_true, Aggregate.eval,
    Recursion.eraseDups_filter, minErase]

/-- Keep one state per (endpoint,depth) during expansion. The final MIN
rollup by endpoint is insensitive to repeated states and retains key order. -/
def usingKey : Expansion where
  apply g n := match n with
    | .aggregate spec k =>
      match prior g k with
      | .repeatUnion s i j =>
        if spec = depthGroups ∧ s.all = true ∧ s.project.length = 2 then
          ⟨[.aggregate spec 0, .repeatUnion {s with all := false} i j], 0⟩
        else .keep n
      | _ => .keep n
    | _ => .keep n
  sound := by
    intro db g n
    split
    · next spec k =>
      split
      · next s i j hk =>
        split
        · next h =>
          obtain ⟨rfl,ha,_⟩ := h
          change depthGroups.run (({s with all := false} : Iteration).run
            (read (tables db g) i) (read (tables db g) j)) =
            depthGroups.run (read (tables db g) k)
          rw [← prior_exec db g k, hk, Node.exec, ← distinct_walk s, groupErase]
          cases s
          simp only at ha
          subst ha
          rfl
        · rfl
      · rfl
    · rfl

/-- Grouped recursive state has a certified unique key. Probe it with a
one-hit bound for each demand row, retaining repeated demand keys. -/
def stateJoin : Expansion where
  apply g n := match n with
    | .join .inner p i j =>
      match prior g j with
      | .aggregate spec k =>
        match prior g k with
        | .repeatUnion .. =>
          if spec = depthGroups ∧ joinMatchBound (width g i) p
              (read (tabulate (keysProperty .none).derive g) j) = .atMostOne then
            .keep (.correlate .inner p (some 1) i j)
          else .keep n
        | _ => .keep n
      | _ => .keep n
    | _ => .keep n
  sound := by
    intro db g n
    split
    · next p i j =>
      split
      · split
        · split
          · next h =>
            exact joinRows_inner_unique_fetch_one p (read (tables db g) i) (read (tables db g) j)
              (joinMatchBound_sound (wl? := width g i) (fetch := none) (p := p)
                (rightKeys := read (tabulate (keysProperty .none).derive g) j)
                (l := read (tables db g) i) (r := read (tables db g) j)
                (rowWidthProperty.correct db trivial g i)
                ((keysProperty .none).correct db (TableConstraints.holds_none db) g j) h.2)
          · rfl
        · rfl
      · rfl
    · rfl

/-- Transition rows carry (src,dst,fromState,toState,...). Split guards
that depend solely on the automaton transition and deduplicate the accepted
transition relation before evaluating the product traversal. -/
def selectiveNfa : Expansion where
  apply g n := match n with
    | .repeatUnion s i j =>
      match s.condition with
      | .and (.and (.eq (.col 0) (.col 2)) (.eq (.col 1) (.col 4))) _ =>
        match Pruning.splitEdgeConjuncts 2 s.condition with
        | (some p, rem) =>
          if s.all = false ∧ s.project = [.col 3, .col 5] ∧ width g i = some 2 then
            ⟨[.repeatUnion {s with condition := rem} (i+2) 0,
              .union false 0 0, .filter p j], 0⟩
          else .keep n
        | _ => .keep n
      | _ => .keep n
    | _ => .keep n
  sound := by
    intro db g n
    split
    · next s i j =>
      split
      · split
        · next p rem hs =>
          split
          · next h =>
            let t := (read (tables db g) j).filter (test p)
            change ({s with condition := rem} : Iteration).run (read (tables db g) i)
              (t ++ t).eraseDups = _
            rw [eraseDups_append_self, distinct_edges {s with condition := rem} h.1]
            exact Pruning.iteration_run_transition_prune s 2 p rem
              (by rw [h.2.1]; rfl) hs _ (read (tables db g) j)
              (rowWidthProperty.correct db trivial g i 2 h.2.2)
          · rfl
        · rfl
      · rfl
    · rfl

private def forward := Pred.eq (.col 0) (.col 1)
private def backward := Pred.eq (.col 0) (.col 2)

private theorem reverseStep (seed edges : Table) (hs : ∀ a ∈ seed, a.length = 1)
    (he : ∀ b ∈ edges, b.length = 2) :
    SetEq ((joinRows .semi backward edges seed).map (SummonDB.project [.col 1]))
      ((joinRows .inner forward seed edges).map (SummonDB.project [.col 2])) := by
  have flip (a b : Row) (ha : a ∈ seed) (hb : b ∈ edges) :
      test backward (b ++ a) = test forward (a ++ b) ∧
      SummonDB.project [.col 1] b = SummonDB.project [.col 2] (a ++ b) := by
    obtain ⟨v,rfl⟩ := List.length_eq_one_iff.mp (hs a ha)
    have hw := he b hb
    cases b with
    | nil => cases hw
    | cons x xs =>
      obtain ⟨y,rfl⟩ := List.length_eq_one_iff.mp (show xs.length = 1 from Nat.succ.inj hw)
      exact ⟨congrArg Truth.accept (Cell.sqlEq_comm x v), rfl⟩
  intro t
  simp only [joinRows, limitRows, List.mem_map, List.mem_filter, Bool.not_eq_true',
    List.isEmpty_eq_false_iff_exists_mem, List.mem_flatMap]
  constructor
  · rintro ⟨b,⟨hb,a,ha,h⟩,rfl⟩
    exact ⟨a ++ b, ⟨⟨a,ha,b,hb,rfl⟩, (flip a b ha hb).1 ▸ h⟩, (flip a b ha hb).2.symm⟩
  · rintro ⟨_,⟨⟨a,ha,b,hb,rfl⟩,h⟩,rfl⟩
    exact ⟨b,⟨hb,a,ha,by rwa [(flip a b ha hb).1]⟩,(flip a b ha hb).2⟩

/-- For an existential hop, scan edges and probe the seed set in reverse
order. Only the endpoint set is observed. Keep zero-hop answers as well. -/
def direction : Expansion where
  apply g n := match n with
    | .join .semi p i j =>
      match prior g j with
      | .repeatUnion s a b =>
        if s.limit = 1 ∧ s.condition = forward ∧ s.project = [.col 2] ∧
            width g a = some 1 ∧ width g b = some 2 then
          ⟨[.join .semi p (i+3) 0, .union true (a+2) 0, .project [.col 1] 0,
            .join .semi backward b a], 0⟩
        else .keep n
      | _ => .keep n
    | _ => .keep n
  sound := by
    intro db g n
    split
    · next p i j =>
      split
      · next s a b hj =>
        split
        · next h =>
          obtain ⟨hl,hc,hp,ha,hb⟩ := h
          simp only [Replacement.result, List.cons_append, List.nil_append,
            tables_cons, read_cons, Node.exec]
          rw [← prior_exec db g j, hj, Node.exec, Recursion.Iteration.run_one s hl, hc, hp]
          apply joinRows_semi_right_set_exact
          intro t
          have ht := reverseStep _ _ (rowWidthProperty.correct db trivial g a 1 ha)
            (rowWidthProperty.correct db trivial g b 2 hb) t
          simp only [DAG.read] at ht
          cases hs : s.all <;>
            simp only [DAG.read, List.getElem?_cons_zero, Option.getD_some,
              setRows, Bool.false_eq_true, ↓reduceIte, SetEq.mem_eraseDups,
              List.mem_append, ht]
        · rfl
      · rfl
    · rfl

/-- A breadth-first output prefix of k rows cannot depend on layers
beyond depth k. A nonempty batch grows the accumulator, an empty one stops. -/
private theorem prefixGo (all : Bool) (adv : Table → Table) (cap : Nat) :
    ∀ (n m : Nat) (acc d : Table), n ≤ m → cap ≤ acc.length + n →
      (iterateRows.go all adv acc d n).take cap =
        (iterateRows.go all adv acc d m).take cap := by
  intro n
  induction n with
  | zero =>
    intro m
    induction m with
    | zero => intros; rfl
    | succ m ih =>
      intro acc d _ h
      let next := if all then adv d else (adv d).eraseDups.filter (!acc.contains ·)
      simp only [iterateRows.go]
      split
      · rfl
      · have hi := ih (acc ++ next) next (Nat.zero_le _) (by simp; omega)
        change acc.take cap = (iterateRows.go all adv (acc ++ next) next m).take cap
        rw [← hi]
        simp [iterateRows.go, List.take_append_of_le_length (show cap ≤ acc.length by omega)]
  | succ n ih =>
    intro m acc d hm h
    cases m with
    | zero => omega
    | succ m =>
      simp only [iterateRows.go]
      split
      · rfl
      · let next := if all then adv d else (adv d).eraseDups.filter (!acc.contains ·)
        change (iterateRows.go all adv (acc ++ next) next n).take cap =
          (iterateRows.go all adv (acc ++ next) next m).take cap
        cases hn : next with
        | nil => simp [Recursion.iterateRows_go_nil_delta]
        | cons x xs => exact ih _ _ _ (by omega) (by simp; omega)

/-- Bound the FIFO queue for a prefix consumer without touching any other
root reading the full recursive stream. -/
def orderedQueue : Expansion where
  apply g n := match n with
    | .sort [] 0 (some cap) k =>
      match prior g k with
      | .repeatUnion s i j =>
        if cap < s.limit then
          ⟨[.sort [] 0 (some cap) 0, .repeatUnion {s with limit := cap} i j], 0⟩
        else .keep n
      | _ => .keep n
    | _ => .keep n
  sound := by
    intro db g n
    split
    · next cap k =>
      split
      · next s i j hk =>
        split
        · next h =>
          simp only [Replacement.result, List.cons_append, List.nil_append,
            tables_cons, read_cons, Node.exec]
          rw [← prior_exec db g k, hk, Node.exec]
          simp only [DAG.read, List.getElem?_cons_zero, Option.getD_some, orderRows,
            List.isEmpty_nil, ↓reduceIte, List.drop_zero, limitRows, Iteration.run, iterateRows]
          exact prefixGo _ _ cap cap s.limit _ _ h.le (Nat.le_add_left _ _)
        · rfl
      · rfl
    · rfl

def depthBefore (c : Nat) (x y : Row) : Prop :=
  ∃ u v : ℚ, x.atCol c = Cell.num u ∧ y.atCol c = Cell.num v ∧ u ≤ v

private theorem sameLayer (t : Table) (d : ℚ)
    (h : ∀ x ∈ t, x.atCol 1 = Cell.num d) : t.Pairwise (depthBefore 1) := by
  induction t with
  | nil => exact .nil
  | cons x xs ih =>
    exact List.pairwise_cons.mpr
      ⟨fun y hy => ⟨d,d,h x (List.mem_cons_self ..),h y (List.mem_cons_of_mem _ hy),le_rfl⟩,
       ih fun z hz => h z (List.mem_cons_of_mem _ hz)⟩

def depthStep : List Expr := [.col 3, .add (.col 1) (.lit 1)]

/-- Every fresh batch has one common depth, one greater than the
preceding batch. Filtering and stable duplicate elimination preserve it. -/
theorem layers (s : Iteration) (seed edges : Table)
    (hp : s.project = depthStep)
    (hz : ∀ x ∈ seed, x.length = 2 ∧ x.atCol 1 = Cell.num 0) :
    (s.run seed edges).Pairwise (depthBefore 1) := by
  let step := fun d => (joinRows .inner s.condition d edges).map (SummonDB.project s.project)
  let init := if s.all then seed else seed.eraseDups
  have hi : ∀ x ∈ init, x.length = 2 ∧ x.atCol 1 = Cell.num 0 := by
    intro x hx
    exact hz x (by cases h : s.all <;> simpa [init,h,SetEq.mem_eraseDups] using hx)
  suffices go : ∀ (n : Nat) (acc batch : Table) (d : ℚ),
      acc.Pairwise (depthBefore 1) →
      (∀ x ∈ acc, ∃ u : ℚ, x.atCol 1 = Cell.num u ∧ u ≤ d) →
      (∀ x ∈ batch, x.length = 2 ∧ x.atCol 1 = Cell.num d) →
      (iterateRows.go s.all step acc batch n).Pairwise (depthBefore 1) by
    exact go s.limit init init 0 (sameLayer init 0 fun x hx => (hi x hx).2)
      (fun x hx => ⟨0,(hi x hx).2,le_rfl⟩) hi
  intro n
  induction n with
  | zero => intro _ _ _ hs _ _; exact hs
  | succ n ih =>
    intro acc batch d hs ha hb
    simp only [iterateRows.go]
    split
    · exact hs
    · let fresh := if s.all then step batch else (step batch).eraseDups.filter (!acc.contains ·)
      have hf : ∀ x ∈ fresh, x.length = 2 ∧ Row.atCol x 1 = Cell.num (d+1) := by
        intro x hx
        have hm : x ∈ step batch := by
          unfold fresh at hx
          split at hx
          · exact hx
          · exact SetEq.mem_eraseDups.mp (List.mem_filter.mp hx).1
        obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hm
        obtain ⟨a,ha',hr⟩ := List.mem_flatMap.mp (List.mem_filter.mp hr).1
        obtain ⟨b,_,rfl⟩ := List.mem_map.mp hr
        obtain ⟨hw,hv⟩ := hb a ha'
        have he : Row.atCol (a ++ b) 1 = Cell.num d := by
          simpa [Row.atCol, List.getElem?_append_left (show 1 < a.length by omega)] using hv
        rw [hp]
        refine ⟨rfl, ?_⟩
        change Cell.arith (· + ·) (Row.atCol (a ++ b) 1) 1 = Cell.num (d+1)
        rw [he]
        change Cell.num (d + ((1 : Nat) : ℚ)) = Cell.num (d+1)
        rw [Nat.cast_one]
      have hd : d ≤ d+1 := le_add_of_nonneg_right zero_le_one
      refine ih (acc ++ fresh) fresh (d+1) ?_ ?_ hf
      · refine List.pairwise_append.mpr ⟨hs,sameLayer fresh (d+1) fun x hx => (hf x hx).2,?_⟩
        intro x hx y hy
        obtain ⟨u,hu,hl⟩ := ha x hx
        exact ⟨u,d+1,hu,(hf y hy).2,le_trans hl hd⟩
      · intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · obtain ⟨u,hu,hl⟩ := ha x hx
          exact ⟨u,hu,le_trans hl hd⟩
        · exact ⟨d+1,(hf x hx).2,le_rfl⟩

def zeroDepth (g : Graph) (i : Nat) : Bool :=
  match prior g i with
  | .project [_, .lit v] _ => v == Cell.num 0
  | .values _ xs => xs.all (fun x => x.length == 2 && x.atCol 1 == Cell.num 0)
  | _ => false

theorem zeroDepth_sound (db : DB) (g : Graph) (i : Nat) (h : zeroDepth g i) :
    ∀ x ∈ read (tables db g) i, x.length = 2 ∧ x.atCol 1 = Cell.num 0 := by
  unfold zeroDepth at h
  rw [← prior_exec db g i]
  split at h
  · next e v k he =>
    rw [he, Node.exec]
    intro x hx
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
    exact ⟨rfl,eq_of_beq h⟩
  · next schema xs he =>
    rw [he, Node.exec]
    intro x hx
    simpa only [Bool.and_eq_true, beq_iff_eq] using List.all_eq_true.mp h x hx
  · cases h

def minCol (c : Nat) : Grouping := { calls := [{fn := .min (.col c)}] }

theorem firstMinimum (c : Nat) (t : Table) (h : t.Pairwise (depthBefore c)) :
    (minCol c).run (t.take 1) = (minCol c).run t := by
  have eq : (numbers (.col c) (t.take 1)).min? = (numbers (.col c) t).min? := by
    cases t with
    | nil => rfl
    | cons a xs =>
      cases xs with
      | nil => rfl
      | cons b bs =>
        have hp := (List.pairwise_cons.mp h).1
        obtain ⟨q,_,ha,_,_⟩ := hp b (List.mem_cons_self ..)
        have fold (qs : List ℚ) (hq : ∀ v ∈ qs, q ≤ v) : qs.foldl min q = q := by
          induction qs with
          | nil => rfl
          | cons v vs ih =>
            rw [List.foldl_cons, min_eq_left (hq v (List.mem_cons_self ..))]
            exact ih fun x hx => hq x (List.mem_cons_of_mem _ hx)
        have hn : ∀ v ∈ numbers (.col c) (b :: bs), q ≤ v := by
          intro v hv
          obtain ⟨x,hx,hv⟩ := List.mem_filterMap.mp hv
          obtain ⟨u,w,hu,hw,hl⟩ := hp x hx
          have huq : u = q := by simpa [Cell.num] using hu.symm.trans ha
          have hwv : w = v := by simpa [Expr.eval,hw,Cell.num,Cell.number?] using hv
          exact huq ▸ hwv ▸ hl
        have first (ys : Table) :
            numbers (.col c) (a :: ys) = q :: numbers (.col c) ys := by
          simp [numbers, Expr.eval, ha, Cell.num, Cell.number?]
        change (numbers (.col c) [a]).min? = _
        rw [first,first,List.min?_cons',List.min?_cons',fold _ hn]
        rfl
  have globalMin (xs : Table) : (minCol c).run xs =
      [[((numbers (.col c) xs).min?.map Cell.num).getD .null]] := by
    simp [minCol, Grouping.run, SummonDB.project, AggCall.run, orderRows,
      Aggregate.eval, test, Pred.eval, Truth.accept]
  rw [globalMin, globalMin, eq]

/-- A target-filtered breadth-first stream needs only its first hit.
Keeping the global MIN operator preserves NULL on an unreachable target. -/
def shortest : Expansion where
  apply g n := match n with
    | .aggregate spec i =>
      match prior g i with
      | .filter (.eq (.col 0) (.lit _)) k =>
        match prior g k with
        | .repeatUnion s a b =>
          if spec = minCol 1 ∧ s.project = depthStep ∧ zeroDepth g a then
            ⟨[.aggregate spec 0, .sort [] 0 (some 1) i], 0⟩
          else .keep n
        | _ => .keep n
      | _ => .keep n
    | _ => .keep n
  sound := by
    intro db g n
    split
    · next spec i =>
      split
      · next v k hi =>
        split
        · next s a b hk =>
          split
          · next h =>
            obtain ⟨rfl,hp,hz⟩ := h
            apply firstMinimum 1 (read (tables db g) i)
            rw [← prior_exec db g i, hi, Node.exec, ← prior_exec db g k, hk, Node.exec]
            exact (layers s _ _ hp (zeroDepth_sound db g a hz)).filter _
          · rfl
        · rfl
      · rfl
    · rfl

end SummonDB.Rules.Graph.Frontier
