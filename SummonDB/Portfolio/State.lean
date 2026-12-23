/- Port of ~/orchiddb/cypher-lean @ 42a2cfa, CypherLean/Factorization/State.lean. -/
import Std.Data.HashMap.Lemmas
import SummonDB.Portfolio.Search

/-! Reuse the advisor's certified subset search for persistent intermediates.
Each member provides a read program for the same ordered list of consumers.
One on-demand implementation stays available as a fallback. -/
namespace SummonDB.Portfolio.Compiler.StatePortfolio

structure Path where
  id : String
  bytes : Nat
  writes : Nat
  network : Nat
  lag : Nat
  reads : Array Nat
  maintenanceReads : Nat

/-- One read can require several independently maintained members. -/
structure JointRead where
  id : String
  consumer : Nat
  needs : List String
  volume : Nat

structure Problem where
  base : Path
  candidates : Array Path
  maxStates : Nat
  maxBytes : Option Nat
  maxWrites : Option Nat
  maxNetworkBytes : Option Nat
  prices : Physical.Prices
  joint : List JointRead := []

structure Assignment where
  id : String
  volume : Nat

structure Plan where
  states : List Path
  routes : List Assignment
  bytes : Nat
  writes : Nat
  network : Nat
  lag : Nat
  volume : Nat

def members (p : Problem) (xs : List Nat) :=
  xs.filterMap (fun i => p.candidates[i]?)

def used (p : Problem) (xs : List Nat) :=
  ((members p xs).map (·.bytes)).sum

def fits (p : Problem) (xs : List Nat) : Bool :=
  let states := members p xs
  decide (xs.length ≤ p.maxStates) && (p.maxBytes.all (used p xs ≤ ·) &&
    p.maxWrites.all ((states.map (·.writes)).sum ≤ ·) &&
    p.maxNetworkBytes.all ((states.map (·.network)).sum ≤ ·))

private def enabled (paths : List Path) (i : Nat) (r : JointRead) :=
  r.consumer == i && r.needs.all (paths.map Path.id).contains

private def jointChoices (p : Problem) (paths : List Path) (i : Nat) :=
  (p.joint.filter (enabled paths i)).map fun r => Assignment.mk r.id r.volume

def route (p : Problem) (paths : List Path) (input : Nat × Nat) : Assignment :=
  let (n,i) := input
  let choices := paths.filterMap fun s => s.reads[i]?.map fun bytes => Assignment.mk s.id bytes
  (Physical.reads Assignment.volume).minimum ⟨p.base.id,n⟩ (choices ++ jointChoices p paths i)

/-- Every chosen assignment either reads the fallback, reads a selected
member, or has all of its joint dependencies available for this consumer. -/
theorem route_sound (p : Problem) (paths : List Path) (input : Nat × Nat) :
    let a := route p paths input
    a.id = p.base.id ∨ a.id ∈ paths.map Path.id ∨
      ∃ j ∈ p.joint, a.id = j.id ∧ j.consumer = input.2 ∧
        ∀ id ∈ j.needs, id ∈ paths.map Path.id := by
  obtain ⟨n,i⟩ := input
  let choices := paths.filterMap fun s => s.reads[i]?.map fun bytes => Assignment.mk s.id bytes
  have h := ((Physical.reads Assignment.volume).minimum_sound ⟨p.base.id,n⟩
    (choices ++ jointChoices p paths i)).1
  change route p paths (n,i) ∈ _ at h
  simp only [List.mem_cons,List.mem_append,choices,List.mem_filterMap,
    jointChoices,List.mem_map,List.mem_filter,enabled,Bool.and_eq_true,beq_iff_eq,
    List.all_eq_true,List.contains_iff_mem] at h
  rcases h with eq | ⟨s,hs,eq⟩ | ⟨j,⟨hj,hi,ok⟩,eq⟩
  · exact Or.inl (congrArg Assignment.id eq)
  · cases hc : s.reads[i]? with
    | none => simp [hc] at eq
    | some v =>
      rw [hc] at eq
      have hresult : Assignment.mk s.id v = route p paths (n,i) := Option.some.inj eq
      refine Or.inr (Or.inl (List.mem_map.mpr ⟨s,hs,?_⟩))
      rw [← hresult]
  · exact Or.inr (Or.inr ⟨j,hj,congrArg Assignment.id eq.symm,hi,fun k hk => List.mem_map.mpr (ok k hk)⟩)

/-- Build the consumer index right-to-left so equal-cost ties retain the
original route order. Only the selected bucket needs dependency checks. -/
private def routeIndex (xs : List JointRead) : Std.HashMap Nat (List JointRead) :=
  xs.foldr (fun r index => index.insert r.consumer (r :: index[r.consumer]?.getD [])) {}

private theorem routeIndex_eq (xs : List JointRead) (i : Nat) :
    (routeIndex xs)[i]?.getD [] = xs.filter (fun r => r.consumer == i) := by
  induction xs with
  | nil => simp [routeIndex]
  | cons r xs ih =>
    change ((routeIndex xs).insert r.consumer (r :: (routeIndex xs)[r.consumer]?.getD []))[i]?.getD [] = _
    rw [Std.HashMap.getElem?_insert,List.filter_cons]
    by_cases h : r.consumer = i <;> simp [h,ih]

def indexedRoutes (p : Problem) (paths : List Path) :=
  let index := routeIndex p.joint
  p.base.reads.toList.zipIdx.map fun input =>
    route {p with joint := index[input.2]?.getD []} paths input

theorem indexedRoutes_eq (p : Problem) (paths : List Path) :
    indexedRoutes p paths = p.base.reads.toList.zipIdx.map (route p paths) := by
  apply List.map_congr_left
  rintro ⟨n,i⟩ _
  have same : (p.joint.filter fun r => r.consumer == i).filter (enabled paths i) =
      p.joint.filter (enabled paths i) := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro r _
    cases h : r.consumer == i <;> simp [enabled,h]
  simp only [route,routeIndex_eq,jointChoices,same]

private def peak (xs : List Path) (initial : Nat := 0) :=
  xs.foldl (fun n s => max n s.lag) initial

/-- In an executable assignment all available states are paid for. A lower
bound can make more routes available without charging for the extra states. -/
private def allocation (p : Problem) (paid available : List Path) : Plan :=
  let paths := p.base :: paid
  let routes := indexedRoutes p available
  ⟨paid,routes,(paths.map (·.bytes)).sum,(paths.map (·.writes)).sum,
    (paths.map (·.network)).sum,peak paths,(routes.map (·.volume)).sum + (paths.map (·.maintenanceReads)).sum⟩

def assign (p : Problem) (xs : List Nat) : Plan :=
  let states := members p xs
  allocation p states states

private def charge (p : Problem) (a : Plan) :=
  p.prices.total ⟨a.bytes,a.writes,a.network,a.volume,a.lag⟩

def total (p : Problem) (xs : List Nat) := charge p (assign p xs)

def score (p : Problem) (xs : List Nat) : Int := -Int.ofNat (total p xs)

/-- Pay for the fallback and fixed states. For each consumer independently,
grant every remaining state for free. Excluded states stay excluded. -/
def lowerBound (p : Problem) (fixed rest : List Nat) : Nat :=
  let paid := members p fixed
  charge p (allocation p paid (paid ++ members p rest))

private theorem route_le (p : Problem) {xs ys : List Path} (sub : xs.Sublist ys)
    (input : Nat × Nat) : (route p ys input).volume ≤ (route p xs input).volume := by
  obtain ⟨n,i⟩ := input
  let choices := fun s : Path => s.reads[i]?.map fun bytes => Assignment.mk s.id bytes
  let policy := Physical.reads Assignment.volume
  let h := fun zs : List Path => policy.minimum_sound ⟨p.base.id,n⟩
    (zs.filterMap choices ++ jointChoices p zs i)
  apply (h ys).2
  have mem := (h xs).1
  simp only [jointChoices,List.mem_cons,List.mem_append,List.mem_map,List.mem_filter] at mem ⊢
  rcases mem with eq | old | ⟨r,⟨hr,ok⟩,eq⟩
  · exact Or.inl eq
  · exact Or.inr (Or.inl ((sub.filterMap choices).subset old))
  · refine Or.inr (Or.inr ⟨r,⟨hr,?_⟩,eq⟩)
    simp only [enabled,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem] at ok ⊢
    exact ⟨ok.1,fun k hk => (sub.map Path.id).subset (ok.2 k hk)⟩

private theorem volume_le (p : Problem) {xs ys : List Path} (sub : xs.Sublist ys)
    (inputs : List (Nat × Nat)) :
    ((inputs.map (route p ys)).map Assignment.volume).sum ≤
      ((inputs.map (route p xs)).map Assignment.volume).sum := by
  induction inputs with
  | nil => exact Nat.le_refl _
  | cons a _ ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (route_le p sub a) ih

private theorem paid_le (f : Path → Nat) (xs ys : List Path) :
    (xs.map f).sum ≤ ((xs ++ ys).map f).sum := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons a _ ih =>
    simp only [List.cons_append,List.map_cons,List.sum_cons]
    exact Nat.add_le_add_left ih _

private theorem peak_le (xs ys : List Path) : peak xs ≤ peak (xs ++ ys) := by
  unfold peak
  rw [List.foldl_append]
  generalize List.foldl _ 0 xs = n
  induction ys generalizing n with
  | nil => exact Nat.le_refl _
  | cons a _ ih => exact Nat.le_trans (Nat.le_max_left _ a.lag) (ih _)

theorem lowerBound_sound (p : Problem) (fixed extra rest : List Nat) (sub : extra.Sublist rest) :
    lowerBound p fixed rest ≤ total p (fixed ++ extra) := by
  have hs : (members p extra).Sublist (members p rest) := sub.filterMap _
  have routes := volume_le p (hs.append_left (members p fixed)) p.base.reads.toList.zipIdx
  have app : members p (fixed ++ extra) = members p fixed ++ members p extra := by
    simp [members]
  let prefixPaths := p.base :: members p fixed
  have h := fun f => paid_le f prefixPaths (members p extra)
  simp only [lowerBound,total,assign,app,charge,allocation,indexedRoutes_eq,Physical.Prices.total]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.mul_le_mul_left _ (h Path.bytes)) (Nat.mul_le_mul_left _ (h Path.writes)))
    (Nat.mul_le_mul_left _ (h Path.network))) (Nat.mul_le_mul_left _ (Nat.add_le_add routes (h Path.maintenanceReads))))
    (Nat.mul_le_mul_left _ (peak_le prefixPaths (members p extra)))

/-- A read is interchangeable only within its consumer. Dependencies are
sets: acquiring fewer members cannot increase any maintenance charge. -/
def dominates (a b : JointRead) : Bool :=
  a.consumer == b.consumer && a.volume ≤ b.volume && a.needs.all b.needs.contains

private def insertRead (acc : List JointRead) (r : JointRead) :=
  if acc.any (fun a => dominates a r) then acc
  else r :: acc.filter (fun a => !dominates r a)

def Covers (xs ys : List JointRead) :=
  ∀ y ∈ ys, ∃ x ∈ xs, dominates x y = true

def frontier (xs : List JointRead) := xs.foldl insertRead []

private theorem reflDom (r : JointRead) : dominates r r := by
  simp [dominates,List.all_eq_true]

private theorem transDom {a b c : JointRead} (ab : dominates a b) (bc : dominates b c) :
    dominates a c := by
  simp only [dominates,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,List.all_eq_true,
    List.contains_iff_mem] at *
  exact ⟨⟨ab.1.1.trans bc.1.1,Nat.le_trans ab.1.2 bc.1.2⟩,fun x hx => bc.2 x (ab.2 x hx)⟩

private theorem insert_sound (acc : List JointRead) (r : JointRead) :
    insertRead acc r ⊆ r :: acc ∧ Covers (insertRead acc r) (r :: acc) := by
  unfold insertRead
  split
  · rename_i h
    refine ⟨List.subset_cons_of_subset _ (fun _ hx => hx),?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | mem
    · exact List.any_eq_true.mp h
    · exact ⟨y,mem,reflDom y⟩
  · constructor
    · intro x hx
      simp at hx ⊢
      exact hx.imp_right And.left
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | mem
      · exact ⟨x,by simp,reflDom x⟩
      · by_cases h : dominates r x
        · exact ⟨r,by simp,h⟩
        · exact ⟨x,by simp [mem,h],reflDom x⟩

theorem frontier_sound (xs : List JointRead) :
    frontier xs ⊆ xs ∧ Covers (frontier xs) xs := by
  suffices ∀ acc, xs.foldl insertRead acc ⊆ xs ++ acc ∧
      Covers (xs.foldl insertRead acc) (xs ++ acc) by simpa [frontier] using this []
  induction xs with
  | nil => exact fun acc => ⟨fun _ h => h,fun x h => ⟨x,h,reflDom x⟩⟩
  | cons r xs ih =>
    intro acc
    obtain ⟨sub,cov⟩ := insert_sound acc r
    obtain ⟨sub',cov'⟩ := ih (insertRead acc r)
    constructor
    · intro x hx
      have h := sub' hx
      simp only [List.mem_append,List.cons_append,List.mem_cons] at h ⊢
      rcases h with l | right
      · exact .inr (.inl l)
      · exact (List.mem_cons.mp (sub right)).imp_right Or.inr
    · intro y hy
      simp only [List.cons_append,List.mem_cons,List.mem_append] at hy
      by_cases h : y ∈ xs
      · exact cov' y (List.mem_append_left _ h)
      · obtain ⟨x,hx,d⟩ := cov y (by simp_all)
        obtain ⟨z,hz,e⟩ := cov' x (List.mem_append_right _ hx)
        exact ⟨z,hz,transDom e d⟩

private theorem route_cover (p : Problem) (xs : List JointRead) (cov : Covers xs p.joint)
    (paths : List Path) (input : Nat × Nat) :
    (route {p with joint := xs} paths input).volume ≤ (route p paths input).volume := by
  obtain ⟨n,i⟩ := input
  let choices := paths.filterMap fun s => s.reads[i]?.map fun bytes => Assignment.mk s.id bytes
  let h := fun q : Problem => (Physical.reads Assignment.volume).minimum_sound ⟨q.base.id,n⟩
    (choices ++ jointChoices q paths i)
  have best := (h {p with joint := xs}).2
  have mem := (h p).1
  change route p paths (n,i) ∈ _ at mem
  simp only [jointChoices,List.mem_cons,List.mem_append,List.mem_map,List.mem_filter] at mem best
  rcases mem with eq | old | ⟨r,⟨hr,ok⟩,eq⟩
  · exact best _ (.inl eq)
  · exact best _ (.inr (.inl old))
  · obtain ⟨a,ha,dom⟩ := cov r hr
    simp only [dominates,enabled,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,
      List.all_eq_true,List.contains_iff_mem] at ok dom
    have en : enabled paths i a := by
      simp only [enabled,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.contains_iff_mem]
      exact ⟨dom.1.1.trans ok.1, fun k hk => ok.2 k (dom.2 k hk)⟩
    rw [← eq]
    exact Nat.le_trans (best _ (.inr (.inr ⟨a,⟨ha,en⟩,rfl⟩))) dom.1.2

/-- Only routes for the same consumer can dominate one another. -/
def pareto (xs : List JointRead) :=
  (routeIndex xs).toList.flatMap fun bucket => frontier bucket.2

theorem pareto_sound (xs : List JointRead) : pareto xs ⊆ xs ∧ Covers (pareto xs) xs := by
  constructor
  · intro x h
    obtain ⟨⟨i,rs⟩,mem,hx⟩ := List.mem_flatMap.mp h
    have eq := routeIndex_eq xs i
    rw [Std.HashMap.mem_toList_iff_getElem?_eq_some.mp mem] at eq
    have h' : x ∈ rs := (frontier_sound rs).1 hx
    change rs = _ at eq
    rw [eq] at h'
    exact (List.mem_filter.mp h').1
  · intro x hx
    have eq := routeIndex_eq xs x.consumer
    have found : x ∈ (routeIndex xs)[x.consumer]?.getD [] := by rw [eq]; simp [hx]
    cases h : (routeIndex xs)[x.consumer]? with
    | none => simp [h] at found
    | some rs =>
      rw [h] at found
      obtain ⟨y,hy,d⟩ := (frontier_sound rs).2 x found
      exact ⟨y,List.mem_flatMap.mpr ⟨(x.consumer,rs),
        Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr h,hy⟩,d⟩

def reduce (p : Problem) := {p with joint := pareto p.joint}

/-- Includes infeasible, empty and partially provisioned portfolios. -/
theorem reduce_sound (p : Problem) (xs : List Nat) : total (reduce p) xs = total p xs := by
  obtain ⟨sub,cov⟩ := pareto_sound p.joint
  have eq (i : Nat × Nat) :
      (route (reduce p) (members p xs) i).volume = (route p (members p xs) i).volume :=
    Nat.le_antisymm (route_cover p _ cov _ i)
      (route_cover (reduce p) p.joint (fun x hx => ⟨x,sub hx,reflDom x⟩) _ i)
  have same : Assignment.volume ∘ route (reduce p) (members p xs) =
      Assignment.volume ∘ route p (members p xs) := funext eq
  simp only [total,assign,allocation,indexedRoutes_eq,List.map_map]
  rw [show members (reduce p) xs = members p xs from rfl, same]
  rfl

private def solveCore (p : Problem) (nodes : Nat) :=
  IndexPortfolio.solveWith (List.range p.candidates.size) nodes p.maxStates (fits p)
    (score p) (fun fixed rest => -Int.ofNat (lowerBound p fixed rest))
    (by cases h : p.maxBytes <;> cases g : p.maxWrites <;> cases k : p.maxNetworkBytes <;> simp [fits,h,g,k,used,members])
    (by intro xs h; simp only [fits,Bool.and_eq_true,decide_eq_true_eq] at h; exact h.1)
    (fun a b r sub _ => Int.neg_le_neg (Int.ofNat_le.mpr (lowerBound_sound p a b r sub))) false

def solve (p : Problem) (nodes : Nat) :
    IndexPortfolio.Certificate (List.range p.candidates.size) (IndexPortfolio.allowed (fits p)) (score p) :=
  let c := solveCore (reduce p) nodes
  ⟨c.result,c.member,c.feasible,by rw [← c.attained,score,score,reduce_sound],
    fun ys sub ok => by
      have h := c.bound ys sub ok
      rwa [score,reduce_sound] at h⟩

structure CostBounds where
  lower : Nat
  upper : Nat
  gap : Nat

def bounds (r : IndexPortfolio.Result) : CostBounds :=
  let lower := (-r.upper).toNat
  let upper := (-r.score).toNat
  ⟨lower,upper,upper - lower⟩

/-- Even at a node cutoff the gap limits the possible improvement from
any other feasible portfolio for this fallback. -/
theorem bounds_sound (p : Problem) (nodes : Nat) (ys : List Nat)
    (sub : ys.Sublist (List.range p.candidates.size)) (ok : IndexPortfolio.allowed (fits p) ys) :
    let result := (solve p nodes).result
    let b := bounds result
    b.lower ≤ total p ys ∧ b.upper = total p result.selected ∧
    total p result.selected ≤ total p ys + b.gap := by
  have le := (solve p nodes).bound ys sub ok
  have eq := (solve p nodes).attained
  simp only [score, Int.ofNat_eq_coe] at le eq
  simp only [bounds]
  omega

theorem solve_sound (p : Problem) (nodes : Nat)
    (closed : (solve p nodes).result.upper = (solve p nodes).result.score)
    (ys : List Nat) (sub : ys.Sublist (List.range p.candidates.size))
    (ok : IndexPortfolio.allowed (fits p) ys) :
    total p (solve p nodes).result.selected ≤ total p ys := by
  have h := (solve p nodes).optimal closed ys sub ok
  simp [score] at h
  exact h

private theorem subcost (f : Path → Nat) {xs ys : List Path} (h : xs.Sublist ys) :
    (xs.map f).sum ≤ (ys.map f).sum := by
  induction h with
  | slnil => exact Nat.le_refl _
  | cons a _ ih => exact Nat.le_trans ih (Nat.le_add_left _ (f a))
  | cons₂ a _ ih => exact Nat.add_le_add_left ih (f a)

private theorem limit_mono {a b : Nat} {cap : Option Nat} (le : a ≤ b)
    (ok : cap.all (b ≤ ·)) : cap.all (a ≤ ·) := by
  cases cap with
  | none => rfl
  | some n => exact decide_eq_true (Nat.le_trans le (of_decide_eq_true ok))

theorem fits_allowed (p : Problem) (xs : List Nat) (ok : fits p xs) :
    IndexPortfolio.allowed (fits p) xs := by
  apply List.all_eq_true.mpr
  intro n _
  have h := List.take_sublist n xs
  have sub : (members p (xs.take n)).Sublist (members p xs) := h.filterMap _
  simp only [fits,used,Bool.and_eq_true,decide_eq_true_eq] at ok ⊢
  exact ⟨Nat.le_trans h.length_le ok.1,
    ⟨⟨limit_mono (subcost Path.bytes sub) ok.2.1.1,
      limit_mono (subcost Path.writes sub) ok.2.1.2⟩,
      limit_mono (subcost Path.network sub) ok.2.2⟩⟩

theorem closed_optimal (p : Problem) (nodes : Nat)
    (closed : (solve p nodes).result.upper = (solve p nodes).result.score)
    (ys : List Nat) (sub : ys.Sublist (List.range p.candidates.size)) (ok : fits p ys) :
    total p (solve p nodes).result.selected ≤ total p ys :=
  solve_sound p nodes closed ys sub (fits_allowed p ys ok)

end SummonDB.Portfolio.Compiler.StatePortfolio

namespace SummonDB.Portfolio.Factorization.State
export Compiler.StatePortfolio (Path JointRead Problem Assignment Plan members used fits route route_sound indexedRoutes indexedRoutes_eq assign total score lowerBound lowerBound_sound dominates frontier frontier_sound pareto pareto_sound reduce reduce_sound solve CostBounds bounds bounds_sound solve_sound fits_allowed closed_optimal)
end SummonDB.Portfolio.Factorization.State
