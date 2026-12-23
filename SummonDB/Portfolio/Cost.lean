/- Port of ~/orchiddb/cypher-lean @ 42a2cfa, CypherLean/Factorization/Cost.lean. -/
namespace SummonDB.Portfolio.Materialize.Refresh

def choose {α : Type} (cost : α → Nat) (base : α) : List α → α
  | [] => base
  | x :: xs =>
    let best := choose cost base xs
    if cost x < cost best then x else best

theorem choose_sound {α : Type} (cost : α → Nat) (base : α) (xs : List α) :
    choose cost base xs ∈ base :: xs ∧ ∀ x ∈ base :: xs, cost (choose cost base xs) ≤ cost x := by
  induction xs with
  | nil => simp [choose]
  | cons a xs ih =>
    rw [choose]
    have mem := ih.1
    have le := ih.2
    simp only [List.mem_cons] at *
    split
    · refine ⟨by simp,fun x hx => ?_⟩
      rcases hx with h|rfl|h
      · have := le _ (.inl h); omega
      · exact Nat.le_refl _
      · have := le _ (.inr h); omega
    · refine ⟨by rcases mem with h|h; exact .inl h; exact .inr (.inr h),fun x hx => ?_⟩
      rcases hx with h|rfl|h
      · exact le _ (.inl h)
      · omega
      · exact le _ (.inr h)

end SummonDB.Portfolio.Materialize.Refresh

namespace SummonDB.Portfolio.Compiler.IndexLoad

def best {α : Type} (gain : α → Int) (incumbent : α) : List α → α
  | [] => incumbent
  | x :: xs => best gain (if gain x > gain incumbent then x else incumbent) xs

theorem best_step {α : Type} (gain : α → Int) (incumbent : α) (xs : List α) :
    gain incumbent ≤ gain (best gain incumbent xs) ∧
    ∀ x ∈ xs, gain x ≤ gain (best gain incumbent xs) := by
  induction xs generalizing incumbent with
  | nil => simp [best]
  | cons a xs ih =>
    rw [best]
    specialize ih (if gain a > gain incumbent then a else incumbent)
    rcases ih with ⟨h,hs⟩
    refine ⟨?_, fun x hx => ?_⟩
    · split at h <;> split <;> simp_all <;> omega
    · rcases List.mem_cons.mp hx with rfl | hx
      · split at h <;> split <;> simp_all <;> omega
      · exact hs x hx

end SummonDB.Portfolio.Compiler.IndexLoad

namespace SummonDB.Portfolio.Compiler.ReadFactor

def wins (raw work extra : Nat) : Bool :=
  decide (work + extra + raw / 10 < raw)

theorem wins_sound {raw work extra : Nat} (h : wins raw work extra) :
    work + extra < raw := by
  unfold wins at h
  have := of_decide_eq_true h
  omega

end SummonDB.Portfolio.Compiler.ReadFactor

/-! Physical decisions retain the backend's typed artifact, including dependent
proofs. Only the contract, resource estimate and objective are shared. -/
namespace SummonDB.Portfolio.Physical

structure Resources where
  stateBytes : Nat := 0
  writes : Nat := 0
  networkBytes : Nat := 0
  readBytes : Nat := 0
  lagMs : Nat := 0

structure Prices where
  stateByte : Nat
  write : Nat
  networkByte : Nat
  readByte : Nat
  lagMs : Nat

def Prices.total (p : Prices) (r : Resources) :=
  p.stateByte * r.stateBytes + p.write * r.writes + p.networkByte * r.networkBytes +
    p.readByte * r.readBytes + p.lagMs * r.lagMs

inductive Objective where
  | read
  | state
  | workload (prices : Prices)

def Objective.cost (o : Objective) (r : Resources) : Nat :=
  match o with
  | .read => r.readBytes
  | .state => r.stateBytes
  | .workload p => p.total r

structure Provided where
  upsertKeys : List (List String) := []
  appendInputs : Bool := false
  maintained : Bool := false
  frontierChecked : Bool := false

structure Required where
  upsertKey : Option (List String) := none
  appendInputs : Bool := false
  maintained : Option Bool := none
  frontierChecked : Bool := false
  maxStateBytes : Option Nat := none
  maxLagMs : Option Nat := none
  maxNetworkBytes : Option Nat := none
  maxWrites : Option Nat := none

def Required.accepts (r : Required) (p : Provided) (c : Resources) : Bool :=
  r.upsertKey.all p.upsertKeys.contains && (!r.appendInputs || p.appendInputs) &&
  r.maintained.all (· == p.maintained) && (!r.frontierChecked || p.frontierChecked) &&
  r.maxStateBytes.all (c.stateBytes ≤ ·) && r.maxLagMs.all (c.lagMs ≤ ·) &&
  r.maxNetworkBytes.all (c.networkBytes ≤ ·) && r.maxWrites.all (c.writes ≤ ·)

/-- A backend defines its own admission check, e.g. successful roundtrip.
For checked artifacts, the Lean type itself already enforces admission. -/
structure Policy (α : Type) where
  required : Required := {}
  provided : α → Provided := fun _ => {}
  admit : α → Bool := fun _ => true
  resources : α → Resources
  objective : Objective := .read
  /-- Optional backend score for objectives such as DAG critical path.
  Resource budgets still apply to the original resource vector. -/
  score : Option (α → Nat) := none

variable {α : Type}

def Policy.eligible (p : Policy α) (a : α) :=
  p.admit a && p.required.accepts (p.provided a) (p.resources a)

def Policy.cost (p : Policy α) (a : α) :=
  match p.score with
  | some score => score a
  | none => p.objective.cost (p.resources a)

def Policy.minimum (p : Policy α) (x : α) (xs : List α) :=
  Materialize.Refresh.choose p.cost x xs

theorem Policy.minimum_sound (p : Policy α) (x : α) (xs : List α) :
    p.minimum x xs ∈ x :: xs ∧ ∀ y ∈ x :: xs, p.cost (p.minimum x xs) ≤ p.cost y :=
  Materialize.Refresh.choose_sound _ _ _

def Policy.select (p : Policy α) (xs : List α) : Option α :=
  match xs.filter p.eligible with
  | [] => none
  | x :: rest => some (p.minimum x rest)

theorem Policy.select_sound (p : Policy α) (xs : List α) (w : α) (h : p.select xs = some w) :
    w ∈ xs ∧ p.eligible w ∧ ∀ a ∈ xs, p.eligible a → p.cost w ≤ p.cost a := by
  unfold select at h
  split at h
  · contradiction
  next x rest eq =>
    cases h
    have best := p.minimum_sound x rest
    have mem := best.1
    rw [← eq, List.mem_filter] at mem
    refine ⟨mem.1,mem.2,fun a ha ok => best.2 a ?_⟩
    rw [← eq, List.mem_filter]
    exact ⟨ha,ok⟩

theorem Policy.contract (p : Policy α) (xs : List α) (w : α) (h : p.select xs = some w) :
    p.admit w ∧ p.required.accepts (p.provided w) (p.resources w) :=
  by simpa only [eligible, Bool.and_eq_true] using (p.select_sound xs w h).2.1

variable {β : Type}

private def Policy.renderable (p : Policy α) (emit : α → Except String β) : Policy α :=
  {p with admit := fun a => p.admit a && (emit a).isOk}

/-- Only render the cheapest feasible plan on the normal path. When a target
rejects it, admit successful renderings and retry with the same objective. -/
def Policy.realize (p : Policy α) (xs : List α) (emit : α → Except String β) :
    Except String (α × β) :=
  match p.select xs with
  | none => .error "no eligible physical implementation"
  | some first =>
    match emit first with
    | .ok out => .ok (first,out)
    | .error reason =>
      match (p.renderable emit).select xs with
      | none => .error reason
      | some next => (emit next).map (next,·)

theorem Policy.realize_sound (p : Policy α) (xs : List α) (emit : α → Except String β)
    (w : α) (out : β) (h : p.realize xs emit = .ok (w,out)) :
    w ∈ xs ∧ p.eligible w ∧ emit w = .ok out ∧
    ∀ a ∈ xs, p.eligible a → (emit a).isOk → p.cost w ≤ p.cost a := by
  unfold realize at h
  split at h
  · contradiction
  next first hfirst =>
    split at h
    next v hv =>
      cases h
      obtain ⟨mem,ok,best⟩ := p.select_sound xs w hfirst
      exact ⟨mem,ok,hv,fun a ha ha' _ => best a ha ha'⟩
    next reason _ =>
      split at h
      · contradiction
      next next hnext =>
        obtain ⟨mem,ok,best⟩ := (p.renderable emit).select_sound xs next hnext
        cases he : emit next with
        | error e => simp [he, Except.map] at h
        | ok v =>
          simp only [he, Except.map, Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl,rfl⟩ := h
          simp only [eligible,renderable,Bool.and_eq_true] at ok
          refine ⟨mem,?_,he,fun a ha valid success => best a ha ?_⟩
          · simp only [eligible,Bool.and_eq_true]
            exact ⟨ok.1.1,ok.2⟩
          · simp only [eligible,renderable,Bool.and_eq_true] at valid ⊢
            exact ⟨⟨valid.1,success⟩,valid.2⟩

def reads (bytes : α → Nat) : Policy α :=
  {resources := fun a => {readBytes := bytes a}}

def states (bytes : α → Nat) : Policy α :=
  {resources := fun a => {stateBytes := bytes a}, objective := .state}

end SummonDB.Portfolio.Physical

namespace SummonDB.Portfolio.Factorization
export Materialize.Refresh (choose choose_sound)
export Compiler.IndexLoad (best best_step)
export Compiler.ReadFactor (wins wins_sound)
end SummonDB.Portfolio.Factorization
