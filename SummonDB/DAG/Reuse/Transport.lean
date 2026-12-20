import SummonDB.DAG.Inputs
import SummonDB.DAG.Validation

namespace SummonDB.DAG

/-! ## Reference-Respecting Tabulation and General Cache Transport

Provides a metadata-free interface for transporting cached `tabulate` results across
graph transformations (compaction, branch rewrites, rebuilds) beyond a common suffix. -/

theorem Node.mapRefs_comp (f g : Nat → Nat) (n : Node) :
    (n.mapRefs g).mapRefs f = n.mapRefs (f ∘ g) := by
  cases n <;> rfl

theorem Node.mapRefs_congr {f g : Nat → Nat} {n : Node}
    (h : ∀ r ∈ n.refs, f r = g r) :
    n.mapRefs f = n.mapRefs g := by
  cases n with
  | scan _ | values _ _ | tableFunctionScan _ => rfl
  | filter _ i | project _ i | «calc» _ _ i | aggregate _ i | sort _ _ _ i
  | window _ i | exchange _ i | sortExchange _ _ i | uncollect _ _ i
  | snapshot _ _ _ i | tableSpool i | matchRows _ i | tableModify _ _ i =>
    dsimp only [Node.mapRefs]; rw [h i (.head _)]
  | join _ _ i j | union _ i j | intersect _ i j | minus _ i j
  | correlate _ _ _ i j | repeatUnion _ i j | asofJoin _ i j =>
    dsimp only [Node.mapRefs]; rw [h i (.head _), h j (.tail _ (.head _))]

/-- A bottom-up transfer function `step` respects input reference remapping and depends
only on the values of `n.refs`. Both `Node.exec db` and schema/metadata transfers satisfy this. -/
structure RefRespecting {α : Type} (step : (Nat → α) → Node → α) : Prop where
  mapRefs : ∀ (get : Nat → α) (f : Nat → Nat) (n : Node),
    step get (n.mapRefs f) = step (get ∘ f) n
  congr : ∀ (get₁ get₂ : Nat → α) (n : Node),
    (∀ r ∈ n.refs, get₁ r = get₂ r) → step get₁ n = step get₂ n

theorem refRespecting_exec (db : DB) : RefRespecting (Node.exec db) where
  mapRefs get f n := mapRefs_exec db n f get
  congr get₁ get₂ n h := exec_congr db n get₁ get₂ h

theorem read_tabulate_getElem? {α : Type} [Inhabited α] (step : (Nat → α) → Node → α)
    (g : Graph) (i : Nat) (n : Node) (h : g[i]? = some n) :
    read (tabulate step g) i = step (fun r => read (tabulate step g) (i + 1 + r)) n := by
  induction g generalizing i with
  | nil => cases h
  | cons hd tl ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      have harg : (fun r => read (tabulate step (hd :: tl)) (0 + 1 + r)) = read (tabulate step tl) := by
        funext r
        have : 0 + 1 + r = r + 1 := by omega
        rw [this, tabulate, read_cons]
      rw [harg]
      rfl
    | succ i =>
      simp only [List.getElem?_cons_succ] at h
      have hrec := ih i h
      have harg : (fun r => read (tabulate step (hd :: tl)) (i + 1 + 1 + r)) =
          (fun r => read (tabulate step tl) (i + 1 + r)) := by
        funext r
        have : i + 1 + 1 + r = (i + 1 + r) + 1 := by omega
        rw [this, tabulate, read_cons]
      rw [harg]
      exact hrec

/-- Look up a mapped old offset from a list-backed reuse table. -/
def lookupReuse (xs : List (Option Nat)) (i : Nat) : Option Nat :=
  match xs[i]? with
  | some v => v
  | none => none

@[simp] theorem lookupReuse_nil (i : Nat) : lookupReuse [] i = none := rfl
@[simp] theorem lookupReuse_cons_zero (a : Option Nat) (xs : List (Option Nat)) :
    lookupReuse (a :: xs) 0 = a := rfl
@[simp] theorem lookupReuse_cons_succ (a : Option Nat) (xs : List (Option Nat)) (i : Nat) :
    lookupReuse (a :: xs) (i + 1) = lookupReuse xs i := rfl

/-- A partial map `φ : Nat → Option Nat` from offsets in `u` to offsets in `g` is a valid
reuse map when every mapped node `u[i]` is obtained from `g[j]` by remapping its references
to inputs that `φ` maps back to the corresponding inputs of `g[j]`. -/
def ValidReuseMap (g u : Graph) (φ : Nat → Option Nat) : Prop :=
  ∀ i j, φ i = some j →
    i < u.length ∧ j < g.length ∧
    ∃ n_u n_g f,
      u[i]? = some n_u ∧
      g[j]? = some n_g ∧
      n_u = n_g.mapRefs f ∧
      ∀ r ∈ n_g.refs, φ (i + 1 + f r) = some (j + 1 + r)

theorem ValidReuseMap.id (g : Graph) (hv : valid g = true) :
    ValidReuseMap g g (fun i => if i < g.length then some i else none) := by
  intro i j h
  dsimp only at h
  split at h
  · rename_i hlt
    injection h with hij
    subst hij
    have hn : g[i]? = some g[i] := List.getElem?_eq_getElem hlt
    refine ⟨hlt, hlt, g[i], g[i], fun x => x, hn, hn, by cases g[i] <;> rfl, ?_⟩
    intro r hr
    have hlt' : i + 1 + r < g.length := by
      have aux : ∀ (g : Graph) (i : Nat) (n : Node), valid g = true → g[i]? = some n →
          ∀ r ∈ n.refs, i + 1 + r < g.length := by
        intro g
        induction g with
        | nil => intro i n _ h; simp at h
        | cons hd tl ih =>
          intro i n hv h r hr
          simp only [valid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hv
          cases i with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at h
            subst h
            have := hv.1 r hr
            simp only [List.length_cons]
            omega
          | succ i =>
            simp only [List.getElem?_cons_succ] at h
            have := ih i n hv.2 h r hr
            simp only [List.length_cons]
            omega
      exact aux g i g[i] hv hn r hr
    simp [hlt']
  · cases h

/-- Transport law for cached `tabulate` values along any `ValidReuseMap`.
Every mapped node in `u` evaluates to the exact same cached value as its counterpart in `g`. -/
theorem tabulate_transport {α : Type} [Inhabited α]
    {step : (Nat → α) → Node → α} (hstep : RefRespecting step)
    {g u : Graph} {φ : Nat → Option Nat} (hφ : ValidReuseMap g u φ)
    {i j : Nat} (hij : φ i = some j) :
    read (tabulate step u) i = read (tabulate step g) j := by
  suffices ∀ d i j, u.length - i ≤ d → φ i = some j →
      read (tabulate step u) i = read (tabulate step g) j by
    exact this (u.length - i) i j (Nat.le_refl _) hij
  intro d
  induction d with
  | zero =>
    intro i j hd hij
    have hi := (hφ i j hij).1
    omega
  | succ d ih =>
    intro i j hd hij
    obtain ⟨hi, _, n_u, n_g, f, hu, hg, hmap, hrefs⟩ := hφ i j hij
    rw [read_tabulate_getElem? step u i n_u hu, read_tabulate_getElem? step g j n_g hg,
      hmap, hstep.mapRefs]
    apply hstep.congr
    intro r hr
    have hchild := hrefs r hr
    exact ih (i + 1 + f r) (j + 1 + r) (by omega) hchild

/-- Specialization of `tabulate_transport` to relational `tables` evaluation. -/
theorem tables_transport (db : DB) {g u : Graph} {φ : Nat → Option Nat}
    (hφ : ValidReuseMap g u φ) {i j : Nat} (hij : φ i = some j) :
    read (tables db u) i = read (tables db g) j :=
  tabulate_transport (refRespecting_exec db) hφ hij

/-- Check whether `n_u` equals `n_g` after translating every input `r` of `n_g` via `φ`
starting from absolute positions `i` (in `u`) and `j` (in `g`). -/
def nodeMatchesUnder (φ : Nat → Option Nat) (i j : Nat) (n_u n_g : Node) : Bool :=
  let okRefs := n_u.refs.length == n_g.refs.length &&
    (n_u.refs.zip n_g.refs).all fun (ru, rg) => φ (i + 1 + ru) == some (j + 1 + rg)
  okRefs && (n_g.mapRefs (fun rg =>
    match (n_u.refs.zip n_g.refs).find? (fun p => p.2 == rg) with
    | some (ru, _) => ru
    | none => 0) == n_u)

theorem nodeMatchesUnder_sound {φ : Nat → Option Nat} {i j : Nat} {n_u n_g : Node}
    (h : nodeMatchesUnder φ i j n_u n_g = true) :
    ∃ f, n_u = n_g.mapRefs f ∧ ∀ r ∈ n_g.refs, φ (i + 1 + f r) = some (j + 1 + r) := by
  unfold nodeMatchesUnder at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨hlen, hall⟩, hmap⟩ := h
  let f : Nat → Nat := fun rg =>
    match (n_u.refs.zip n_g.refs).find? (fun p => p.2 == rg) with
    | some (ru, _) => ru
    | none => 0
  refine ⟨f, hmap.symm, ?_⟩
  intro rg hrg
  have hex : ∃ ru, (ru, rg) ∈ n_u.refs.zip n_g.refs := by
    obtain ⟨k, hkg, heq⟩ := List.mem_iff_getElem.mp hrg
    have hku : k < n_u.refs.length := by omega
    refine ⟨n_u.refs[k], List.mem_iff_getElem.mpr ⟨k, by simp [List.length_zip]; omega, ?_⟩⟩
    simp [heq]
  have hfind : ∃ ru, (n_u.refs.zip n_g.refs).find? (fun p => p.2 == rg) = some (ru, rg) := by
    obtain ⟨ru0, hmem0⟩ := hex
    cases hf : (n_u.refs.zip n_g.refs).find? (fun p => p.2 == rg) with
    | none =>
      have hfalse := List.find?_eq_none.mp hf (ru0, rg) hmem0
      simp at hfalse
    | some p =>
      have hp := List.find?_some hf
      simp only [beq_iff_eq] at hp
      rcases p with ⟨ru, rg'⟩
      simp only at hp
      subst hp
      exact ⟨ru, rfl⟩
  obtain ⟨ru, hru⟩ := hfind
  have hmem := List.mem_of_find?_eq_some hru
  have hval := hall (ru, rg) hmem
  simp only [beq_iff_eq] at hval
  simpa [f, hru] using hval

/-- Find an offset `j < g.length` whose node matches `n_u` at offset `i` under `φ`.
Tries the suffix-aligned offset first so common suffixes match in O(1) probes. -/
def findMatchingOld (g : Graph) (φ : Nat → Option Nat) (i uLen : Nat) (n_u : Node) : Option Nat :=
  let suffixHint := g.length - (uLen - i)
  let tryIdx (j : Nat) : Bool :=
    match g[j]? with
    | some n_g => nodeMatchesUnder φ i j n_u n_g
    | none => false
  if suffixHint < g.length && tryIdx suffixHint then
    some suffixHint
  else
    (List.range g.length).find? tryIdx

theorem findMatchingOld_sound (g : Graph) (φ : Nat → Option Nat) (i uLen : Nat) (n_u : Node)
    {j : Nat} (h : findMatchingOld g φ i uLen n_u = some j) :
    j < g.length ∧ ∃ n_g f, g[j]? = some n_g ∧ n_u = n_g.mapRefs f ∧
      ∀ r ∈ n_g.refs, φ (i + 1 + f r) = some (j + 1 + r) := by
  unfold findMatchingOld at h
  dsimp only at h
  let hint := g.length - (uLen - i)
  let tryIdx : Nat → Bool := fun j =>
    match g[j]? with
    | some n_g => nodeMatchesUnder φ i j n_u n_g
    | none => false
  change (if decide (hint < g.length) && tryIdx hint then some hint else (List.range g.length).find? tryIdx) = some j at h
  by_cases hcond : (decide (hint < g.length) && tryIdx hint) = true
  · rw [if_pos hcond] at h
    injection h with hj
    subst hj
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    rcases hcond with ⟨hlt, hmatch⟩
    dsimp only [tryIdx] at hmatch
    cases hg : g[hint]? with
    | none => simp [hg] at hmatch
    | some n_g =>
      simp only [hg] at hmatch
      obtain ⟨f, hf, hrefs⟩ := nodeMatchesUnder_sound hmatch
      exact ⟨hlt, n_g, f, rfl, hf, hrefs⟩
  · rw [if_neg hcond] at h
    have hmem := List.mem_of_find?_eq_some h
    have hmatch := List.find?_some h
    have hlt := List.mem_range.mp hmem
    dsimp only [tryIdx] at hmatch
    cases hg : g[j]? with
    | none => simp [hg] at hmatch
    | some n_g =>
      simp only [hg] at hmatch
      obtain ⟨f, hf, hrefs⟩ := nodeMatchesUnder_sound hmatch
      exact ⟨hlt, n_g, f, rfl, hf, hrefs⟩

/-- Bottom-up structural reuse matcher: for each offset `i` in `u`, computes `some j` when
`u[i]` structurally matches `g[j]` with all inputs already mapped into `g`.
Strictly generalizes common-suffix reuse to unaffected nodes anywhere in the DAG. -/
def findReuseMapAux (g : Graph) (uLen : Nat) : Graph → Nat → List (Option Nat)
  | [], _ => []
  | n_u :: rest, i =>
    let tailMap := findReuseMapAux g uLen rest (i + 1)
    let φ : Nat → Option Nat := fun k =>
      if k < i + 1 then none else lookupReuse tailMap (k - (i + 1))
    let hit := findMatchingOld g φ i uLen n_u
    hit :: tailMap

def findReuseMap (g u : Graph) : List (Option Nat) :=
  findReuseMapAux g u.length u 0

theorem findReuseMapAux_length (g : Graph) (uLen : Nat) (u : Graph) (i : Nat) :
    (findReuseMapAux g uLen u i).length = u.length := by
  induction u generalizing i with
  | nil => rfl
  | cons _ rest ih => simp [findReuseMapAux, ih]

theorem findReuseMap_length (g u : Graph) :
    (findReuseMap g u).length = u.length :=
  findReuseMapAux_length g u.length u 0

private theorem findReuseMapAux_valid (g : Graph) (uLen : Nat) (u : Graph) (base : Nat) :
    ∀ k j, lookupReuse (findReuseMapAux g uLen u base) k = some j →
      k < u.length ∧ j < g.length ∧
      ∃ n_u n_g f,
        u[k]? = some n_u ∧
        g[j]? = some n_g ∧
        n_u = n_g.mapRefs f ∧
        ∀ r ∈ n_g.refs, lookupReuse (findReuseMapAux g uLen u base) (k + 1 + f r) = some (j + 1 + r) := by
  induction u generalizing base with
  | nil =>
    intro k j h
    simp [findReuseMapAux] at h
  | cons n_u rest ih =>
    intro k j h
    rw [findReuseMapAux] at h
    cases k with
    | zero =>
      rw [lookupReuse_cons_zero] at h
      obtain ⟨hj, n_g, f, hg, hmap, hrefs⟩ := findMatchingOld_sound g _ base uLen n_u h
      refine ⟨by simp, hj, n_u, n_g, f, rfl, hg, hmap, ?_⟩
      intro r hr
      have hchild := hrefs r hr
      have hnotlt : ¬ (base + 1 + f r < base + 1) := by omega
      rw [if_neg hnotlt] at hchild
      have hsub : base + 1 + f r - (base + 1) = f r := by omega
      rw [hsub] at hchild
      have hidx : 0 + 1 + f r = f r + 1 := by omega
      rw [hidx, findReuseMapAux, lookupReuse_cons_succ]
      exact hchild
    | succ k =>
      rw [lookupReuse_cons_succ] at h
      obtain ⟨hk, hj, n_u', n_g, f, hu, hg, hmap, hrefs⟩ := ih (base + 1) k j h
      refine ⟨by simp; omega, hj, n_u', n_g, f, hu, hg, hmap, ?_⟩
      intro r hr
      have hidx : k + 1 + 1 + f r = (k + 1 + f r) + 1 := by omega
      rw [hidx, findReuseMapAux, lookupReuse_cons_succ]
      exact hrefs r hr

theorem findReuseMap_valid (g u : Graph) :
    ValidReuseMap g u (lookupReuse (findReuseMap g u)) :=
  findReuseMapAux_valid g u.length u 0

/-- Tabulate `u` while reusing cached entries from `oldCache` (of `g`) whenever `reuse`
provides a mapped old offset `some j`, avoiding recomputation of `step`. -/
def tabulateReuse {α : Type} [Inhabited α] (step : (Nat → α) → Node → α)
    (oldCache : List α) : Graph → List (Option Nat) → List α
  | [], _ => []
  | n :: rest, r :: rs =>
    let tail := tabulateReuse step oldCache rest rs
    let val := match r with
      | some j => read oldCache j
      | none => step (read tail) n
    val :: tail
  | n :: rest, [] =>
    let tail := tabulateReuse step oldCache rest []
    step (read tail) n :: tail

/-- Count how many nodes `tabulateReuse` actually computes (cache misses) vs reuses (cache hits). -/
structure ReuseStats where
  totalNodes : Nat
  reusedNodes : Nat
  recomputedNodes : Nat
  deriving Repr, DecidableEq

def reuseStats (reuse : List (Option Nat)) : ReuseStats :=
  let reused := reuse.countP Option.isSome
  { totalNodes := reuse.length
    reusedNodes := reused
    recomputedNodes := reuse.length - reused }

theorem tabulateReuse_eq {α : Type} [Inhabited α]
    {step : (Nat → α) → Node → α} (hstep : RefRespecting step)
    {g u : Graph} {oldCache : List α} {reuse : List (Option Nat)}
    (hc : oldCache = tabulate step g)
    (hvalid : ValidReuseMap g u (lookupReuse reuse)) :
    tabulateReuse step oldCache u reuse = tabulate step u := by
  induction u generalizing reuse with
  | nil => rfl
  | cons n rest ih =>
    cases reuse with
    | nil =>
      have htail : ValidReuseMap g rest (lookupReuse []) := by
        intro i j h; simp at h
      simp only [tabulateReuse, tabulate, ih htail]
    | cons r rs =>
      have htail : ValidReuseMap g rest (lookupReuse rs) := by
        intro i j h
        have h' := hvalid (i + 1) j (by simpa using h)
        obtain ⟨hi, hj, n_u, n_g, f, hu, hg, hmap, hrefs⟩ := h'
        refine ⟨by simp at hi; omega, hj, n_u, n_g, f, hu, hg, hmap, ?_⟩
        intro ref href
        have hidx : i + 1 + 1 + f ref = (i + 1 + f ref) + 1 := by omega
        have hr := hrefs ref href
        rw [hidx, lookupReuse_cons_succ] at hr
        exact hr
      simp only [tabulateReuse, ih htail, tabulate]
      cases r with
      | none => rfl
      | some j =>
        dsimp only
        rw [hc]
        have h0 : read (tabulate step (n :: rest)) 0 = read (tabulate step g) j :=
          tabulate_transport hstep hvalid (i := 0) (j := j) rfl
        have hval : read (tabulate step g) j = step (read (tabulate step rest)) n := by
          simpa [tabulate, read] using h0.symm
        rw [hval]

end SummonDB.DAG
