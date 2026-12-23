/- Port of ~/orchiddb/cypher-lean @ 42a2cfa, CypherLean/Factorization/ZSet.lean. -/
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Verified DBSP Z-Set Incremental View Maintenance Delta Rules (`stream.incremental`)

Formalizes the DBSP (Database Stream Processor) Z-set algebraic model for incremental
view maintenance (IVM) and proves all core incrementalization delta theorems:

1. **Z-Set Algebra (`ZSet`)**:
   Integer-weighted multisets `ZSet α := α → Int` forming an abelian group under
   `zZero`, `zAdd`, `zNeg`, `zSub`, with scalar multiplication `zScale` and list
   embedding `zOfList`.
2. **Relational Operators on Z-Sets**:
   - `zFilter`: selection predicate
   - `zUnion`: multiset / Z-set union (`zAdd`)
   - `zProject`: finite-domain projection / map
   - `zJoin` and `zEquiJoin`: Cartesian product and equi-join
   - `zGroupCount`: group-by `COUNT` aggregation
   - `zGroupSum`: group-by `SUM` aggregation
3. **Verified DBSP Delta Theorems**:
   - `zFilter_delta`: linearity of selection
   - `zUnion_delta`: linearity of union
   - `zProject_delta`: linearity of projection
   - `zJoin_delta` & `zEquiJoin_delta`: bilinearity of join
     `J(s1 + d1, s2 + d2) = J(s1, s2) + J(s1, d2) + J(d1, s2) + J(d1, d2)`
   - `zGroupCount_delta`: linearity of incremental `COUNT`
   - `zGroupSum_delta`: linearity of incremental `SUM`
4. **Discrete-Time Z-Set Streams & Fundamental Theorem of DBSP**:
   - `ZStream`, `zStreamDelay`, `zStreamDiff`, `zStreamIntegrate`, `zLift`, `zIncrementalize`
   - `zStreamIntegrate_diff`: `integrate (diff s) = s`
   - `zStreamDiff_integrate`: `diff (integrate s) = s`
   - `zIncrementalize_linear`: `op^Δ = op` for every linear operator
   - `zJoinStream_delta`: `D(s1 ⋈ s2) = z⁻¹(s1) ⋈ D(s2) + D(s1) ⋈ z⁻¹(s2) + D(s1) ⋈ D(s2)`
-/

namespace SummonDB.Portfolio.Algebra.Materialize

/-! ## Z-Set Model and Abelian Group Operations -/

/-- A Z-set (integer-weighted multiset) over element type `α`.
Positive weights represent insertions/multiplicities, negative weights represent deletions,
and zero represents absence. -/
abbrev ZSet (α : Type) := α → Int

/-- The empty Z-set (all weights zero). -/
def zZero {α : Type} : ZSet α := fun _ => 0

/-- Pointwise addition of two Z-sets (Z-set union / delta application). -/
def zAdd {α : Type} (z1 z2 : ZSet α) : ZSet α := fun x => z1 x + z2 x

/-- Pointwise negation of a Z-set (retraction / deletion). -/
def zNeg {α : Type} (z : ZSet α) : ZSet α := fun x => -z x

/-- Pointwise subtraction of two Z-sets (`z1 - z2`). -/
def zSub {α : Type} (z1 z2 : ZSet α) : ZSet α := fun x => z1 x - z2 x

/-- Scalar multiplication of a Z-set by an integer multiplicity `c`. -/
def zScale {α : Type} (c : Int) (z : ZSet α) : ZSet α := fun x => c * z x

/-- Embed a finite list (bag) of elements into a `ZSet` using element counts as weights. -/
def zOfList {α : Type} [DecidableEq α] (xs : List α) : ZSet α :=
  fun x => (xs.count x : Int)

/-! ### Basic Z-Set Algebraic Laws -/

theorem zAdd_comm {α : Type} (z1 z2 : ZSet α) : zAdd z1 z2 = zAdd z2 z1 :=
  add_comm z1 z2

theorem zAdd_assoc {α : Type} (z1 z2 z3 : ZSet α) :
    zAdd (zAdd z1 z2) z3 = zAdd z1 (zAdd z2 z3) :=
  add_assoc z1 z2 z3

theorem zAdd_zZero {α : Type} (z : ZSet α) : zAdd z zZero = z :=
  add_zero z

theorem zZero_zAdd {α : Type} (z : ZSet α) : zAdd zZero z = z :=
  zero_add z

theorem zAdd_zNeg {α : Type} (z : ZSet α) : zAdd z (zNeg z) = zZero :=
  add_neg_cancel z

theorem zSub_eq_zAdd_zNeg {α : Type} (z1 z2 : ZSet α) :
    zSub z1 z2 = zAdd z1 (zNeg z2) :=
  sub_eq_add_neg z1 z2

theorem zAdd_zSub_cancel {α : Type} (z1 z2 : ZSet α) :
    zAdd z1 (zSub z2 z1) = z2 :=
  add_sub_cancel z1 z2

theorem zSub_zAdd_cancel {α : Type} (z1 z2 : ZSet α) :
    zSub (zAdd z1 z2) z1 = z2 :=
  add_sub_cancel_left z1 z2

theorem zScale_zAdd {α : Type} (c : Int) (z1 z2 : ZSet α) :
    zScale c (zAdd z1 z2) = zAdd (zScale c z1) (zScale c z2) := by
  funext x; simp only [zScale, zAdd, Int.mul_add]

theorem zOfList_append {α : Type} [DecidableEq α] (xs ys : List α) :
    zOfList (xs ++ ys) = zAdd (zOfList xs) (zOfList ys) := by
  funext x; simp only [zOfList, zAdd, List.count_append, Int.natCast_add]

/-! ## Finite-Domain Summation Helper -/

/-- Sum an integer-valued function `g` over a finite domain list `dom`. -/
private def dbspSumOver {α : Type} (dom : List α) (g : α → Int) : Int :=
  (dom.map g).sum

private theorem dbspSumOver_add {α : Type} (dom : List α) (g1 g2 : α → Int) :
    dbspSumOver dom (fun a => g1 a + g2 a) = dbspSumOver dom g1 + dbspSumOver dom g2 :=
  List.sum_map_add

private theorem dbspSumOver_zero {α : Type} (dom : List α) :
    dbspSumOver dom (fun _ => 0) = 0 :=
  List.sum_map_zero

/-! ## Relational Operators on Z-Sets -/

/-- Selection (filter) on a Z-set: retains weights of elements satisfying `p`, zeros others. -/
def zFilter {α : Type} (p : α → Bool) (z : ZSet α) : ZSet α :=
  fun x => if p x then z x else 0

/-- Union on Z-sets: pointwise addition of weights. -/
def zUnion {α : Type} (z1 z2 : ZSet α) : ZSet α :=
  zAdd z1 z2

/-- Finite-domain projection (`SELECT f(x)`) on a Z-set: sums weights of all `a ∈ dom`
mapping to each output tuple `b`. -/
def zProject {α β : Type} [DecidableEq β] (dom : List α) (f : α → β) (z : ZSet α) : ZSet β :=
  fun b => dbspSumOver dom (fun a => if f a == b then z a else 0)

/-- Cartesian product (join) of two Z-sets: multiplies weights of paired elements. -/
def zJoin {α β : Type} (z1 : ZSet α) (z2 : ZSet β) : ZSet (α × β) :=
  fun ab => z1 ab.1 * z2 ab.2

/-- Equi-join of two Z-sets on join keys `k1 : α → κ` and `k2 : β → κ`. -/
def zEquiJoin {α β κ : Type} [DecidableEq κ]
    (k1 : α → κ) (k2 : β → κ) (z1 : ZSet α) (z2 : ZSet β) : ZSet (α × β) :=
  zFilter (fun ab => k1 ab.1 == k2 ab.2) (zJoin z1 z2)

/-- Group-by `COUNT` over finite domain `dom`: maps each group key `k` to the net
integer count `∑_{a ∈ dom, key a = k} z a`. -/
def zGroupCount {α κ : Type} [DecidableEq κ] (dom : List α) (key : α → κ) (z : ZSet α) : ZSet κ :=
  zProject dom key z

/-- Group-by `SUM` over finite domain `dom`: maps each group key `k` to the weighted
sum `∑_{a ∈ dom, key a = k} z a * val a`. -/
def zGroupSum {α κ : Type} [DecidableEq κ]
    (dom : List α) (key : α → κ) (val : α → Int) (z : ZSet α) : ZSet κ :=
  fun k => dbspSumOver dom (fun a => if key a == k then z a * val a else 0)

theorem zGroupCount_singleton {α κ : Type} [DecidableEq κ] (a : α) (key : α → κ) (z : ZSet α) :
    zGroupCount [a] key z = fun k => if key a = k then z a else 0 := by
  funext k
  simp [zGroupCount, zProject, dbspSumOver]

theorem zGroupSum_singleton {α κ : Type} [DecidableEq κ] (a : α) (key : α → κ)
    (val : α → Int) (z : ZSet α) :
    zGroupSum [a] key val z = fun k => if key a = k then z a * val a else 0 := by
  funext k
  simp [zGroupSum, dbspSumOver]

/-! ## Verified DBSP Incrementalization Delta Theorems -/

/-- **Filter Delta Theorem (Linear)**:
`σ_p(s + Δ) = σ_p(s) + σ_p(Δ)`. -/
theorem zFilter_delta {α : Type} (p : α → Bool) (s d : ZSet α) :
    zFilter p (zAdd s d) = zAdd (zFilter p s) (zFilter p d) := by
  funext x
  simp only [zFilter, zAdd]
  cases p x <;> simp

/-- **Union Delta Theorem (Linear)**:
`(s1 + Δ1) ∪ (s2 + Δ2) = (s1 ∪ s2) + (Δ1 ∪ Δ2)`. -/
theorem zUnion_delta {α : Type} (s1 d1 s2 d2 : ZSet α) :
    zUnion (zAdd s1 d1) (zAdd s2 d2) = zAdd (zUnion s1 s2) (zUnion d1 d2) := by
  funext x
  simp only [zUnion, zAdd]
  omega

/-- **Project Delta Theorem (Linear)**:
`π_f(s + Δ) = π_f(s) + π_f(Δ)`. -/
theorem zProject_delta {α β : Type} [DecidableEq β]
    (dom : List α) (f : α → β) (s d : ZSet α) :
    zProject dom f (zAdd s d) = zAdd (zProject dom f s) (zProject dom f d) := by
  funext b
  simp only [zProject, zAdd]
  have hfn :
      (fun a => if f a == b then s a + d a else 0) =
      (fun a => (if f a == b then s a else 0) + (if f a == b then d a else 0)) := by
    funext a
    cases f a == b <;> simp
  rw [hfn, dbspSumOver_add]

/-- **Join Delta Theorem (Bilinear)**:
`(s1 + Δ1) ⋈ (s2 + Δ2) = (s1 ⋈ s2) + (s1 ⋈ Δ2) + (Δ1 ⋈ s2) + (Δ1 ⋈ Δ2)`. -/
theorem zJoin_delta {α β : Type} (s1 d1 : ZSet α) (s2 d2 : ZSet β) :
    zJoin (zAdd s1 d1) (zAdd s2 d2) =
      zAdd (zJoin s1 s2) (zAdd (zJoin s1 d2) (zAdd (zJoin d1 s2) (zJoin d1 d2))) := by
  funext ⟨a, b⟩
  simp only [zJoin, zAdd]
  rw [Int.add_mul, Int.mul_add, Int.mul_add]
  omega

/-- **Equi-Join Delta Theorem (Bilinear)**:
`(s1 + Δ1) ⋈_{k1=k2} (s2 + Δ2) = (s1 ⋈ s2) + (s1 ⋈ Δ2) + (Δ1 ⋈ s2) + (Δ1 ⋈ Δ2)`. -/
theorem zEquiJoin_delta {α β κ : Type} [DecidableEq κ]
    (k1 : α → κ) (k2 : β → κ) (s1 d1 : ZSet α) (s2 d2 : ZSet β) :
    zEquiJoin k1 k2 (zAdd s1 d1) (zAdd s2 d2) =
      zAdd (zEquiJoin k1 k2 s1 s2)
        (zAdd (zEquiJoin k1 k2 s1 d2)
          (zAdd (zEquiJoin k1 k2 d1 s2) (zEquiJoin k1 k2 d1 d2))) := by
  unfold zEquiJoin
  rw [zJoin_delta, zFilter_delta, zFilter_delta, zFilter_delta]

/-- **Group-By COUNT Delta Theorem (Linear)**:
`COUNT_key(s + Δ) = COUNT_key(s) + COUNT_key(Δ)`. -/
theorem zGroupCount_delta {α κ : Type} [DecidableEq κ]
    (dom : List α) (key : α → κ) (s d : ZSet α) :
    zGroupCount dom key (zAdd s d) = zAdd (zGroupCount dom key s) (zGroupCount dom key d) :=
  zProject_delta dom key s d

/-- **Group-By SUM Delta Theorem (Linear)**:
`SUM_{key, val}(s + Δ) = SUM_{key, val}(s) + SUM_{key, val}(Δ)`. -/
theorem zGroupSum_delta {α κ : Type} [DecidableEq κ]
    (dom : List α) (key : α → κ) (val : α → Int) (s d : ZSet α) :
    zGroupSum dom key val (zAdd s d) =
      zAdd (zGroupSum dom key val s) (zGroupSum dom key val d) := by
  funext k
  simp only [zGroupSum, zAdd]
  have hfn :
      (fun a => if key a == k then (s a + d a) * val a else 0) =
      (fun a => (if key a == k then s a * val a else 0) +
                (if key a == k then d a * val a else 0)) := by
    funext a
    cases key a == k <;> simp [Int.add_mul]
  rw [hfn, dbspSumOver_add]

/-! ### Zero-Preservation and Subtraction Linearity -/

theorem zFilter_zZero {α : Type} (p : α → Bool) :
    zFilter p (zZero : ZSet α) = zZero := by
  funext x; simp only [zFilter, zZero]; cases p x <;> rfl

theorem zProject_zZero {α β : Type} [DecidableEq β] (dom : List α) (f : α → β) :
    zProject dom f (zZero : ZSet α) = zZero := by
  funext b
  simp only [zProject, zZero]
  have hfn : (fun a => if f a == b then (0 : Int) else 0) = (fun _ => 0) := by
    funext a; cases f a == b <;> rfl
  rw [hfn, dbspSumOver_zero]

theorem zGroupCount_zZero {α κ : Type} [DecidableEq κ] (dom : List α) (key : α → κ) :
    zGroupCount dom key (zZero : ZSet α) = zZero :=
  zProject_zZero dom key

theorem zGroupSum_zZero {α κ : Type} [DecidableEq κ]
    (dom : List α) (key : α → κ) (val : α → Int) :
    zGroupSum dom key val (zZero : ZSet α) = zZero := by
  funext k
  simp only [zGroupSum, zZero]
  have hfn : (fun a => if key a == k then (0 : Int) * val a else 0) = (fun _ => 0) := by
    funext a; cases key a == k <;> simp
  rw [hfn, dbspSumOver_zero]

theorem zJoin_zZero_left {α β : Type} (z : ZSet β) :
    zJoin (zZero : ZSet α) z = zZero := by
  funext ⟨a, b⟩; simp [zJoin, zZero]

theorem zJoin_zZero_right {α β : Type} (z : ZSet α) :
    zJoin z (zZero : ZSet β) = zZero := by
  funext ⟨a, b⟩; simp [zJoin, zZero]

/-! ## Discrete-Time Z-Set Streams & Fundamental Theorem of DBSP -/

/-- A discrete-time stream of Z-sets indexed by logical timestamp `t : Nat`. -/
abbrev ZStream (α : Type) := Nat → ZSet α

/-- Unit delay operator `z⁻¹` on a Z-set stream: outputs `zZero` at `t = 0` and
`s n` at `t = n + 1`. -/
def zStreamDelay {α : Type} (s : ZStream α) : ZStream α
  | 0 => zZero
  | n + 1 => s n

/-- Differentiation operator `D` on a Z-set stream: `D(s)[t] = s[t] - z⁻¹(s)[t]`. -/
def zStreamDiff {α : Type} (s : ZStream α) : ZStream α
  | 0 => s 0
  | n + 1 => zSub (s (n + 1)) (s n)

/-- Integration operator `I` on a Z-set stream: cumulative prefix sum of Z-sets. -/
def zStreamIntegrate {α : Type} (s : ZStream α) : ZStream α
  | 0 => s 0
  | n + 1 => zAdd (zStreamIntegrate s n) (s (n + 1))

/-- Pointwise lifting of a stateless Z-set operator `op` to a stream operator `↑op`. -/
def zLift {α β : Type} (op : ZSet α → ZSet β) (s : ZStream α) : ZStream β :=
  fun t => op (s t)

/-- DBSP incrementalized version `op^Δ = D ∘ (↑op) ∘ I` of a stateless Z-set operator `op`. -/
def zIncrementalize {α β : Type} (op : ZSet α → ZSet β) (ds : ZStream α) : ZStream β :=
  zStreamDiff (zLift op (zStreamIntegrate ds))

/-- **Fundamental Theorem of DBSP (I ∘ D = id)**:
Integrating the differentiated stream recovers the original stream identically. -/
theorem zStreamIntegrate_diff {α : Type} (s : ZStream α) :
    zStreamIntegrate (zStreamDiff s) = s := by
  funext t
  induction t with
  | zero => rfl
  | succ n ih =>
    simp only [zStreamIntegrate, zStreamDiff, ih]
    exact zAdd_zSub_cancel (s n) (s (n + 1))

/-- **Fundamental Theorem of DBSP (D ∘ I = id)**:
Differentiating the integrated stream recovers the original delta stream identically. -/
theorem zStreamDiff_integrate {α : Type} (s : ZStream α) :
    zStreamDiff (zStreamIntegrate s) = s := by
  funext t
  cases t with
  | zero => rfl
  | succ n =>
    simp only [zStreamDiff, zStreamIntegrate]
    exact zSub_zAdd_cancel (zStreamIntegrate s n) (s (n + 1))

/-- An additive map acts directly on each signed update, even for retractions. -/
theorem zIncrementalize_addHom {α β : Type} (op : ZSet α →+ ZSet β) (ds : ZStream α) :
    zIncrementalize op ds = zLift op ds := by
  funext t
  cases t with
  | zero => rfl
  | succ n =>
    simp only [zIncrementalize, zStreamDiff, zLift, zStreamIntegrate]
    change op (zStreamIntegrate ds n + ds (n + 1)) - op (zStreamIntegrate ds n) = _
    rw [map_add, add_sub_cancel_left]

/-- **DBSP Linear Incrementalization Theorem (`op^Δ = ↑op`)**:
For any additive operator `op` (`op(s + d) = op(s) + op(d)`), its DBSP incrementalization
`D ∘ (↑op) ∘ I` equals `↑op` directly — no state is required! -/
theorem zIncrementalize_linear {α β : Type} (op : ZSet α → ZSet β)
    (hLin : ∀ s d, op (zAdd s d) = zAdd (op s) (op d))
    (ds : ZStream α) :
    zIncrementalize op ds = zLift op ds :=
  zIncrementalize_addHom (AddMonoidHom.mk' op hLin) ds

/-- Corollary: incrementalizing `zFilter` is stateless (`zFilter^Δ = ↑zFilter`). -/
theorem zIncrementalize_zFilter {α : Type} (p : α → Bool) (ds : ZStream α) :
    zIncrementalize (zFilter p) ds = zLift (zFilter p) ds :=
  zIncrementalize_linear (zFilter p) (zFilter_delta p) ds

/-- Corollary: incrementalizing `zProject` is stateless (`zProject^Δ = ↑zProject`). -/
theorem zIncrementalize_zProject {α β : Type} [DecidableEq β]
    (dom : List α) (f : α → β) (ds : ZStream α) :
    zIncrementalize (zProject dom f) ds = zLift (zProject dom f) ds :=
  zIncrementalize_linear (zProject dom f) (zProject_delta dom f) ds

/-- Corollary: incrementalizing `zGroupCount` is stateless (`zGroupCount^Δ = ↑zGroupCount`). -/
theorem zIncrementalize_zGroupCount {α κ : Type} [DecidableEq κ]
    (dom : List α) (key : α → κ) (ds : ZStream α) :
    zIncrementalize (zGroupCount dom key) ds = zLift (zGroupCount dom key) ds :=
  zIncrementalize_zProject dom key ds

/-- Corollary: incrementalizing `zGroupSum` is stateless (`zGroupSum^Δ = ↑zGroupSum`). -/
theorem zIncrementalize_zGroupSum {α κ : Type} [DecidableEq κ]
    (dom : List α) (key : α → κ) (val : α → Int) (ds : ZStream α) :
    zIncrementalize (zGroupSum dom key val) ds = zLift (zGroupSum dom key val) ds :=
  zIncrementalize_linear (zGroupSum dom key val) (zGroupSum_delta dom key val) ds

/-- **DBSP Bilinear Stream Join Theorem**:
`D(s1 ⋈ s2)[t] = (z⁻¹(s1)[t] ⋈ D(s2)[t]) + (D(s1)[t] ⋈ z⁻¹(s2)[t]) + (D(s1)[t] ⋈ D(s2)[t])`. -/
theorem zJoinStream_delta {α β : Type} (s1 : ZStream α) (s2 : ZStream β) (t : Nat) :
    zStreamDiff (fun k => zJoin (s1 k) (s2 k)) t =
      zAdd (zJoin (zStreamDelay s1 t) (zStreamDiff s2 t))
        (zAdd (zJoin (zStreamDiff s1 t) (zStreamDelay s2 t))
              (zJoin (zStreamDiff s1 t) (zStreamDiff s2 t))) := by
  cases t with
  | zero =>
    simp only [zStreamDiff, zStreamDelay, zJoin_zZero_left, zJoin_zZero_right, zZero_zAdd]
  | succ n =>
    simp only [zStreamDiff, zStreamDelay]
    have h1 : s1 (n + 1) = zAdd (s1 n) (zSub (s1 (n + 1)) (s1 n)) :=
      (zAdd_zSub_cancel (s1 n) (s1 (n + 1))).symm
    have h2 : s2 (n + 1) = zAdd (s2 n) (zSub (s2 (n + 1)) (s2 n)) :=
      (zAdd_zSub_cancel (s2 n) (s2 (n + 1))).symm
    have hjoin : zJoin (s1 (n + 1)) (s2 (n + 1)) =
        zJoin (zAdd (s1 n) (zSub (s1 (n + 1)) (s1 n)))
              (zAdd (s2 n) (zSub (s2 (n + 1)) (s2 n))) := by
      rw [← h1, ← h2]
    rw [hjoin, zJoin_delta]
    exact zSub_zAdd_cancel (zJoin (s1 n) (s2 n)) _

end SummonDB.Portfolio.Algebra.Materialize
