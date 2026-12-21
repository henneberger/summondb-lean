import SummonDB.Cost.Resources.Vector

namespace SummonDB.Cost

/-- Linear unit prices over every resource dimension. All weights are nonnegative `Nat`. -/
structure ResourceWeights where
  work : Nat := 1
  seqIO : Nat := 0
  randIO : Nat := 0
  bytes : Nat := 0
  peakMemory : Nat := 0
  spillBytes : Nat := 0
  startup : Nat := 0
  latency : Nat := 0
  materialization : Nat := 0
  maintenance : Nat := 0
  deriving Repr, DecidableEq, Inhabited

namespace ResourceWeights

/-- Price a unit of execution work at 64 bytes and include the retained state
    and materialization costs of candidate plans. -/
def execution : ResourceWeights where
  work := 64
  bytes := 1
  peakMemory := 1
  materialization := 1

/-- Balanced multi-resource pricing sensitive to CPU work, I/O, bytes, memory, spill, and latency. -/
def balanced : ResourceWeights where
  work := 1
  seqIO := 8
  randIO := 32
  bytes := 1
  peakMemory := 1
  spillBytes := 4
  startup := 2
  latency := 1
  materialization := 1
  maintenance := 2

def le (a b : ResourceWeights) : Prop :=
  a.work ≤ b.work ∧
  a.seqIO ≤ b.seqIO ∧
  a.randIO ≤ b.randIO ∧
  a.bytes ≤ b.bytes ∧
  a.peakMemory ≤ b.peakMemory ∧
  a.spillBytes ≤ b.spillBytes ∧
  a.startup ≤ b.startup ∧
  a.latency ≤ b.latency ∧
  a.materialization ≤ b.materialization ∧
  a.maintenance ≤ b.maintenance

instance : LE ResourceWeights := ⟨ResourceWeights.le⟩

def price (rw : ResourceWeights) (r : ResourceVector) : Nat :=
  rw.work * r.work +
  rw.seqIO * r.seqIO +
  rw.randIO * r.randIO +
  rw.bytes * r.bytes +
  rw.peakMemory * r.peakMemory +
  rw.spillBytes * r.spillBytes +
  rw.startup * r.startup +
  rw.latency * r.latency +
  rw.materialization * r.materialization +
  rw.maintenance * r.maintenance

def scale (k : Nat) (rw : ResourceWeights) : ResourceWeights where
  work := k * rw.work
  seqIO := k * rw.seqIO
  randIO := k * rw.randIO
  bytes := k * rw.bytes
  peakMemory := k * rw.peakMemory
  spillBytes := k * rw.spillBytes
  startup := k * rw.startup
  latency := k * rw.latency
  materialization := k * rw.materialization
  maintenance := k * rw.maintenance

theorem price_zero (rw : ResourceWeights) : rw.price ResourceVector.zero = 0 := by
  simp [price, ResourceVector.zero]

theorem price_work_only (r : ResourceVector) :
    ({ work := 1 } : ResourceWeights).price r = r.work := by
  simp [price]

theorem price_mono_resource (rw : ResourceWeights) {r₁ r₂ : ResourceVector} (h : r₁ ≤ r₂) :
    rw.price r₁ ≤ rw.price r₂ := by
  rcases h with ⟨w, s, r, bys, p, sp, st, l, m, mn⟩
  unfold price
  have h1 := Nat.mul_le_mul_left rw.work w
  have h2 := Nat.mul_le_mul_left rw.seqIO s
  have h3 := Nat.mul_le_mul_left rw.randIO r
  have h4 := Nat.mul_le_mul_left rw.bytes bys
  have h5 := Nat.mul_le_mul_left rw.peakMemory p
  have h6 := Nat.mul_le_mul_left rw.spillBytes sp
  have h7 := Nat.mul_le_mul_left rw.startup st
  have h8 := Nat.mul_le_mul_left rw.latency l
  have h9 := Nat.mul_le_mul_left rw.materialization m
  have h10 := Nat.mul_le_mul_left rw.maintenance mn
  omega

theorem price_mono_weights {rw₁ rw₂ : ResourceWeights} (h : rw₁ ≤ rw₂) (r : ResourceVector) :
    rw₁.price r ≤ rw₂.price r := by
  rcases h with ⟨w, s, r0, bys, p, sp, st, l, m, mn⟩
  unfold price
  have h1 := Nat.mul_le_mul_right r.work w
  have h2 := Nat.mul_le_mul_right r.seqIO s
  have h3 := Nat.mul_le_mul_right r.randIO r0
  have h4 := Nat.mul_le_mul_right r.bytes bys
  have h5 := Nat.mul_le_mul_right r.peakMemory p
  have h6 := Nat.mul_le_mul_right r.spillBytes sp
  have h7 := Nat.mul_le_mul_right r.startup st
  have h8 := Nat.mul_le_mul_right r.latency l
  have h9 := Nat.mul_le_mul_right r.materialization m
  have h10 := Nat.mul_le_mul_right r.maintenance mn
  omega

theorem price_mono {rw₁ rw₂ : ResourceWeights} {r₁ r₂ : ResourceVector}
    (hw : rw₁ ≤ rw₂) (hr : r₁ ≤ r₂) : rw₁.price r₁ ≤ rw₂.price r₂ :=
  Nat.le_trans (price_mono_weights hw r₁) (price_mono_resource rw₂ hr)

theorem price_scale (k : Nat) (rw : ResourceWeights) (r : ResourceVector) :
    (scale k rw).price r = k * rw.price r := by
  simp only [scale, price, Nat.mul_add, Nat.mul_assoc]

theorem price_serial_le_add (rw : ResourceWeights) (a b : ResourceVector) :
    rw.price (a.serial b) ≤ rw.price a + rw.price b := by
  unfold price ResourceVector.serial
  simp only [Nat.mul_add]
  have hmax : max a.peakMemory b.peakMemory ≤ a.peakMemory + b.peakMemory :=
    Nat.max_le.mpr ⟨Nat.le_add_right _ _, Nat.le_add_left _ _⟩
  have hm : rw.peakMemory * max a.peakMemory b.peakMemory ≤
      rw.peakMemory * a.peakMemory + rw.peakMemory * b.peakMemory := by
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left _ hmax
  omega

theorem price_serial_eq_add_of_peak_zero (rw : ResourceWeights) (h : rw.peakMemory = 0)
    (a b : ResourceVector) : rw.price (a.serial b) = rw.price a + rw.price b := by
  unfold price ResourceVector.serial
  simp only [h, Nat.zero_mul, Nat.mul_add]
  omega

theorem price_concurrent_le_add (rw : ResourceWeights) (a b : ResourceVector) :
    rw.price (a.concurrent b) ≤ rw.price a + rw.price b := by
  unfold price ResourceVector.concurrent
  simp only [Nat.mul_add]
  have hst : rw.startup * max a.startup b.startup ≤
      rw.startup * a.startup + rw.startup * b.startup := by
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left _ (Nat.max_le.mpr ⟨Nat.le_add_right _ _, Nat.le_add_left _ _⟩)
  have hlat : rw.latency * max a.latency b.latency ≤
      rw.latency * a.latency + rw.latency * b.latency := by
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left _ (Nat.max_le.mpr ⟨Nat.le_add_right _ _, Nat.le_add_left _ _⟩)
  omega

theorem price_le_price_serial_left (rw : ResourceWeights) (a b : ResourceVector) :
    rw.price a ≤ rw.price (a.serial b) :=
  price_mono_resource rw (ResourceVector.le_serial_left a b)

theorem price_le_price_serial_right (rw : ResourceWeights) (a b : ResourceVector) :
    rw.price b ≤ rw.price (a.serial b) :=
  price_mono_resource rw (ResourceVector.le_serial_right a b)

theorem price_le_price_concurrent_left (rw : ResourceWeights) (a b : ResourceVector) :
    rw.price a ≤ rw.price (a.concurrent b) :=
  price_mono_resource rw (ResourceVector.le_concurrent_left a b)

theorem price_le_price_concurrent_right (rw : ResourceWeights) (a b : ResourceVector) :
    rw.price b ≤ rw.price (a.concurrent b) :=
  price_mono_resource rw (ResourceVector.le_concurrent_right a b)

end ResourceWeights

end SummonDB.Cost
