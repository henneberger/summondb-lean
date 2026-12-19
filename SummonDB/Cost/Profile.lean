import Mathlib.Data.Nat.Basic
import SummonDB.Cost.Resources

namespace SummonDB.Cost

/-- Exact ceiling division on natural numbers (returns 0 when `d = 0`). -/
def ceilDiv (n d : Nat) : Nat :=
  if d = 0 then 0 else (n + d - 1) / d

theorem ceilDiv_zero_left (d : Nat) : ceilDiv 0 d = 0 := by
  unfold ceilDiv
  split
  · rfl
  · next h =>
    have hd : 0 < d := Nat.pos_of_ne_zero h
    exact Nat.div_eq_of_lt (by omega)

theorem ceilDiv_zero_right (n : Nat) : ceilDiv n 0 = 0 := rfl

theorem ceilDiv_one (n : Nat) : ceilDiv n 1 = n := by
  simp [ceilDiv]

theorem ceilDiv_mono_left {a b d : Nat} (h : a ≤ b) : ceilDiv a d ≤ ceilDiv b d := by
  unfold ceilDiv
  split
  · exact Nat.le_refl 0
  · exact Nat.div_le_div_right (by omega)

theorem ceilDiv_pos {n d : Nat} (hn : 0 < n) (hd : 0 < d) : 0 < ceilDiv n d := by
  unfold ceilDiv
  rw [if_neg (Nat.ne_of_gt hd)]
  exact Nat.div_pos (by omega) hd

theorem ceilDiv_le_self (n d : Nat) (hd : 0 < d) : ceilDiv n d ≤ n := by
  unfold ceilDiv
  rw [if_neg (Nat.ne_of_gt hd)]
  cases n with
  | zero =>
    rw [Nat.div_eq_of_lt (by omega)]
  | succ k =>
    have h1 : k + 1 + d - 1 = k + d := by omega
    rw [h1]
    have h2 : (k + d) / d ≤ k + 1 := by
      rw [Nat.div_le_iff_le_mul_add_pred hd]
      have : d * (k + 1) = d * k + d := Nat.mul_succ d k
      have hdk : k ≤ d * k := Nat.le_mul_of_pos_left k hd
      omega
    exact h2

/-- Multi-dimensional resource vector using exact nonnegative natural units:
    - `work`: abstract CPU / operator work units (matches legacy `Node.work`)
    - `seqIO`: sequential I/O pages
    - `randIO`: random I/O page seeks
    - `bytes`: bytes scanned, moved, or serialized
    - `peakMemory`: peak live working-set memory in bytes
    - `spillBytes`: bytes spilled to disk when memory exceeds grant
    - `startup`: blocking startup / initialization work units
    - `latency`: critical-path latency units
    - `materialization`: bytes materialized for shared intermediates / spools
    - `maintenance`: incremental / DML maintenance work units -/
structure ResourceVector where
  work : Nat := 0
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

namespace ResourceVector

def zero : ResourceVector := {}

/-- Componentwise partial order (Pareto dominance: `a ≤ b` iff every dimension of `a` is `≤` `b`). -/
def le (a b : ResourceVector) : Prop :=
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

instance : LE ResourceVector := ⟨ResourceVector.le⟩

def leBool (a b : ResourceVector) : Bool :=
  decide (a.work ≤ b.work) &&
  decide (a.seqIO ≤ b.seqIO) &&
  decide (a.randIO ≤ b.randIO) &&
  decide (a.bytes ≤ b.bytes) &&
  decide (a.peakMemory ≤ b.peakMemory) &&
  decide (a.spillBytes ≤ b.spillBytes) &&
  decide (a.startup ≤ b.startup) &&
  decide (a.latency ≤ b.latency) &&
  decide (a.materialization ≤ b.materialization) &&
  decide (a.maintenance ≤ b.maintenance)

theorem leBool_eq_true_iff (a b : ResourceVector) : leBool a b = true ↔ a ≤ b := by
  simp only [leBool, LE.le, le, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

theorem le_refl (a : ResourceVector) : a ≤ a := by
  exact ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _,
         Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩

theorem le_trans {a b c : ResourceVector} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  rcases h1 with ⟨w1, s1, r1, b1, p1, sp1, st1, l1, m1, mn1⟩
  rcases h2 with ⟨w2, s2, r2, b2, p2, sp2, st2, l2, m2, mn2⟩
  exact ⟨Nat.le_trans w1 w2, Nat.le_trans s1 s2, Nat.le_trans r1 r2, Nat.le_trans b1 b2,
         Nat.le_trans p1 p2, Nat.le_trans sp1 sp2, Nat.le_trans st1 st2, Nat.le_trans l1 l2,
         Nat.le_trans m1 m2, Nat.le_trans mn1 mn2⟩

theorem le_antisymm {a b : ResourceVector} (h1 : a ≤ b) (h2 : b ≤ a) : a = b := by
  cases a; cases b
  rcases h1 with ⟨w1, s1, r1, b1, p1, sp1, st1, l1, m1, mn1⟩
  rcases h2 with ⟨w2, s2, r2, b2, p2, sp2, st2, l2, m2, mn2⟩
  congr <;> exact Nat.le_antisymm ‹_› ‹_›

theorem zero_le (a : ResourceVector) : zero ≤ a := by
  exact ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _,
         Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩

/-- Serial composition: additive resources sum, while peak live memory takes `max`. -/
def serial (a b : ResourceVector) : ResourceVector where
  work := a.work + b.work
  seqIO := a.seqIO + b.seqIO
  randIO := a.randIO + b.randIO
  bytes := a.bytes + b.bytes
  peakMemory := max a.peakMemory b.peakMemory
  spillBytes := a.spillBytes + b.spillBytes
  startup := a.startup + b.startup
  latency := a.latency + b.latency
  materialization := a.materialization + b.materialization
  maintenance := a.maintenance + b.maintenance

/-- Concurrent composition: additive work/IO/bytes sum, peak live memory sums
    (both branches are live simultaneously), and startup/latency take critical-path `max`. -/
def concurrent (a b : ResourceVector) : ResourceVector where
  work := a.work + b.work
  seqIO := a.seqIO + b.seqIO
  randIO := a.randIO + b.randIO
  bytes := a.bytes + b.bytes
  peakMemory := a.peakMemory + b.peakMemory
  spillBytes := a.spillBytes + b.spillBytes
  startup := max a.startup b.startup
  latency := max a.latency b.latency
  materialization := a.materialization + b.materialization
  maintenance := a.maintenance + b.maintenance

/-- Repeat a resource vector `n` times serially: additive dimensions scale by `n`,
    while peak live memory is `0` if `n = 0` and unchanged otherwise. -/
def repeatSerial (n : Nat) (a : ResourceVector) : ResourceVector where
  work := n * a.work
  seqIO := n * a.seqIO
  randIO := n * a.randIO
  bytes := n * a.bytes
  peakMemory := if n = 0 then 0 else a.peakMemory
  spillBytes := n * a.spillBytes
  startup := n * a.startup
  latency := n * a.latency
  materialization := n * a.materialization
  maintenance := n * a.maintenance

theorem serial_zero_left (a : ResourceVector) : serial zero a = a := by
  cases a; simp [serial, zero]

theorem serial_zero_right (a : ResourceVector) : serial a zero = a := by
  cases a; simp [serial, zero]

theorem serial_comm (a b : ResourceVector) : serial a b = serial b a := by
  cases a; cases b
  simp only [serial, Nat.add_comm, Nat.max_comm]

theorem serial_assoc (a b c : ResourceVector) :
    serial (serial a b) c = serial a (serial b c) := by
  cases a; cases b; cases c
  simp only [serial, Nat.add_assoc, Nat.max_assoc]

theorem concurrent_zero_left (a : ResourceVector) : concurrent zero a = a := by
  cases a; simp [concurrent, zero]

theorem concurrent_zero_right (a : ResourceVector) : concurrent a zero = a := by
  cases a; simp [concurrent, zero]

theorem concurrent_comm (a b : ResourceVector) : concurrent a b = concurrent b a := by
  cases a; cases b
  simp only [concurrent, Nat.add_comm, Nat.max_comm]

theorem concurrent_assoc (a b c : ResourceVector) :
    concurrent (concurrent a b) c = concurrent a (concurrent b c) := by
  cases a; cases b; cases c
  simp only [concurrent, Nat.add_assoc, Nat.max_assoc]

theorem repeatSerial_zero (a : ResourceVector) : repeatSerial 0 a = zero := by
  cases a; simp [repeatSerial, zero]

theorem repeatSerial_one (a : ResourceVector) : repeatSerial 1 a = a := by
  cases a; simp [repeatSerial]

theorem repeatSerial_zero_vec (n : Nat) : repeatSerial n zero = zero := by
  cases n <;> simp [repeatSerial, zero]

theorem repeatSerial_add (m n : Nat) (a : ResourceVector) :
    repeatSerial (m + n) a = serial (repeatSerial m a) (repeatSerial n a) := by
  cases a
  simp only [repeatSerial, serial, Nat.add_mul]
  congr 1
  by_cases hm : m = 0 <;> by_cases hn : n = 0 <;> simp [hm, hn]

theorem repeatSerial_succ (n : Nat) (a : ResourceVector) :
    repeatSerial (n + 1) a = serial a (repeatSerial n a) := by
  rw [Nat.add_comm, repeatSerial_add, repeatSerial_one]

theorem repeatSerial_mul (m n : Nat) (a : ResourceVector) :
    repeatSerial (m * n) a = repeatSerial m (repeatSerial n a) := by
  cases a
  simp only [repeatSerial, Nat.mul_assoc]
  congr 1
  by_cases hm : m = 0 <;> by_cases hn : n = 0 <;> simp [hm, hn, Nat.mul_eq_zero]

theorem repeatSerial_serial (n : Nat) (a b : ResourceVector) :
    repeatSerial n (serial a b) = serial (repeatSerial n a) (repeatSerial n b) := by
  cases a; cases b
  simp only [repeatSerial, serial, Nat.mul_add]
  congr 1
  by_cases hn : n = 0 <;> simp [hn]

theorem le_serial_left (a b : ResourceVector) : a ≤ serial a b := by
  exact ⟨Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _,
         Nat.le_add_right _ _, Nat.le_max_left _ _, Nat.le_add_right _ _,
         Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _,
         Nat.le_add_right _ _⟩

theorem le_serial_right (a b : ResourceVector) : b ≤ serial a b := by
  rw [serial_comm]; exact le_serial_left b a

theorem le_concurrent_left (a b : ResourceVector) : a ≤ concurrent a b := by
  exact ⟨Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _,
         Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _,
         Nat.le_max_left _ _, Nat.le_max_left _ _, Nat.le_add_right _ _,
         Nat.le_add_right _ _⟩

theorem le_concurrent_right (a b : ResourceVector) : b ≤ concurrent a b := by
  rw [concurrent_comm]; exact le_concurrent_left b a

private theorem nat_max_le_max {a b c d : Nat} (h1 : a ≤ c) (h2 : b ≤ d) :
    max a b ≤ max c d :=
  Nat.max_le.mpr ⟨Nat.le_trans h1 (Nat.le_max_left _ _), Nat.le_trans h2 (Nat.le_max_right _ _)⟩

theorem serial_le_serial {a₁ a₂ b₁ b₂ : ResourceVector} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    serial a₁ b₁ ≤ serial a₂ b₂ := by
  rcases ha with ⟨w1, s1, r1, b1, p1, sp1, st1, l1, m1, mn1⟩
  rcases hb with ⟨w2, s2, r2, b2, p2, sp2, st2, l2, m2, mn2⟩
  exact ⟨Nat.add_le_add w1 w2, Nat.add_le_add s1 s2, Nat.add_le_add r1 r2,
         Nat.add_le_add b1 b2, nat_max_le_max p1 p2, Nat.add_le_add sp1 sp2,
         Nat.add_le_add st1 st2, Nat.add_le_add l1 l2, Nat.add_le_add m1 m2,
         Nat.add_le_add mn1 mn2⟩

theorem concurrent_le_concurrent {a₁ a₂ b₁ b₂ : ResourceVector} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    concurrent a₁ b₁ ≤ concurrent a₂ b₂ := by
  rcases ha with ⟨w1, s1, r1, b1, p1, sp1, st1, l1, m1, mn1⟩
  rcases hb with ⟨w2, s2, r2, b2, p2, sp2, st2, l2, m2, mn2⟩
  exact ⟨Nat.add_le_add w1 w2, Nat.add_le_add s1 s2, Nat.add_le_add r1 r2,
         Nat.add_le_add b1 b2, Nat.add_le_add p1 p2, Nat.add_le_add sp1 sp2,
         nat_max_le_max st1 st2, nat_max_le_max l1 l2, Nat.add_le_add m1 m2,
         Nat.add_le_add mn1 mn2⟩

theorem repeatSerial_le_repeatSerial {m n : Nat} {a b : ResourceVector}
    (hmn : m ≤ n) (hab : a ≤ b) : repeatSerial m a ≤ repeatSerial n b := by
  rcases hab with ⟨w, s, r, bys, p, sp, st, l, m1, mn⟩
  refine ⟨Nat.mul_le_mul hmn w, Nat.mul_le_mul hmn s, Nat.mul_le_mul hmn r,
          Nat.mul_le_mul hmn bys, ?_, Nat.mul_le_mul hmn sp, Nat.mul_le_mul hmn st,
          Nat.mul_le_mul hmn l, Nat.mul_le_mul hmn m1, Nat.mul_le_mul hmn mn⟩
  by_cases hm : m = 0
  · simp [repeatSerial, hm]
  · have hn : n ≠ 0 := by omega
    simp [repeatSerial, hm, hn, p]

theorem serial_peak_le_concurrent_peak (a b : ResourceVector) :
    (serial a b).peakMemory ≤ (concurrent a b).peakMemory := by
  simp only [serial, concurrent]
  exact Nat.max_le.mpr ⟨Nat.le_add_right _ _, Nat.le_add_left _ _⟩

theorem concurrent_latency_le_serial_latency (a b : ResourceVector) :
    (concurrent a b).latency ≤ (serial a b).latency := by
  simp only [serial, concurrent]
  exact Nat.max_le.mpr ⟨Nat.le_add_right _ _, Nat.le_add_left _ _⟩

theorem concurrent_startup_le_serial_startup (a b : ResourceVector) :
    (concurrent a b).startup ≤ (serial a b).startup := by
  simp only [serial, concurrent]
  exact Nat.max_le.mpr ⟨Nat.le_add_right _ _, Nat.le_add_left _ _⟩

theorem serial_work_eq_concurrent_work (a b : ResourceVector) :
    (serial a b).work = (concurrent a b).work := rfl

theorem serial_bytes_eq_concurrent_bytes (a b : ResourceVector) :
    (serial a b).bytes = (concurrent a b).bytes := rfl

end ResourceVector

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

/-- Legacy scalar pricing: prices only `work` at unit weight, matching `DAG.cost`. -/
def legacy : ResourceWeights := { work := 1 }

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

theorem price_legacy (r : ResourceVector) : legacy.price r = r.work := by
  simp [price, legacy]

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

/-- Memory grant constraining live peak memory and triggering external spill when exceeded. -/
structure MemoryGrant where
  grantBytes : Nat
  spillPageBytes : Nat := 4096
  spillWorkPerPage : Nat := 8
  deriving Repr, DecidableEq

/-- Apply a memory grant to a resource vector. Excess peak memory spills to disk,
    incurring sequential I/O (write + read), extra bytes moved, and serialization work. -/
def applyMemoryGrant (g : MemoryGrant) (r : ResourceVector) : ResourceVector :=
  if r.peakMemory ≤ g.grantBytes then
    r
  else
    let excess := r.peakMemory - g.grantBytes
    let pages := ceilDiv excess (max 1 g.spillPageBytes)
    let spillWork := pages * g.spillWorkPerPage
    { r with
      peakMemory := g.grantBytes
      spillBytes := r.spillBytes + excess
      bytes := r.bytes + 2 * excess
      seqIO := r.seqIO + 2 * pages
      work := r.work + spillWork
      latency := r.latency + spillWork + 2 * pages }

theorem applyMemoryGrant_no_spill (g : MemoryGrant) (r : ResourceVector)
    (h : r.peakMemory ≤ g.grantBytes) : applyMemoryGrant g r = r := by
  simp [applyMemoryGrant, h]

theorem applyMemoryGrant_peak_le (g : MemoryGrant) (r : ResourceVector) :
    (applyMemoryGrant g r).peakMemory ≤ g.grantBytes := by
  unfold applyMemoryGrant
  split
  · assumption
  · exact Nat.le_refl _

theorem applyMemoryGrant_spill_pos (g : MemoryGrant) (r : ResourceVector)
    (h : g.grantBytes < r.peakMemory) :
    r.spillBytes < (applyMemoryGrant g r).spillBytes := by
  unfold applyMemoryGrant
  rw [if_neg (Nat.not_le_of_gt h)]
  dsimp
  omega

theorem applyMemoryGrant_spill_antitone {g₁ g₂ : MemoryGrant}
    (h : g₁.grantBytes ≤ g₂.grantBytes) (r : ResourceVector) :
    (applyMemoryGrant g₂ r).spillBytes ≤ (applyMemoryGrant g₁ r).spillBytes := by
  unfold applyMemoryGrant
  split
  · split
    · exact Nat.le_refl _
    · dsimp; exact Nat.le_add_right _ _
  · next h2 =>
    have h1 : ¬ r.peakMemory ≤ g₁.grantBytes := by omega
    rw [if_neg h1]
    dsimp
    omega

/-- Memory grant feedback controller (`cost.memory-grant-feedback`).
    Adjusts future memory grants based on observed peak memory within `[minGrant, maxGrant]`. -/
structure MemoryGrantFeedback where
  minGrant : Nat
  maxGrant : Nat
  headroomPct : Nat := 10
  hBounds : minGrant ≤ maxGrant
  deriving Repr

def MemoryGrantFeedback.adjust (fb : MemoryGrantFeedback) (observedPeak : Nat) : Nat :=
  let target := observedPeak + observedPeak * fb.headroomPct / 100
  min fb.maxGrant (max fb.minGrant target)

theorem MemoryGrantFeedback.adjust_bounds (fb : MemoryGrantFeedback) (observedPeak : Nat) :
    fb.minGrant ≤ fb.adjust observedPeak ∧ fb.adjust observedPeak ≤ fb.maxGrant := by
  unfold adjust
  constructor
  · exact Nat.le_min.mpr ⟨fb.hBounds, Nat.le_max_left _ _⟩
  · exact Nat.min_le_left _ _

theorem MemoryGrantFeedback.adjust_prevents_spill (fb : MemoryGrantFeedback)
    (observedPeak : Nat) (h : observedPeak ≤ fb.maxGrant) :
    observedPeak ≤ fb.adjust observedPeak := by
  unfold adjust
  have ht : observedPeak ≤ observedPeak + observedPeak * fb.headroomPct / 100 :=
    Nat.le_add_right _ _
  exact Nat.le_min.mpr ⟨h, Nat.le_trans ht (Nat.le_max_right _ _)⟩

/-- Degree-of-parallelism (DOP) execution configuration (`cost.dop-feedback`). -/
structure DOPConfig where
  dop : Nat := 1
  startupPerWorker : Nat := 4
  exchangeWorkPerWorker : Nat := 2
  exchangeBytesPerWorker : Nat := 64
  deriving Repr, DecidableEq

/-- Model parallel execution of a resource vector under `cfg`.
    At `dop ≤ 1`, returns `r` unchanged. For `dop > 1`, parallelizable latency divides by `dop`,
    while startup, exchange work/bytes, and worker memory scale with extra workers (`dop - 1`). -/
def applyDOP (cfg : DOPConfig) (r : ResourceVector) : ResourceVector :=
  if cfg.dop ≤ 1 then
    r
  else
    let extra := cfg.dop - 1
    let startOver := extra * cfg.startupPerWorker
    let exchWork := extra * cfg.exchangeWorkPerWorker
    let exchBytes := extra * cfg.exchangeBytesPerWorker
    { r with
      work := r.work + startOver + exchWork
      bytes := r.bytes + exchBytes
      startup := r.startup + startOver
      latency := ceilDiv r.latency cfg.dop + startOver + exchWork
      peakMemory := r.peakMemory + exchBytes }

theorem applyDOP_one (cfg : DOPConfig) (h : cfg.dop ≤ 1) (r : ResourceVector) :
    applyDOP cfg r = r := by
  simp [applyDOP, h]

theorem applyDOP_work_ge (cfg : DOPConfig) (r : ResourceVector) :
    r.work ≤ (applyDOP cfg r).work := by
  unfold applyDOP
  split
  · exact Nat.le_refl _
  · dsimp; omega

/-- DOP feedback controller (`cost.dop-feedback`).
    Caps parallelism when startup/exchange overhead dominates latency, or scales up toward `maxDop`
    while respecting a memory cap per worker. -/
structure DOPFeedback where
  minDop : Nat := 1
  maxDop : Nat := 16
  startupPerWorker : Nat := 4
  exchangeWorkPerWorker : Nat := 2
  exchangeBytesPerWorker : Nat := 64
  hMinPos : 1 ≤ minDop := by omega
  hBounds : minDop ≤ maxDop := by omega
  deriving Repr

def DOPFeedback.eval (fb : DOPFeedback) (r : ResourceVector) (d : Nat) : ResourceVector :=
  applyDOP { dop := d, startupPerWorker := fb.startupPerWorker,
             exchangeWorkPerWorker := fb.exchangeWorkPerWorker,
             exchangeBytesPerWorker := fb.exchangeBytesPerWorker } r

def DOPFeedback.feasibleDops (fb : DOPFeedback) (r : ResourceVector)
    (memCap : Option Nat := none) : List Nat :=
  ((List.range (fb.maxDop - fb.minDop + 1)).map (· + fb.minDop)).filter fun d =>
    match memCap with
    | none => true
    | some cap => decide ((fb.eval r d).peakMemory ≤ cap)

/-- Choose the lowest-latency DOP in `[minDop, maxDop]` whose peak memory fits `memCap` (if given). -/
def DOPFeedback.choose (fb : DOPFeedback) (r : ResourceVector)
    (memCap : Option Nat := none) : Nat :=
  (fb.feasibleDops r memCap).foldl (fun best d =>
    if (fb.eval r d).latency < (fb.eval r best).latency then d else best) fb.minDop

private theorem foldl_mem_or_init {α : Type} (f : α → α → α) (hchoice : ∀ a b, f a b = a ∨ f a b = b)
    (xs : List α) (init : α) :
    xs.foldl f init = init ∨ xs.foldl f init ∈ xs := by
  induction xs generalizing init with
  | nil => left; rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rcases ih (f init x) with h | h
    · rw [h]
      rcases hchoice init x with h1 | h2
      · left; exact h1
      · right; simp [h2]
    · right; exact List.mem_cons_of_mem x h

theorem DOPFeedback.choose_bounds (fb : DOPFeedback) (r : ResourceVector)
    (memCap : Option Nat := none) :
    fb.minDop ≤ fb.choose r memCap ∧ fb.choose r memCap ≤ fb.maxDop := by
  unfold choose
  have hmem := foldl_mem_or_init
    (fun best d => if (fb.eval r d).latency < (fb.eval r best).latency then d else best)
    (fun a b => by dsimp; split <;> [right; left] <;> rfl)
    (fb.feasibleDops r memCap) fb.minDop
  rcases hmem with h | h
  · rw [h]; exact ⟨Nat.le_refl _, fb.hBounds⟩
  · unfold feasibleDops at h
    have h1 := (List.mem_filter.mp h).1
    rcases List.mem_map.mp h1 with ⟨k, hk, heq⟩
    have hk' := List.mem_range.mp hk
    have hb := fb.hBounds
    unfold feasibleDops
    rw [← heq]
    omega

end SummonDB.Cost
