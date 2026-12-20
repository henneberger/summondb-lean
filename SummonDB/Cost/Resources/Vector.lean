import Batteries.Tactic.Basic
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
  · next hne =>
    have hd : 0 < d := Nat.pos_of_ne_zero hne
    exact (Nat.le_div_iff_mul_le hd).mpr (Nat.le_trans (Nat.div_mul_le_self _ _) (by omega))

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
    exact Nat.le_refl 0
  | succ k =>
    have h1 : k + 1 + d - 1 = k + d := by omega
    rw [h1]
    have hdk : k ≤ d * k := Nat.le_mul_of_pos_left k hd
    have hle : k + d < d * (k + 2) := by
      have : d * (k + 2) = d * k + d + d := by rw [Nat.mul_add]; omega
      omega
    have hlt : (k + d) / d < k + 2 := (Nat.div_lt_iff_lt_mul hd).mpr (by rw [Nat.mul_comm]; exact hle)
    omega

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

/-! ### Peak live memory vs. cumulative work separation laws -/

theorem repeatSerial_work_eq (n : Nat) (a : ResourceVector) :
    (repeatSerial n a).work = n * a.work := rfl

theorem repeatSerial_peakMemory_of_pos {n : Nat} (hn : 0 < n) (a : ResourceVector) :
    (repeatSerial n a).peakMemory = a.peakMemory := by
  simp [repeatSerial, Nat.ne_of_gt hn]

/-- Under `n ≥ 2` serial repetitions of a stage with positive peak memory, peak live memory
    stays constant (`a.peakMemory`) and strictly below cumulative `n * a.peakMemory`,
    whereas cumulative work scales linearly (`n * a.work`). -/
theorem repeatSerial_peakMemory_lt_mul {n : Nat} (hn : 2 ≤ n) {a : ResourceVector}
    (hp : 0 < a.peakMemory) :
    (repeatSerial n a).peakMemory < n * a.peakMemory := by
  rw [repeatSerial_peakMemory_of_pos (by omega)]
  have h1 : 2 * a.peakMemory ≤ n * a.peakMemory := Nat.mul_le_mul_right a.peakMemory hn
  omega

/-- When both branches have positive peak live memory, serial composition uses strictly
    less peak memory than concurrent composition, while performing identical cumulative work. -/
theorem serial_peakMemory_lt_concurrent_peakMemory {a b : ResourceVector}
    (ha : 0 < a.peakMemory) (hb : 0 < b.peakMemory) :
    (serial a b).peakMemory < (concurrent a b).peakMemory := by
  simp only [serial, concurrent]
  omega

end ResourceVector

end SummonDB.Cost
