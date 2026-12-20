import SummonDB.Stream.Updates

namespace SummonDB.Stream.Arrangement

abbrev Buckets := Std.HashMap Row Delta
abbrev Totals := Std.HashMap Row (Int × ℚ)

def supports (a : AggCall) : Bool :=
  !a.distinct && a.order.isEmpty && match a.fn with
  | .count | .countExpr .. | .sum .. | .avg .. => true
  | _ => false

def units (a : AggCall) (r : Row) : Int :=
  if test a.filter r then match a.fn with
    | .count => 1
    | .countExpr e => if e.eval r != .null then 1 else 0
    | .sum e | .avg e => if (e.eval r).number?.isSome then 1 else 0
    | _ => 0
  else 0

def amount (a : AggCall) (r : Row) : ℚ :=
  if test a.filter r then match a.fn with
    | .sum e | .avg e => (e.eval r).number?.getD 0
    | _ => 0
  else 0

def measure (a : AggCall) (d : Delta) : Int × ℚ :=
  ((d.map fun c => c.weight * units a c.row).sum,
   (d.map fun c => (c.weight : ℚ) * amount a c.row).sum)

def adjust (a : AggCall) (c : Change) (v : Int × ℚ) : Int × ℚ :=
  (c.weight * units a c.row + v.1, (c.weight : ℚ) * amount a c.row + v.2)

theorem adjust_eq (a : AggCall) (c : Change) (d : Delta) :
    adjust a c (measure a d) = measure a (Delta.addEntry c.row c.weight d) := by
  unfold adjust measure
  rw [Delta.linearInt_addEntry (units a), Delta.linearRat_addEntry (amount a)]

def store {α : Type} [DecidableEq α] (m : Std.HashMap Row α) (k : Row) (v zero : α) :=
  if v = zero then m.erase k else m.insert k v

theorem get_store {α : Type} [DecidableEq α] (m : Std.HashMap Row α) (k x : Row) (v zero : α) :
    (store m k v zero).getD x zero = if k == x then v else m.getD x zero := by
  unfold store
  split
  · subst v; rw [Std.HashMap.getD_erase]
  · rw [Std.HashMap.getD_insert]

def fill (keys : List Expr) (m : Buckets) : Delta → Buckets
  | [] => m
  | c :: ds =>
    let tail := fill keys m ds
    let k := project keys c.row
    store tail k (Delta.addEntry c.row c.weight (tail.getD k [])) []

def accumulate (keys : List Expr) (a : AggCall) (m : Totals) : Delta → Totals
  | [] => m
  | c :: ds =>
    let tail := accumulate keys a m ds
    let k := project keys c.row
    store tail k (adjust a c (tail.getD k (0,0))) (0,0)

structure Summary (keys : List Expr) (b : Buckets) where
  call : AggCall
  totals : Totals
  exactAt : ∀ k, totals.getD k (0,0) = measure call (b.getD k [])

def Summary.update {keys : List Expr} {b : Buckets} (d : Delta) (s : Summary keys b) :
    Summary keys (fill keys b d) :=
  ⟨s.call, accumulate keys s.call s.totals d, fun k => by
    induction d with
    | nil => exact s.exactAt k
    | cons c d ih =>
      rw [fill, accumulate, get_store, get_store]
      split
      · rename_i h
        rw [show project keys c.row = k from eq_of_beq h, ih, adjust_eq]
      · exact ih⟩

def Summary.empty (keys : List Expr) (a : AggCall) : Summary keys ∅ :=
  ⟨a, ∅, fun k => by simp [measure]⟩

end SummonDB.Stream.Arrangement
