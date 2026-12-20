import SummonDB.IR.Relational.Search
import SummonDB.Semantics.Values

namespace SummonDB

namespace SearchMetric

def squared (cols : List Nat) (point : List ℚ) (r : Row) : Option ℚ := do
  guard (cols.length = point.length)
  (cols.zip point).foldlM (fun total pair => do
    let v ← (r.atCol pair.1).number?
    return total + (v - pair.2) * (v - pair.2)) 0

def score (m : SearchMetric) (r : Row) : Option ℚ := do
  match m with
  | .tokens c terms all =>
    let .scalar (.text s) := r.atCol c | none
    let words := s.splitOn " "
    let hits := terms.countP words.contains
    guard (if all then hits == terms.length else hits != 0)
    return -(hits : ℚ)
  | .prefixes c patterns =>
    let .scalar (.text s) := r.atCol c | none
    guard (patterns.any fun p => s.startsWith p)
    return 0
  | .contains c patterns =>
    let .scalar (.text s) := r.atCol c | none
    guard (patterns.any fun p => p.isEmpty || (s.splitOn p).length > 1)
    return 0
  | .fields c entries =>
    let .record xs := r.atCol c | none
    guard (entries.all xs.contains)
    return 0
  | .distance cols point radius =>
    let d ← squared cols point r
    guard (radius.all fun bound => decide (d ≤ bound))
    return d
  | .period c start stop =>
    let .scalar a := r.atCol c | none
    let t ← match a with
      | .date d | .timestamp d => some d
      | _ => none
    guard (start ≤ t ∧ t < stop)
    return 0
  | .sample seed modulus =>
    guard (modulus > 0 ∧ (hash (seed,r)).toNat % modulus = 0)
    return 0

end SearchMetric

namespace SearchQuery

abbrev Hit := ℚ × Nat

def hit (q : SearchQuery) (x : Row × Nat) : Option Hit := do
  guard (test q.residual x.1)
  let score ← q.metric.score x.1
  return (score,x.2)

def rank (q : SearchQuery) (hits : List Hit) : List Nat :=
  let ids := (hits.mergeSort (fun a b => decide (a.1 ≤ b.1))).map Prod.snd
  match q.fetch with
  | none => ids
  | some n => ids.take n

def ids (q : SearchQuery) (rows : Table) := q.rank (rows.zipIdx.filterMap q.hit)

def count (q : SearchQuery) (rows : Table) : Nat :=
  let n := rows.countP fun row => test q.residual row && (q.metric.score row).isSome
  q.fetch.elim n (min n)

theorem count_eq (q : SearchQuery) (rows : Table) :
    q.count rows = (q.ids rows).length := by
  have h : ∀ (xs : Table) (start : Nat),
      ((xs.zipIdx start).filterMap q.hit).length =
      xs.countP (fun row => test q.residual row && (q.metric.score row).isSome) := by
    intro xs
    induction xs with
    | nil => intro; rfl
    | cons a xs ih =>
      intro start
      cases hp : test q.residual a <;> cases hm : q.metric.score a <;>
        simp [List.zipIdx_cons, List.filterMap_cons, hit, hp, hm, guard, ih, List.countP_cons]
  unfold ids rank count
  cases q.fetch <;> simp [List.length_mergeSort,h,Nat.min_comm]

def asRows (ids : List Nat) : Table := ids.map fun (i : Nat) => [Cell.num i]

end SearchQuery
end SummonDB
