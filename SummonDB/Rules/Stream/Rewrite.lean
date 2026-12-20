import SummonDB.Rewrite.Expansion
import SummonDB.DAG.Inputs
import SummonDB.Semantics.Predicates

namespace SummonDB.Rules.Stream

open SummonDB DAG

private theorem filter_filter_and (q p : Pred) (t : Table) :
    (t.filter (test q)).filter (test p) = t.filter (test (.and q p)) := by
  induction t with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.filter_cons, test_and]
    cases hq : test q r
    · simp [ih]
    · simp only [Bool.true_and, ↓reduceIte, List.filter_cons]
      cases hp : test p r <;> simp [ih]

/-- **Streaming Filter Fusion (`stream.filter-fuse` / `stream.project-join-fusion`)**:
Fuses two adjacent filters `.filter p i` over `.filter q j` into a single `.filter (.and q p) j`.
Exact row-sequence equality (`=`), preserving order for downstream LIMIT / windows / multi-roots. -/
def filterFuseRule : Expansion where
  apply g n :=
    match n with
    | .filter p i =>
      match prior g i with
      | .filter q j => .keep (.filter (.and q p) j)
      | _ => .keep n
    | _ => .keep n
  sound := by
    intro db g n
    cases n with
    | filter p i =>
      simp only []
      cases hp : prior g i with
      | filter q j =>
        simp only [Replacement.result, Node.exec]
        have hprior : read (tables db g) i = (prior g i).exec db (read (tables db g)) :=
          (prior_exec db g i).symm
        rw [hprior, hp]
        simp only [Node.exec]
        exact (filter_filter_and q p _).symm
      | _ => rfl
    | _ => rfl

/-- **Streaming Project-Filter Fusion (`stream.calc-fuse` / `stream.project-join-fusion`)**:
Fuses `.project es i` directly above `.filter p j` into a single fused `.calc p es j` operator.
Exact row-sequence equality (`=`). -/
def calcFuseRule : Expansion where
  apply g n :=
    match n with
    | .project es i =>
      match prior g i with
      | .filter p j => .keep (.calc p es j)
      | _ => .keep n
    | _ => .keep n
  sound := by
    intro db g n
    cases n with
    | project es i =>
      simp only []
      cases hp : prior g i with
      | filter p j =>
        simp only [Replacement.result, Node.exec]
        have hprior : read (tables db g) i = (prior g i).exec db (read (tables db g)) :=
          (prior_exec db g i).symm
        rw [hprior, hp]
        rfl
      | _ => rfl
    | _ => rfl

/-- **Redundant Exchange Elision (`stream.exchange-elide`)**:
Bypasses a semantically transparent `.exchange _ i` node directly to its input `i`.
Exact row-sequence equality (`=`). -/
def exchangeElideRule : Expansion where
  apply _ n :=
    match n with
    | .exchange _ i => .bypass i
    | _ => .keep n
  sound := by
    intro db g n
    cases n <;> rfl

/-- **Trivial Calc Simplification (`stream.calc-trivial`)**:
Rewrites `.calc (.const true) es i` to `.project es i`. Exact row-sequence equality (`=`). -/
def calcTrivialRule : Expansion where
  apply _ n :=
    match n with
    | .calc (.const true) es i => .keep (.project es i)
    | _ => .keep n
  sound := by
    intro db g n
    cases n with
    | «calc» p es i =>
      cases p with
      | const b =>
        cases b with
        | true =>
          simp only [Replacement.result, Node.exec]
          have hf : ∀ t : Table, t.filter (test (.const true)) = t := by
            intro t
            induction t with
            | nil => rfl
            | cons r rs ih => simp [test, Pred.eval, Truth.accept, ih]
          rw [hf]
          rfl
        | false => rfl
      | _ => rfl
    | _ => rfl

end SummonDB.Rules.Stream
