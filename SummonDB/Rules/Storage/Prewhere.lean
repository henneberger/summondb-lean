import SummonDB.Rewrite.Expansion
import SummonDB.Semantics.Predicates

namespace SummonDB.DAG

/-- Columnar I/O + selectivity priority rank for `PREWHERE` staging (lower runs first):
- `0`: constant predicates (`const`, `unknown`) — 0 columns read
- `1`: single-column `IS NULL` — NULL-mask only
- `2`: single-column point equality / `notDistinct` against literal — Bloom/dict/zone eligible
- `3`: single-column range `gt` against literal — zone-map eligible
- `4`: negation of cheap single-column predicate
- `5`: multi-column or arithmetic / compound predicates. -/
def prewhereRank : Pred → Nat
  | .const _ | .unknown => 0
  | .isNull (.col _) => 1
  | .eq (.col _) (.lit _) | .eq (.lit _) (.col _) => 2
  | .notDistinct (.col _) (.lit _) | .notDistinct (.lit _) (.col _) => 2
  | .gt (.col _) (.lit _) | .gt (.lit _) (.col _) => 3
  | .neg (.isNull (.col _)) => 4
  | _ => 5

/-- Reorder conjunctive filter predicates by `prewhereRank` (`col.prewhere-stage`).
Preserves exact row order, multiplicities, and schema unconditionally. -/
def prewhereOrderRule : Expansion where
  apply _ n := match n with
    | .filter (.and a b) i =>
      if prewhereRank b < prewhereRank a then
        .keep (.filter (.and b a) i)
      else
        .keep n
    | n => .keep n
  sound := by
    intro db g n
    cases n with
    | filter p i =>
      cases p with
      | and a b =>
        dsimp only
        split
        · change (read (tables db g) i).filter (test (.and b a)) =
            (read (tables db g) i).filter (test (.and a b))
          apply List.filter_congr
          intro r _
          rw [test_and, test_and, Bool.and_comm]
        · rfl
      | _ => rfl
    | _ => rfl

/-- Reorder conjunctive predicates inside `calc (and a b) es i` by `prewhereRank`. -/
def calcPrewhereOrderRule : Expansion where
  apply _ n := match n with
    | .calc (.and a b) es i =>
      if prewhereRank b < prewhereRank a then
        .keep (.calc (.and b a) es i)
      else
        .keep n
    | n => .keep n
  sound := by
    intro db g n
    cases n with
    | «calc» p es i =>
      cases p with
      | and a b =>
        dsimp only
        split
        · change ((read (tables db g) i).filter (test (.and b a))).map (project es) =
            ((read (tables db g) i).filter (test (.and a b))).map (project es)
          congr 1
          apply List.filter_congr
          intro r _
          rw [test_and, test_and, Bool.and_comm]
        · rfl
      | _ => rfl
    | _ => rfl

end SummonDB.DAG
