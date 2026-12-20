import SummonDB.Rewrite.Expansion
import SummonDB.Semantics.Predicates

namespace SummonDB.DAG

/-!
## Certified Columnar Storage Rewrite Rules: PREWHERE Ordering & Late-Mat Calc Fusion

Covers `col.prewhere-stage` and `col.late-decode` / `col.global-late-mat`:
- `prewhereOrderRule`: reorders conjunctive filter predicates `filter (and a b) i`
  by columnar I/O and selectivity rank so cheap, selective single-column predicates
  (constants, `IS NULL`, point equalities, single-column ranges) evaluate before
  expensive multi-column or arithmetic predicates.
- `lateMatCalcFuseRule`: fuses `project es (filter p j)` into `calc p es (i + 1 + j)`,
  exposing a single late-materialization operator (`DAG.Node.calc`) to columnar
  execution (`execFilterProjectWithColumnar`) while preserving exact row order and
  DAG sharing.
- `calcPrewhereOrderRule`: applies `PREWHERE` conjunct ordering inside `calc`.
-/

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

private theorem read_tables_at_storage (db : DB) :
    ∀ (g : Graph) (i : Nat) (n : Node), g[i]? = some n →
      read (tables db g) i = n.exec db (fun k => read (tables db g) (i + 1 + k))
  | [], _, _, h => by simp at h
  | m :: g, 0, n, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp [tables_cons, read, Nat.add_comm]; rfl
  | m :: g, i + 1, n, h => by
    simp only [List.getElem?_cons_succ] at h
    have ih := read_tables_at_storage db g i n h
    simpa [tables_cons, read, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih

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

/-- Fuse `project es` directly above `filter p` into a single `calc p es` node
(`col.late-decode`), enabling two-stage columnar late materialization without
materializing intermediate full rows. -/
def lateMatCalcFuseRule : Expansion where
  apply g n := match n with
    | .project es i =>
      match g[i]? with
      | some (.filter p j) => .keep (.calc p es (i + 1 + j))
      | _ => .keep n
    | n => .keep n
  sound := by
    intro db g n
    cases n with
    | project es i =>
      dsimp only
      cases hi : g[i]? with
      | none => rfl
      | some child =>
        cases child with
        | filter p j =>
          have hread : read (tables db g) i = (read (tables db g) (i + 1 + j)).filter (test p) :=
            read_tables_at_storage db g i (.filter p j) hi
          change ((read (tables db g) (i + 1 + j)).filter (test p)).map (project es) =
            (read (tables db g) i).map (project es)
          rw [hread]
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
