import SummonDB.Rewrite.Expansion
import SummonDB.Semantics.Predicates

namespace SummonDB.DAG

/-!
## Access-Path Logical Rules: Constant-Table Filter Folding & Staged PREWHERE Splitting

Covers:
- `access.constraint-exclusion` / constant-table filter folding (`valuesFilterFoldRule`):
  folds `filter p (values s rows)` directly into `values s (rows.filter (test p))`,
  preserving exact schema `s` and row order.
- `access.prewhere-pushdown` (`prewhereSplitRule`):
  splits a conjunctive filter `filter (and p q) (scan t)` into staged
  `filter q (filter p (scan t))` when `p` is an equality predicate and `q` is a residual,
  preserving exact row order via `List.filter_filter` + `test_and`.
-/

private theorem read_tables_at_access (db : DB) :
    ∀ (g : Graph) (i : Nat) (n : Node), g[i]? = some n →
      read (tables db g) i = n.exec db (fun k => read (tables db g) (i + 1 + k))
  | [], _, _, h => by simp at h
  | m :: g, 0, n, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp [tables_cons, read, Nat.add_comm]; rfl
  | m :: g, i + 1, n, h => by
    simp only [List.getElem?_cons_succ] at h
    have ih := read_tables_at_access db g i n h
    simpa [tables_cons, read, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih

/-- Fold a filter directly into an immediate `values` child, preserving schema and exact order. -/
def valuesFilterFoldRule : Expansion where
  apply g n := match n with
    | .filter p i =>
      match g[i]? with
      | some (.values s rows) => .keep (.values s (rows.filter (test p)))
      | _ => .keep n
    | n => .keep n
  sound := by
    intro db g n
    cases n with
    | filter p i =>
      dsimp only
      cases hi : g[i]? with
      | none => rfl
      | some child =>
        cases child with
        | values s rows =>
          have hread : read (tables db g) i = rows :=
            read_tables_at_access db g i (.values s rows) hi
          change rows.filter (test p) = (read (tables db g) i).filter (test p)
          rw [hread]
        | _ => rfl
    | _ => rfl

/-- Recognize a selective point-equality lead predicate suitable for PREWHERE staging. -/
def isPrewhereLead : Pred → Bool
  | .eq (.col _) (.lit v) => v != .null
  | .eq (.lit v) (.col _) => v != .null
  | _ => false

/-- Stage a conjunctive filter `filter (and p q) (scan t)` into `filter q (filter p (scan t))`
    when `p` is a non-NULL point-equality lead predicate (`access.prewhere-pushdown`). -/
def prewhereSplitRule : Expansion where
  apply g n := match n with
    | .filter (.and p q) i =>
      match g[i]? with
      | some (.scan _) =>
        if isPrewhereLead p then
          ⟨[.filter q 0, .filter p i], 0⟩
        else .keep n
      | _ => .keep n
    | n => .keep n
  sound := by
    intro db g n
    cases n with
    | filter pred i =>
      cases pred with
      | and p q =>
        dsimp only
        cases hi : g[i]? with
        | none => rfl
        | some child =>
          cases child with
          | scan name =>
            dsimp only
            split
            · change ((read (tables db g) i).filter (test p)).filter (test q) =
                (read (tables db g) i).filter (test (.and p q))
              rw [List.filter_filter]
              apply List.filter_congr
              intro r _
              rw [test_and, Bool.and_comm]
            · rfl
          | _ => rfl
      | _ => rfl
    | _ => rfl

end SummonDB.DAG
