import SummonDB.Rewrite.Expansion

namespace SummonDB.DAG

/-!
## Physical Distribution, Exchange Fusion, Spool Collapse, and Shuffle-Union Rules

Covers:
- `phys.distribution`:
  - Redundant stacked exchange collapse: `exchange d (exchange _ k)` → `exchange d (i + 1 + k)`
  - Exchange-sort fusion: `exchange d (sort keys 0 none k)` → `sortExchange d keys (i + 1 + k)`
- `phys.spool-deadlock-guard` / `phys.materialize-inner`:
  - Redundant stacked spool collapse: `tableSpool (tableSpool k)` → `tableSpool (i + 1 + k)`
- `phys.shuffle-union-pushdown`:
  - Identical branch exchange pullup: `union all (exchange d x) (exchange d y)` →
    `exchange d (union all (i + 1 + x) (j + 1 + y))`
-/

private theorem read_tables_at (db : DB) :
    ∀ (g : Graph) (i : Nat) (n : Node), g[i]? = some n →
      read (tables db g) i = n.exec db (fun k => read (tables db g) (i + 1 + k))
  | [], _, _, h => by simp at h
  | m :: g, 0, n, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp [tables_cons, read, Nat.add_comm]; rfl
  | m :: g, i + 1, n, h => by
    simp only [List.getElem?_cons_succ] at h
    have ih := read_tables_at db g i n h
    simpa [tables_cons, read, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih

/-- Collapse redundant stacked exchanges, fuse `exchange (sort keys 0 none _)`,
    and collapse stacked `tableSpool` nodes. -/
def exchangeElimRule : Expansion where
  apply g n := match n with
    | .exchange d i =>
      match g[i]? with
      | some (.exchange _ k) => .keep (.exchange d (i + 1 + k))
      | some (.sort keys 0 none k) => .keep (.sortExchange d keys (i + 1 + k))
      | _ => .keep n
    | .tableSpool i =>
      match g[i]? with
      | some (.tableSpool k) => .keep (.tableSpool (i + 1 + k))
      | _ => .keep n
    | n => .keep n
  sound := by
    intro db g n
    cases n with
    | exchange d i =>
      dsimp only
      cases hi : g[i]? with
      | none => rfl
      | some child =>
        have hread := read_tables_at db g i child hi
        cases child with
        | exchange d' k =>
          change read (tables db g) (i + 1 + k) = read (tables db g) i
          rw [hread]; rfl
        | sort keys offset fetch k =>
          cases offset with
          | succ _ => rfl
          | zero =>
            cases fetch with
            | some _ => rfl
            | none =>
              change orderRows keys (read (tables db g) (i + 1 + k)) = read (tables db g) i
              rw [hread]
              simp [Node.exec, limitRows]
        | _ => rfl
    | tableSpool i =>
      dsimp only
      cases hi : g[i]? with
      | none => rfl
      | some child =>
        have hread := read_tables_at db g i child hi
        cases child with
        | tableSpool k =>
          change read (tables db g) (i + 1 + k) = read (tables db g) i
          rw [hread]; rfl
        | _ => rfl
    | _ => rfl

/-- Pull identical `exchange d` nodes out of both branches of a `union` (`phys.shuffle-union-pushdown`). -/
def shuffleUnionPullupRule : Expansion where
  apply g n := match n with
    | .union all i j =>
      match g[i]?, g[j]? with
      | some (.exchange d₁ x), some (.exchange d₂ y) =>
        if d₁ == d₂ then
          ⟨[.exchange d₁ 0, .union all (i + 1 + x) (j + 1 + y)], 0⟩
        else .keep n
      | _, _ => .keep n
    | n => .keep n
  sound := by
    intro db g n
    cases n with
    | union all i j =>
      dsimp only
      cases hi : g[i]? with
      | none => rfl
      | some ci =>
        cases hj : g[j]? with
        | none => cases ci <;> rfl
        | some cj =>
          cases ci with
          | exchange d₁ x =>
            cases cj with
            | exchange d₂ y =>
              dsimp only
              split
              · have hri : read (tables db g) i = read (tables db g) (i + 1 + x) :=
                  read_tables_at db g i (.exchange d₁ x) hi
                have hrj : read (tables db g) j = read (tables db g) (j + 1 + y) :=
                  read_tables_at db g j (.exchange d₂ y) hj
                change setRows all (read (tables db g) (i + 1 + x) ++ read (tables db g) (j + 1 + y)) =
                  setRows all (read (tables db g) i ++ read (tables db g) j)
                rw [hri, hrj]
              · rfl
            | _ => rfl
          | _ => rfl
    | _ => rfl

end SummonDB.DAG
