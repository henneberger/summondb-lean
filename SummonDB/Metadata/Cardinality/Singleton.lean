import SummonDB.Metadata.Cardinality

namespace SummonDB.DAG

private def cardAt (g : Graph) (idx : Nat) : CardBound :=
  read (tabulate (cardProperty TableBounds.none).derive g) idx

def isAtMostOneRow (g : Graph) (idx : Nat) : Bool :=
  match (cardAt g idx).upper with
  | some u => decide (u ≤ 1)
  | none => false

theorem isAtMostOneRow_sound (db : DB) (g : Graph) (idx : Nat)
    (h : isAtMostOneRow g idx = true) : (read (tables db g) idx).length ≤ 1 := by
  have hcard := (cardProperty TableBounds.none).correct db (TableBounds.holds_none db) g idx
  unfold isAtMostOneRow cardAt at h
  cases hu : (read (tabulate (cardProperty TableBounds.none).derive g) idx).upper with
  | none => simp [hu] at h
  | some u =>
    simp only [hu, decide_eq_true_eq] at h
    exact Nat.le_trans (hcard.2 u hu) h

def isExactOneRow (g : Graph) (idx : Nat) : Bool :=
  let bound := cardAt g idx
  bound.lower == 1 && bound.upper == some 1

theorem isExactOneRow_sound (db : DB) (g : Graph) (idx : Nat)
    (h : isExactOneRow g idx = true) : (read (tables db g) idx).length = 1 := by
  have hcard := (cardProperty TableBounds.none).correct db (TableBounds.holds_none db) g idx
  unfold isExactOneRow cardAt at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  have hlo : 1 ≤ (read (tables db g) idx).length := h.1 ▸ hcard.1
  have hhi : (read (tables db g) idx).length ≤ 1 := hcard.2 1 h.2
  omega

end SummonDB.DAG
