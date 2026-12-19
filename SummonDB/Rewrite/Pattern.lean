import SummonDB.Rewrite.Expansion

namespace SummonDB.DAG

structure FilterRule where
  match? : Pred → Node → Option Graph
  sound : ∀ p n out, match? p n = some out → ∀ db g,
    eval db (out ++ g) = (n.exec db (read (tables db g))).filter (test p)

def FilterRule.orElse (a b : FilterRule) : FilterRule where
  match? p n := (a.match? p n).orElse fun _ => b.match? p n
  sound := by
    intro p n out h
    cases ha : a.match? p n with
    | none =>
      rw [ha] at h
      exact b.sound p n out h
    | some v =>
      rw [ha] at h
      exact a.sound p n out (ha.trans h)

def FilterRule.expand (r : FilterRule) : Expansion where
  apply g n := match n with
    | .filter p i => ⟨(r.match? p (prior g i)).getD [n], 0⟩
    | _ => .keep n
  sound := by
    intro db g n
    split
    · next p i =>
      cases h : r.match? p (prior g i) with
      | none => rfl
      | some out =>
        change eval db (out ++ g) = _
        rw [r.sound _ _ _ h, prior_exec]
        rfl
    · rfl

end SummonDB.DAG
