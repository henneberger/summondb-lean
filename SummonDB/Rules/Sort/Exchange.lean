import SummonDB.Rewrite.Expansion
import SummonDB.DAG.Inputs

namespace SummonDB.DAG

def sortPreservingExchangeRule : Expansion where
  apply g n := match n with
    | .sort ks 0 none i =>
      match prior g i with
      | .exchange d j => .keep (.sortExchange d ks j)
      | _ => .keep n
    | _ => .keep n
  sound db g n := by
    split
    · next ks i =>
      split
      · next d j hi => simp only [Node.exec, ← prior_exec db g i, hi]; rfl
      · rfl
    · rfl

def topKShuffleRule : Expansion where
  apply g n := match n with
    | .sort ks offset (some count) i =>
      match prior g i with
      | .exchange (.hash cols) j =>
        ⟨[.exchange (.hash cols) 0, .sort ks offset (some count) j], 0⟩
      | _ => .keep n
    | _ => .keep n
  sound db g n := by
    split
    · next ks offset count i =>
      split
      · next cols j hi => simp only [Node.exec, ← prior_exec db g i, hi]; rfl
      · rfl
    · rfl

end SummonDB.DAG
