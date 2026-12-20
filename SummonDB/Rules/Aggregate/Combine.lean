import SummonDB.Rewrite.Expansion
import SummonDB.Metadata.Cardinality
import SummonDB.DAG.Inputs

namespace SummonDB.DAG

theorem scalarColumns (cs : List AggCall) (t : Table) :
    Grouping.run {calls := cs} t = [cs.map fun c => c.run t] := by
  simp [Grouping.run, project]

theorem combineScalars (as bs : List AggCall) (t : Table) :
    joinRows .inner (.const true) (Grouping.run {calls := as} t) (Grouping.run {calls := bs} t) =
      Grouping.run {calls := as ++ bs} t := by
  rw [scalarColumns, scalarColumns, scalarColumns, List.map_append]
  rfl

def scalarMergeRule : Expansion where
  apply g n := match n with
    | .join .inner (.const true) i j =>
      match prior g i, prior g j with
      | .aggregate ⟨[], none, as⟩ a, .aggregate ⟨[], none, bs⟩ b =>
        if a = b then .keep (.aggregate {calls := as ++ bs} a) else .keep n
      | _, _ => .keep n
    | _ => .keep n
  sound db g n := by
    split
    · next i j =>
      split
      · next as a bs b hi hj =>
        split
        · next h =>
          subst b
          simp only [Node.exec, ← prior_exec db g i, ← prior_exec db g j, hi, hj]
          exact (combineScalars as bs _).symm
        · rfl
      · rfl
    · rfl

private def additive (c : AggCall) : Bool :=
  !c.distinct && match c.fn with
    | .count | .countExpr _ | .sum _ | .avg _ => true
    | _ => false

def stateSplitRule : Expansion where
  apply _ n := match n with
    | .aggregate ⟨[], none, a :: b :: bs⟩ i =>
      if additive a && (b :: bs).all (fun c => !additive c) then
        ⟨[.join .inner (.const true) 0 1,
           .aggregate {calls := [a]} (i+1), .aggregate {calls := b :: bs} i], 0⟩
      else .keep n
    | _ => .keep n
  sound db g n := by
    split
    · next a b bs i =>
      split
      · exact combineScalars [a] (b :: bs) (read (tables db g) i)
      · rfl
    · rfl

def metadataCountRule : Expansion where
  apply g n := match n with
    | .aggregate spec i =>
      if spec = globalGroup [.count] then
        match (read (cardBounds .none g) i).exact? with
        | some count => .keep (.values [.number] [[.num count]])
        | none => .keep n
      else .keep n
    | _ => .keep n
  sound db g n := by
    cases n with
    | aggregate spec i =>
      dsimp only
      split
      · next h =>
        subst spec
        split
        · next count hc =>
          have he := CardBound.length_eq_of_exact? hc
            (cardBounds_sound .none db (TableBounds.holds_none db) g i)
          change [[Cell.num count]] = (globalGroup [.count]).run (read (tables db g) i)
          have ht (r : Row) : test (.const true) r = true := rfl
          have hf (t : Table) : t.filter (test (.const true)) = t :=
            List.filter_eq_self.mpr fun r _ => ht r
          simp [globalGroup, scalarColumns, AggCall.run, orderRows, hf,
            Aggregate.eval, SummonDB.count, he]
        · rfl
      · rfl
    | _ => rfl

def expandGroupingSetsRule : Expansion where
  apply _ n := match n with
    | .aggregate ⟨ks, some (a :: b :: bs), cs⟩ i =>
      ⟨[.union true 0 1, .aggregate ⟨ks, some [a], cs⟩ (i+1),
         .aggregate ⟨ks, some (b :: bs), cs⟩ i], 0⟩
    | _ => .keep n
  sound db g n := by
    split
    · next ks a b bs cs i =>
      let t := read (tables db g) i
      change Grouping.run ⟨ks, some [a], cs⟩ t ++ Grouping.run ⟨ks, some (b :: bs), cs⟩ t =
        Grouping.run ⟨ks, some (a :: b :: bs), cs⟩ t
      simp [Grouping.run]
    · rfl

end SummonDB.DAG
