import SummonDB.Rules.Aggregate.Combine
import SummonDB.Rules.Decorrelation.Semi
import SummonDB.Semantics.NullLaws

namespace SummonDB.Rules.Materialization
open DAG

/-- An execution-local spool keyed by its defining operator and translated inputs. -/
def cached (g : Graph) (wanted : Node) :
    Option {k : Nat // ∀ db, DAG.read (tables db g) k = wanted.exec db (DAG.read (tables db g))} :=
  (List.range g.length).findSome? fun k =>
    match h : prior g k with
    | .tableSpool j =>
      if e : prior g j = wanted then
        some (⟨k, by
          intro db
          rw [← prior_exec db g k, h, ← e, prior_exec]
          rfl⟩ : {i : Nat // ∀ db, DAG.read (tables db g) i =
            wanted.exec db (DAG.read (tables db g))})
      else none
    | _ => none

def resultCache : Expansion where
  apply g n := match cached g n with
    | some k => .bypass k.val
    | none => .keep n
  sound db g n := by
    split
    · next k _ => exact k.property db
    · rfl

def partialCalc : Expansion where
  apply g n := match n with
    | .calc p es i => match cached g (.filter p i) with
      | some k => .keep (.project es k.val)
      | none => .keep n
    | _ => .keep n
  sound db g n := by
    split
    · next p es i =>
      split
      · next k _ => exact congrArg (List.map (project es)) (k.property db)
      · rfl
    · rfl

/-- Read a scalar measure from the first column of a two-measure summary. -/
def summaryView : Expansion where
  apply g n := match n with
    | .aggregate ⟨[], none, [a]⟩ i =>
      match cached g (.aggregate {calls := [a, {fn := .count}]} i) with
      | some k => .keep (.project [.col 0] k.val)
      | none => .keep n
    | _ => .keep n
  sound db g n := by
    split
    · next a i =>
      split
      · next k _ =>
        change (DAG.read (tables db g) k.val).map (project [.col 0]) =
          Grouping.run {calls := [a]} (DAG.read (tables db g) i)
        rw [k.property db, Node.exec, scalarColumns, scalarColumns]
        rfl
      · rfl
    · rfl

def residualAgg : Expansion where
  apply g n := match n with
    | .aggregate ⟨[], none, a :: b :: rest⟩ i =>
      match cached g (.aggregate {calls := [a]} i) with
      | some k => ⟨[.join .inner (.const true) (k.val + 1) 0,
                      .aggregate {calls := b :: rest} i], 0⟩
      | none => .keep n
    | _ => .keep n
  sound db g n := by
    split
    · next a b rest i =>
      split
      · next k _ =>
        let t := DAG.read (tables db g) i
        change joinRows .inner (.const true) (DAG.read (tables db g) k.val)
          (Grouping.run {calls := b :: rest} t) = _
        rw [k.property db]
        exact combineScalars [a] (b :: rest) t
      · rfl
    · rfl

def tileRead : Expansion where
  apply g n := match n with
    | .aggregate ⟨ks, some (a :: b :: rest), cs⟩ i =>
      match cached g (.aggregate ⟨ks, some [a], cs⟩ i) with
      | some k => ⟨[.union true (k.val + 1) 0, .aggregate ⟨ks, some (b :: rest), cs⟩ i], 0⟩
      | none => .keep n
    | _ => .keep n
  sound db g n := by
    split
    · next ks a b rest cs i =>
      split
      · next k _ =>
        let t := DAG.read (tables db g) i
        change DAG.read (tables db g) k.val ++ Grouping.run ⟨ks, some (b :: rest), cs⟩ t =
          Grouping.run ⟨ks, some (a :: b :: rest), cs⟩ t
        rw [k.property db, Node.exec]
        simp [Grouping.run, t]
      · rfl
    · rfl

/-- Bind an equality parameter by reading the aggregate over its matching filtered sink. -/
def paramSink : Expansion where
  apply g n := match n with
    | .aggregate ⟨[], none, [⟨fn, d, .const true, ord⟩]⟩ i =>
      match prior g i with
      | .filter (.eq (.col j) (.lit v)) s =>
        match cached g (.aggregate {calls := [⟨fn,d,.eq (.col j) (.lit v),ord⟩]} s) with
        | some k => .bypass k.val
        | none => .keep n
      | _ => .keep n
    | _ => .keep n
  sound db g n := by
    split
    · next fn d ord i =>
      split
      · next j v s hi =>
        split
        · next k _ =>
          refine (k.property db).trans ?_
          simp only [Node.exec, ← prior_exec db g i, hi, scalarColumns, List.map_cons,
            List.map_nil, AggCall.run, List.filter_filter]
          simp [test, Pred.eval, Truth.accept]
          rfl
        · rfl
      · rfl
    · rfl

def mergeView : Expansion where
  apply g n := match n with
    | .filter p i => match prior g i with
      | .tableSpool s => match prior g s with
        | .project es a => .keep (.calc ((Lineage.projection es).predicate p) es a)
        | _ => .keep n
      | _ => .keep n
    | _ => .keep n
  sound db g n := by
    split
    · next p i =>
      split
      · next s hi =>
        split
        · next es a hs =>
          change ((DAG.read (tables db g) a).filter
            (test ((Lineage.projection es).predicate p))).map (project es) = _
          simp only [Node.exec, ← prior_exec db g i, hi, ← prior_exec db g s, hs,
            Lineage.test_predicate, List.filter_map]
        · rfl
      · rfl
    · rfl

/-- Route unbounded NOT EXISTS through the commit-aware anti join. -/
def streamAnti : Expansion where
  apply _ n := match n with
    | .correlate .anti p none i j => .keep (.join .anti p i j)
    | _ => .keep n
  sound db g n := by split <;> rfl

def optionalParam : Expansion where
  apply _ n := match n with
    | .filter (.or (.isNull (.lit v)) (.eq (.col j) (.lit w))) i =>
      if v = w then
        if v = .null then .bypass i else .keep (.filter (.eq (.col j) (.lit v)) i)
      else .keep n
    | _ => .keep n
  sound db g n := by
    split
    · next v j w i =>
      split
      · next h =>
        subst w
        split
        · next hv =>
          subst v
          symm
          apply List.filter_eq_self.mpr
          intro r _
          rw [Pred.test_or]
          simp [test, Pred.eval, Expr.eval, Truth.accept]
        · next hv =>
          apply List.filter_congr
          intro r _
          rw [Pred.test_or]
          simp [test, Pred.eval, Expr.eval, hv, Truth.accept]
      · rfl
    · rfl

def lookupParam : Expansion where
  apply g n := match n with
    | .correlate .semi (.eq (.col a) (.col b)) none i j =>
      match prior g j, DAG.read (tabulate rowWidthProperty.derive g) i with
      | .values _ [[v]], some w =>
        if a < w ∧ b = w then
          .keep (.filter ((Lineage.projection (identityExprs w ++ [.lit v])).predicate
            (.eq (.col a) (.col b))) i)
        else .keep n
      | _, _ => .keep n
    | _ => .keep n
  sound db g n := by
    split
    · next a b i j =>
      split
      · next _ v w hj hw =>
        split
        · have hr : DAG.read (tables db g) j = [[v]] := by rw [← prior_exec db g j, hj]; rfl
          simp only [Node.exec, hr]
          exact Decorrelation.pulloutSingleton _ _ [v] w (rowWidthProperty.correct db trivial g i w hw)
        · rfl
      · rfl
    · rfl

private def filterArgs? : Node → Option (Pred × Nat)
  | .filter p a => some (p, a)
  | _ => none

private theorem filterArgs?_eq_some {n : Node} {p : Pred} {a : Nat}
    (h : filterArgs? n = some (p, a)) : n = .filter p a := by
  cases n with
  | filter p' a' =>
    simp only [filterArgs?, Option.some.injEq, Prod.mk.injEq] at h
    rw [h.1, h.2]
  | _ => cases h

/-- Share a broad sink, keeping both residuals to preserve overlap and order. -/
def coalesce : Expansion where
  apply g n := match n with
    | .union true i j =>
      match filterArgs? (prior g i), filterArgs? (prior g j) with
      | some (p, a), some (q, b) =>
        if a = b ∧ p ≠ q then
          ⟨[.union true 0 1, .filter p 1, .filter q 0, .tableSpool 0, .filter (.or p q) a], 0⟩
        else .keep n
      | _, _ => .keep n
    | _ => .keep n
  sound db g n := by
    split
    · next i j =>
      split
      · next p a q b hi hj =>
        have hi' := filterArgs?_eq_some hi
        have hj' := filterArgs?_eq_some hj
        split
        · next h =>
          let t := DAG.read (tables db g) a
          let s := t.filter (test (.or p q))
          change s.filter (test p) ++ s.filter (test q) = DAG.read (tables db g) i ++ DAG.read (tables db g) j
          rw [← prior_exec db g i, hi', ← prior_exec db g j, hj', ← h.1]
          simp only [s, t, Node.exec, List.filter_filter]
          congr 1 <;> apply List.filter_congr <;> intro r _ <;> rw [Pred.test_or] <;>
            cases test p r <;> cases test q r <;> rfl
        · rfl
      · rfl
    · rfl

end SummonDB.Rules.Materialization
