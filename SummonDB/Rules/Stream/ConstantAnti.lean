import SummonDB.Rewrite.Registry.Core
import SummonDB.Rules.Decorrelation.Semi
import SummonDB.Rules.Decorrelation.Eliminate

namespace SummonDB.DAG

/-!
# Constant-Predicate Streaming Existence / Anti-Join Lowering (`stream.const-anti-join-count`)

Lowers constant-`TRUE` existence (`.semi`) and anti-existence (`.anti`) joins and
correlates (with `fetch = none` or `fetch = some (_ + 1)`) against a changing,
non-literal RHS `j` into a global RHS `COUNT(*)` followed by a single-row
empty/nonempty semi-join test:

- `.anti (.const true) i j` → `.join .semi (.eq (.col w) (.lit 0)) (i + 1) 0`
  over `.aggregate (globalGroup [.count]) j`
- `.semi (.const true) i j` → `.join .semi (.gt (.col w) (.lit 0)) (i + 1) 0`
  over `.aggregate (globalGroup [.count]) j`

Guards:
1. LHS `i` has certified uniform row width `w` (`rowWidthProperty`).
2. Neither LHS `i` nor RHS `j` is provably empty (`refinedCardProperty`), so this
   rule does not duplicate existing empty-relation pruning (`join.empty-prune`,
   `join.empty-anti-bypass`, `decorrelate.unnest`).
3. RHS `j` is not provably non-empty (`!rightCard.isNonEmpty`) and is not a literal
   `.values` node, targeting genuinely changing non-literal RHS inputs (and avoiding
   re-wrapping already-aggregated global counts or constant literals).
4. Correlate `fetch = some 0` is refused (handled by zero-fetch elimination).
-/

/-- Exact row-sequence equivalence for lowering a constant-`TRUE` anti-join to a
    global RHS `COUNT(*)` followed by a `count = 0` semi-join test. -/
theorem countAnti (l r : Table) (width : Nat) (hw : ∀ a ∈ l, a.length = width) :
    joinRows .anti (.const true) l r =
      joinRows .semi (.eq (.col width) (.lit 0)) l ((globalGroup [.count]).run r) := by
  have hc : (globalGroup [.count]).run r = [[Cell.num r.length]] := by
    simp [globalGroup, Grouping.run, project, AggCall.run, orderRows, test, Pred.eval,
      Truth.accept, Aggregate.eval, count]
  rw [hc]
  apply List.filter_congr
  intro a ha
  have hzero : test (.eq (.col width) (.lit 0)) (a ++ [Cell.num r.length]) = r.isEmpty := by
    rw [← hw a ha]
    have hget : (a ++ [Cell.num r.length])[a.length]? = some (Cell.num r.length) := by
      simp [List.getElem?_append_right]
    change ((((a ++ [Cell.num r.length])[a.length]?).getD .null).sqlEq (Cell.num 0)).getD false = _
    rw [hget]
    cases r with
    | nil => rfl
    | cons x xs =>
      have hne : (xs.length : ℚ) + 1 ≠ 0 := by
        exact_mod_cast Nat.succ_ne_zero xs.length
      simp [Cell.sqlEq, Cell.num, Cell.null, hne]
  simp only [limitRows, List.filter_cons, hzero, List.filter_nil]
  simp only [test, Pred.eval, Truth.accept, Option.getD, List.filter_true]
  cases r.isEmpty <;> rfl

private def cardBoundsProp := refinedCardProperty predUnsatisfiable predUnsatisfiable_sound
private def constAntiFacts := cardBoundsProp.prod rowWidthProperty

/-- Whether a node is a literal `.values` relation. -/
def isLiteralNode : Node → Bool
  | .values _ _ => true
  | _ => false

/-- Returns the certified LHS row width `w` when `i` and `j` satisfy the streaming
    constant-existence/anti lowering guards:
    - LHS is not provably empty,
    - RHS is not provably empty and not provably non-empty (changing RHS),
    - RHS is non-literal (not `.values`). -/
def canLowerConstExistence (g : Graph) (i j : Nat) : Option Nat :=
  let cache := tabulate constAntiFacts.derive g
  let leftF := read cache i
  let rightF := read cache j
  if !leftF.1.isEmpty && !rightF.1.isEmpty && !rightF.1.isNonEmpty && !isLiteralNode (prior g j) then
    leftF.2
  else
    none

private theorem canLowerConstExistence_width (db : DB) (g : Graph) (i j w : Nat)
    (h : canLowerConstExistence g i j = some w) :
    ∀ a ∈ read (tables db g) i, a.length = w := by
  unfold canLowerConstExistence at h
  dsimp only at h
  split at h
  · simp only [constAntiFacts, Property.read_prod] at h
    exact rowWidthProperty.correct db trivial g i w h
  · cases h

/-- Construct the lowered replacement for constant-`TRUE` semi/anti existence. -/
def lowerConstExistence (isAnti : Bool) (g : Graph) (i j : Nat) (n : Node) : Replacement :=
  match canLowerConstExistence g i j with
  | some w =>
    let pred := if isAnti then Pred.eq (.col w) (.lit 0) else Pred.gt (.col w) (.lit 0)
    ⟨[.join .semi pred (i + 1) 0, .aggregate (globalGroup [.count]) j], 0⟩
  | none => .keep n

private theorem lowerConstExistence_sound (db : DB) (g : Graph) (isAnti : Bool) (i j : Nat)
    (n : Node)
    (heq : n.exec db (read (tables db g)) =
      joinRows (if isAnti then .anti else .semi) (.const true)
        (read (tables db g) i) (read (tables db g) j)) :
    (lowerConstExistence isAnti g i j n).result db g = n.exec db (read (tables db g)) := by
  unfold lowerConstExistence
  cases h : canLowerConstExistence g i j with
  | none => rfl
  | some w =>
    have hw := canLowerConstExistence_width db g i j w h
    rw [heq]
    cases isAnti
    · change joinRows .semi (.gt (.col w) (.lit 0))
        (read (tables db g) i) ((globalGroup [.count]).run (read (tables db g) j)) =
        joinRows .semi (.const true) (read (tables db g) i) (read (tables db g) j)
      exact (Rules.Decorrelation.countExists _ _ w hw).symm
    · change joinRows .semi (.eq (.col w) (.lit 0))
        (read (tables db g) i) ((globalGroup [.count]).run (read (tables db g) j)) =
        joinRows .anti (.const true) (read (tables db g) i) (read (tables db g) j)
      exact (countAnti _ _ w hw).symm

/-- Certified local DAG expansion for `stream.const-anti-join-count`. -/
def constantAntiJoinCountRule : Expansion where
  apply g n := match n with
    | .join .semi (.const true) i j => lowerConstExistence false g i j n
    | .join .anti (.const true) i j => lowerConstExistence true g i j n
    | .correlate .semi (.const true) none i j => lowerConstExistence false g i j n
    | .correlate .semi (.const true) (some (_ + 1)) i j => lowerConstExistence false g i j n
    | .correlate .anti (.const true) none i j => lowerConstExistence true g i j n
    | .correlate .anti (.const true) (some (_ + 1)) i j => lowerConstExistence true g i j n
    | _ => .keep n
  sound db g n := by
    cases n with
    | join k p i j =>
      cases k with
      | semi =>
        cases p with
        | const b =>
          cases b with
          | true => exact lowerConstExistence_sound db g false i j _ rfl
          | false => rfl
        | _ => rfl
      | anti =>
        cases p with
        | const b =>
          cases b with
          | true => exact lowerConstExistence_sound db g true i j _ rfl
          | false => rfl
        | _ => rfl
      | _ => rfl
    | correlate k p fetch i j =>
      cases k with
      | semi =>
        cases p with
        | const b =>
          cases b with
          | true =>
            cases fetch with
            | none => exact lowerConstExistence_sound db g false i j _ rfl
            | some m =>
              cases m with
              | zero => rfl
              | succ m' =>
                exact lowerConstExistence_sound db g false i j _
                  (Rules.Decorrelation.joinRows_semi_some_succ (.const true) _ _ m')
          | false => rfl
        | _ => rfl
      | anti =>
        cases p with
        | const b =>
          cases b with
          | true =>
            cases fetch with
            | none => exact lowerConstExistence_sound db g true i j _ rfl
            | some m =>
              cases m with
              | zero => rfl
              | succ m' =>
                exact lowerConstExistence_sound db g true i j _
                  (Rules.Decorrelation.joinRows_anti_some_succ (.const true) _ _ m')
          | false => rfl
        | _ => rfl
      | _ => rfl
    | _ => rfl

/-! ## Guardedness Lemmas -/

theorem canLowerConstExistence_eq_none_of_literal_rhs (g : Graph) (i j : Nat)
    (s : Schema) (rows : Table) (hj : prior g j = .values s rows) :
    canLowerConstExistence g i j = none := by
  simp [canLowerConstExistence, hj, isLiteralNode]

theorem canLowerConstExistence_eq_none_of_empty_rhs (g : Graph) (i j : Nat)
    (he : (read (tabulate cardBoundsProp.derive g) j).isEmpty = true) :
    canLowerConstExistence g i j = none := by
  simp [canLowerConstExistence, constAntiFacts, Property.read_prod, he]

theorem canLowerConstExistence_eq_none_of_nonempty_rhs (g : Graph) (i j : Nat)
    (hne : (read (tabulate cardBoundsProp.derive g) j).isNonEmpty = true) :
    canLowerConstExistence g i j = none := by
  simp [canLowerConstExistence, constAntiFacts, Property.read_prod, hne]

theorem canLowerConstExistence_eq_none_of_empty_lhs (g : Graph) (i j : Nat)
    (he : (read (tabulate cardBoundsProp.derive g) i).isEmpty = true) :
    canLowerConstExistence g i j = none := by
  simp [canLowerConstExistence, constAntiFacts, Property.read_prod, he]

theorem constantAntiJoinCountRule_refuses_fetch_zero (g : Graph) (k : JoinKind)
    (p : Pred) (i j : Nat) :
    constantAntiJoinCountRule.apply g (.correlate k p (some 0) i j) =
      .keep (.correlate k p (some 0) i j) := by
  cases k <;> cases p <;> try rfl
  all_goals rename_i b; cases b <;> rfl

/-- Graph-wide pass for `stream.const-anti-join-count`. -/
def constantAntiJoinCount : Pass :=
  constantAntiJoinCountRule.toPass "stream.const-anti-join-count"

theorem constantAntiJoinCount_equivalent (g : Graph) :
    Equivalent (constantAntiJoinCount.apply g) g :=
  fun db => constantAntiJoinCount.sound db g

/-- Certified exploration rule for `stream.const-anti-join-count` (priority 45). -/
def ConstantAntiTopicRule : Rule :=
  .ofExpansion
    ⟨"stream.const-anti-join-count", "stream", [.explore], 45,
      fun
        | .join .semi (.const true) _ _ | .join .anti (.const true) _ _
        | .correlate .semi (.const true) none _ _
        | .correlate .semi (.const true) (some (_ + 1)) _ _
        | .correlate .anti (.const true) none _ _
        | .correlate .anti (.const true) (some (_ + 1)) _ _ => true
        | _ => false⟩
    constantAntiJoinCountRule

end SummonDB.DAG
