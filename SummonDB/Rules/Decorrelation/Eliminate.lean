import SummonDB.Metadata.Constraints.Empty
import SummonDB.Metadata.Width
import SummonDB.Rules.Predicate.Conditions
import SummonDB.Rewrite.Schema
import SummonDB.Rewrite.Expansion

namespace SummonDB.Rules.Decorrelation
open SummonDB.DAG

/-!
# Certified Decorrelation and Correlated-Subquery Elimination

Proves exact-order semantic equivalences between `Node.correlate` and `Node.join` /
projection / bypass / empty plans under precise cardinality and fetch guards:

1. Unbounded `correlate k p none i j` = `join k p i j` for every `JoinKind`.
2. Existential fetch elimination (`subq.exists-limit`, `subq.exists-semijoin`,
   `subq.notexists-antijoin`): for `.semi` and `.anti`, any positive `fetch = some (n + 1)`
   is semantically identical to `fetch = none`, yielding a standard `join .semi` / `join .anti`.
3. Zero-fetch elimination: `fetch = some 0` makes `.inner`/`.semi` empty, `.anti` bypass `i`,
   and `.left w` a NULL-padding projection of `i`.
4. Cardinality-bounded decorrelation (`subq.scalar-decorrelate`, `subq.lateral-decorrelate`):
   whenever `CardBound(j).upper = some u` with `u ≤ n`, `correlate k p (some n) i j` =
   `join k p i j` for all valid correlate join kinds (exact row-for-row equality).
5. Empty inner/outer elimination: when `j` is provably empty (`CardBound.isEmpty`),
   `.inner`/`.semi` are empty, `.anti` bypasses `i`, and `.left w` projects NULL padding;
   when `i` is provably empty, `.inner`/`.semi`/`.anti`/`.left w` are empty.
-/

/-! ## Core `limitRows` and `joinRows` Lemmas -/

private theorem flatMap_congr_eq {α β : Type} {xs : List α} {f g : α → List β}
    (h : ∀ x ∈ xs, f x = g x) : xs.flatMap f = xs.flatMap g := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    simp only [List.flatMap_cons]
    rw [h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

private theorem filter_congr_eq {α : Type} {xs : List α} {p q : α → Bool}
    (h : ∀ x ∈ xs, p x = q x) : xs.filter p = xs.filter q := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    simp only [List.filter_cons, h a (List.mem_cons_self ..),
      ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

theorem limitRows_of_length_le {n : Nat} {xs : Table} (h : xs.length ≤ n) :
    limitRows (some n) xs = xs := by
  simp [limitRows, List.take_of_length_le h]

theorem limitRows_zero (xs : Table) : limitRows (some 0) xs = [] := by
  simp [limitRows]

theorem limitRows_succ_isEmpty (n : Nat) (xs : Table) :
    (limitRows (some (n + 1)) xs).isEmpty = xs.isEmpty := by
  cases xs <;> rfl

private theorem filter_map_append_left (p : Pred) (a : Row) (r : Table) :
    (r.map (a ++ ·)).filter (test p) = (r.filter fun b => test p (a ++ b)).map (a ++ ·) := by
  induction r with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.map_cons, List.filter_cons]
    cases hp : test p (a ++ b) <;> simp [ih]

private theorem filter_flatMap_append (p : Pred) (l r : Table) :
    (l.flatMap fun a => r.map (a ++ ·)).filter (test p) =
      l.flatMap fun a => (r.filter fun b => test p (a ++ b)).map (a ++ ·) := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.flatMap_cons, List.filter_append, filter_map_append_left, ih]

theorem joinRows_correlate_unbounded (k : JoinKind) (p : Pred) (l r : Table) :
    joinRows k p l r none = joinRows k p l r := rfl

theorem joinRows_semi_some_succ (p : Pred) (l r : Table) (n : Nat) :
    joinRows .semi p l r (some (n + 1)) = joinRows .semi p l r none := by
  simp only [joinRows]
  apply filter_congr_eq
  intro a _
  rw [limitRows_succ_isEmpty]; rfl

theorem joinRows_anti_some_succ (p : Pred) (l r : Table) (n : Nat) :
    joinRows .anti p l r (some (n + 1)) = joinRows .anti p l r none := by
  simp only [joinRows]
  apply filter_congr_eq
  intro a _
  rw [limitRows_succ_isEmpty]; rfl

theorem joinRows_inner_some_of_le (p : Pred) (l r : Table) {n : Nat} (h : r.length ≤ n) :
    joinRows .inner p l r (some n) = joinRows .inner p l r none := by
  simp only [joinRows, extend, filter_flatMap_append]
  apply flatMap_congr_eq
  intro a _
  have hle : (r.filter fun b => test p (a ++ b)).length ≤ n :=
    Nat.le_trans (List.length_filter_le _ _) h
  rw [limitRows_of_length_le hle]

theorem joinRows_left_some_of_le (w : Nat) (p : Pred) (l r : Table) {n : Nat} (h : r.length ≤ n) :
    joinRows (.left w) p l r (some n) = joinRows (.left w) p l r none := by
  simp only [joinRows]
  apply flatMap_congr_eq
  intro a _
  have hle : (r.filter fun b => test p (a ++ b)).length ≤ n :=
    Nat.le_trans (List.length_filter_le _ _) h
  rw [limitRows_of_length_le hle]
  rfl

theorem joinRows_some_of_le (k : JoinKind) (p : Pred) (l r : Table) {n : Nat} (h : r.length ≤ n) :
    joinRows k p l r (some n) = joinRows k p l r none := by
  cases k with
  | inner => exact joinRows_inner_some_of_le p l r h
  | semi =>
    simp only [joinRows]
    apply filter_congr_eq
    intro a _
    have hle : (r.filter fun b => test p (a ++ b)).length ≤ n :=
      Nat.le_trans (List.length_filter_le _ _) h
    rw [limitRows_of_length_le hle]; rfl
  | anti =>
    simp only [joinRows]
    apply filter_congr_eq
    intro a _
    have hle : (r.filter fun b => test p (a ++ b)).length ≤ n :=
      Nat.le_trans (List.length_filter_le _ _) h
    rw [limitRows_of_length_le hle]; rfl
  | left w => exact joinRows_left_some_of_le w p l r h
  | right w =>
    simp only [joinRows]
    congr 1
    apply flatMap_congr_eq
    intro a _
    have hle : (r.filter fun b => test p (a ++ b)).length ≤ n :=
      Nat.le_trans (List.length_filter_le _ _) h
    rw [limitRows_of_length_le hle]; rfl
  | full u v =>
    simp only [joinRows]
    congr 1
    apply flatMap_congr_eq
    intro a _
    have hle : (r.filter fun b => test p (a ++ b)).length ≤ n :=
      Nat.le_trans (List.length_filter_le _ _) h
    rw [limitRows_of_length_le hle]; rfl

theorem joinRows_fetch_zero_inner (p : Pred) (l r : Table) :
    joinRows .inner p l r (some 0) = [] := by
  simp [joinRows, limitRows, extend]

theorem joinRows_fetch_zero_semi (p : Pred) (l r : Table) :
    joinRows .semi p l r (some 0) = [] := by
  simp [joinRows, limitRows]

theorem joinRows_fetch_zero_anti (p : Pred) (l r : Table) :
    joinRows .anti p l r (some 0) = l := by
  simp [joinRows, limitRows]

theorem joinRows_fetch_zero_left (w : Nat) (p : Pred) (l r : Table) :
    joinRows (.left w) p l r (some 0) = l.map (· ++ List.replicate w .null) := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp [joinRows, limitRows, extend] at ih ⊢
    exact ih

theorem joinRows_right_nil_inner (p : Pred) (l : Table) (fetch : Option Nat) :
    joinRows .inner p l [] fetch = [] := by
  cases fetch <;> simp [joinRows, limitRows, extend]

theorem joinRows_right_nil_semi (p : Pred) (l : Table) (fetch : Option Nat) :
    joinRows .semi p l [] fetch = [] := by
  cases fetch <;> simp [joinRows, limitRows]

theorem joinRows_right_nil_anti (p : Pred) (l : Table) (fetch : Option Nat) :
    joinRows .anti p l [] fetch = l := by
  cases fetch <;> simp [joinRows, limitRows]

theorem joinRows_right_nil_left (w : Nat) (p : Pred) (l : Table) (fetch : Option Nat) :
    joinRows (.left w) p l [] fetch = l.map (· ++ List.replicate w .null) := by
  induction l with
  | nil => cases fetch <;> rfl
  | cons a as ih =>
    cases fetch <;> simp [joinRows, limitRows, extend] at ih ⊢ <;> exact ih

theorem joinRows_left_nil_inner (p : Pred) (r : Table) (fetch : Option Nat) :
    joinRows .inner p [] r fetch = [] := by
  cases fetch <;> rfl

theorem joinRows_left_nil_semi (p : Pred) (r : Table) (fetch : Option Nat) :
    joinRows .semi p [] r fetch = [] := rfl

theorem joinRows_left_nil_anti (p : Pred) (r : Table) (fetch : Option Nat) :
    joinRows .anti p [] r fetch = [] := rfl

theorem joinRows_left_nil_left (w : Nat) (p : Pred) (r : Table) (fetch : Option Nat) :
    joinRows (.left w) p [] r fetch = [] := rfl

/-! ## NULL-Padding Projection Helper -/

def leftNullPadExprs (leftWidth rightWidth : Nat) : List Expr :=
  (List.range leftWidth).map Expr.col ++ List.replicate rightWidth (.lit .null)

private theorem project_range_col_eq :
    ∀ (r : Row), SummonDB.project ((List.range r.length).map Expr.col) r = r := by
  intro r
  apply List.ext_getElem
  · simp [SummonDB.project]
  · intro i h1 h2
    simp only [SummonDB.project, List.getElem_map, List.getElem_range, Expr.eval, Row.atCol]
    rw [List.getElem?_eq_getElem h2]
    rfl

theorem project_leftNullPadExprs (w rw : Nat) (r : Row) (hr : r.length = w) :
    SummonDB.project (leftNullPadExprs w rw) r = r ++ List.replicate rw .null := by
  subst hr
  unfold leftNullPadExprs SummonDB.project
  rw [List.map_append]
  congr 1
  · exact project_range_col_eq r
  · simp [Expr.eval]

/-! ## Certified Decorrelation Expansion -/

private def cardBounds := refinedCardProperty predUnsatisfiable predUnsatisfiable_sound
private def facts := cardBounds.prod rowWidthProperty

private def fetchFitsBound (fetch : Option Nat) (b : CardBound) : Bool :=
  match fetch with
  | none => true
  | some n => match b.upper with
    | some u => u ≤ n
    | none => false

private theorem keep_result (db : DB) (g : Graph) (n : Node) :
    (Replacement.keep n).result db g = n.exec db (DAG.read (tables db g)) := rfl

/-- Local DAG expansion that decorrelates `Node.correlate` into `Node.join`, bypass,
    or empty filter whenever exact order-preserving and schema-preserving premises hold. -/
def correlateDecorrelateRule : Expansion where
  apply g n := match n with
    | .correlate k p fetch i j =>
      let cache := tabulate facts.derive g
      let leftF := DAG.read cache i
      let rightF := DAG.read cache j
      let rightEmpty := rightF.1.isEmpty || fetch == some 0
      match k with
      | .semi =>
        if leftF.1.isEmpty then .bypass i
        else if rightEmpty then .keep (.filter (.const false) i)
        else .keep (.join .semi p i j)
      | .anti =>
        if leftF.1.isEmpty || rightEmpty then .bypass i
        else .keep (.join .anti p i j)
      | .inner | .left _ | .right _ | .full _ _ =>
        if fetchFitsBound fetch rightF.1 then .keep (.join k p i j)
        else .keep n
    | _ => .keep n
  sound := by
    intro db g n
    cases n with
    | correlate k p fetch i j =>
      dsimp only
      have hli := cardBounds.correct db trivial g i
      have hri := cardBounds.correct db trivial g j
      have hfit : ∀ (h : fetchFitsBound fetch (DAG.read (tabulate cardBounds.derive g) j) = true),
          joinRows k p (DAG.read (tables db g) i) (DAG.read (tables db g) j) fetch =
            joinRows k p (DAG.read (tables db g) i) (DAG.read (tables db g) j) none := by
        intro hf
        cases fetch with
        | none => rfl
        | some m =>
          simp only [fetchFitsBound] at hf
          cases hu : (DAG.read (tabulate cardBounds.derive g) j).upper with
          | none => simp [hu] at hf
          | some u =>
            simp only [hu, decide_eq_true_eq] at hf
            have hlen : (DAG.read (tables db g) j).length ≤ m :=
              Nat.le_trans (hri.2 u hu) hf
            exact joinRows_some_of_le k p _ _ hlen
      cases k with
      | semi =>
        simp only [facts, Property.read_prod]
        split
        · next hle =>
          have hnil := CardBound.eq_nil_of_isEmpty hle hli
          simp [Replacement.result, Replacement.bypass, Node.exec, hnil, joinRows_left_nil_semi]
        · split
          · next _ hre =>
            rw [keep_result]
            simp only [Node.exec]
            have hfilt : (DAG.read (tables db g) i).filter (test (.const false)) = [] := by
              simp [test, Pred.eval, Truth.accept]
            rw [hfilt]
            rcases Bool.or_eq_true _ _ |>.mp hre with hempty | hzero
            · have hnil := CardBound.eq_nil_of_isEmpty hempty hri
              rw [hnil, joinRows_right_nil_semi]
            · have hz : fetch = some 0 := eq_of_beq hzero
              rw [hz, joinRows_fetch_zero_semi]
          · next _ hre =>
            rw [keep_result]
            simp only [Node.exec]
            cases fetch with
            | none => rfl
            | some m =>
              cases m with
              | zero => simp at hre
              | succ m' => exact (joinRows_semi_some_succ p _ _ m').symm
      | anti =>
        simp only [facts, Property.read_prod]
        split
        · next hcond =>
          simp only [Replacement.result, Replacement.bypass, List.nil_append, Node.exec]
          rcases Bool.or_eq_true _ _ |>.mp hcond with hle | hre
          · have hnil := CardBound.eq_nil_of_isEmpty hle hli
            rw [hnil, joinRows_left_nil_anti]
          · rcases Bool.or_eq_true _ _ |>.mp hre with hempty | hzero
            · have hnil := CardBound.eq_nil_of_isEmpty hempty hri
              rw [hnil, joinRows_right_nil_anti]
            · have hz : fetch = some 0 := eq_of_beq hzero
              rw [hz, joinRows_fetch_zero_anti]
        · next hcond =>
          rw [keep_result]
          simp only [Node.exec]
          cases fetch with
          | none => rfl
          | some m =>
            cases m with
            | zero => simp at hcond
            | succ m' => exact (joinRows_anti_some_succ p _ _ m').symm
      | inner | left _ | right _ | full _ _ =>
        simp only [facts, Property.read_prod]
        split
        · next hf =>
          rw [keep_result]
          simp only [Node.exec]
          exact (hfit hf).symm
        · rfl
    | _ => rfl

private theorem correlate_schema_eq_join (src : Schemas) (get : Nat → Option Schema)
    (k : JoinKind) (p : Pred) (fetch : Option Nat) (i j : Nat)
    (h : ((Node.correlate k p fetch i j).schema src get).isSome = true) :
    (Node.join k p i j).schema src get = (Node.correlate k p fetch i j).schema src get := by
  cases k with
  | inner | semi | anti | left _ => rfl
  | right _ | full _ _ => simp [Node.schema] at h

private theorem correlate_semi_anti_schema_eq_left (src : Schemas) (get : Nat → Option Schema)
    (k : JoinKind) (hk : k = .semi ∨ k = .anti) (p : Pred) (fetch : Option Nat) (i j : Nat)
    (h : ((Node.correlate k p fetch i j).schema src get).isSome = true) :
    get i = (Node.correlate k p fetch i j).schema src get := by
  rcases hk with rfl | rfl <;> (
    cases hsi : get i with
    | none => simp [Node.schema, hsi] at h
    | some sl =>
      cases hsj : get j with
      | none => simp [Node.schema, hsi, hsj] at h
      | some sr =>
        simp only [Node.schema, JoinKind.output?, hsi, hsj, Option.bind_some, bind, Option.bind] at h ⊢
        by_cases hp : p.validFor (sl ++ sr) = true
        · simp [guard, hp]
        · simp [guard, hp] at h)

theorem correlateDecorrelate_typed : correlateDecorrelateRule.Typed := by
  intro src g n hv hs
  cases n with
  | correlate k p fetch i j =>
    have hv' := hv
    have hs' := hs
    simp only [valid, Bool.and_eq_true, Node.refs, List.all_cons, List.all_nil,
      Bool.and_true, decide_eq_true_eq] at hv'
    rw [tabulate, List.all_cons, Bool.and_eq_true] at hs'
    have hjoin : (Node.join k p i j).schema src (DAG.read (tabulate (Node.schema src) g)) =
        (Node.correlate k p fetch i j).schema src (DAG.read (tabulate (Node.schema src) g)) :=
      correlate_schema_eq_join src _ k p fetch i j hs'.1
    have hkeepJoin : (Replacement.keep (.join k p i j)).Typed src g (.correlate k p fetch i j) := by
      refine ⟨?_, Nat.zero_lt_succ _, ?_, hjoin⟩
      · simp [Replacement.keep, valid, Node.refs, hv'.1.1, hv'.1.2, hv'.2]
      · simp only [Replacement.keep, List.cons_append, List.nil_append, tabulate,
          List.all_cons, Bool.and_eq_true, hjoin]
        exact hs'
    simp only [correlateDecorrelateRule]
    cases k with
    | semi =>
      dsimp only
      have hleft := correlate_semi_anti_schema_eq_left src _ .semi (Or.inl rfl) p fetch i j hs'.1
      split
      · exact ⟨hv'.2, hv'.1.1, hs'.2, hleft⟩
      · split
        · have hfilt : (Node.filter (.const false) i).schema src (DAG.read (tabulate (Node.schema src) g)) =
              (Node.correlate .semi p fetch i j).schema src (DAG.read (tabulate (Node.schema src) g)) := by
            rw [← hleft]
            cases hsi : DAG.read (tabulate (Node.schema src) g) i with
            | none => simp [Node.schema, hsi]
            | some sl => simp [Node.schema, Pred.validFor, guard, hsi]
          refine ⟨?_, Nat.zero_lt_succ _, ?_, hfilt⟩
          · simp [Replacement.keep, valid, Node.refs, hv'.1.1, hv'.2]
          · simp only [Replacement.keep, List.cons_append, List.nil_append, tabulate,
              List.all_cons, Bool.and_eq_true, hfilt]
            exact hs'
        · exact hkeepJoin
    | anti =>
      dsimp only
      have hleft := correlate_semi_anti_schema_eq_left src _ .anti (Or.inr rfl) p fetch i j hs'.1
      split
      · exact ⟨hv'.2, hv'.1.1, hs'.2, hleft⟩
      · exact hkeepJoin
    | inner | left _ | right _ | full _ _ =>
      dsimp only
      split
      · exact hkeepJoin
      · exact Replacement.keep_typed _ _ _ hv hs
  | _ => exact Replacement.keep_typed _ _ _ hv hs

/-- Graph-wide decorrelation pass. -/
def correlateDecorrelate : Pass := correlateDecorrelateRule.toPass "decorrelate"

/-- Targeted per-node decorrelation pass. -/
def correlateDecorrelateAt (id : Nat) : Pass :=
  correlateDecorrelateRule.toPass s!"decorrelate[{id}]" (some id)

theorem correlateDecorrelate_validate (sources : Schemas) (g : Graph) (s : Schema)
    (h : validate sources g = some s) :
    validate sources (correlateDecorrelate.apply g) = some s :=
  correlateDecorrelate_typed.validate_apply "decorrelate" none sources g s h

theorem step_correlateDecorrelate_validate (sources : Schemas) (g : Graph) (s : Schema)
    (h : validate sources g = some s) :
    validate sources (step correlateDecorrelate g) = some s :=
  step_validate _ _ _ _ (correlateDecorrelate_validate _ _ _ h)

theorem correlateDecorrelate_equivalent (g : Graph) :
    Equivalent (correlateDecorrelate.apply g) g :=
  fun db => correlateDecorrelate.sound db g

theorem step_correlateDecorrelate_equivalent (g : Graph) :
    Equivalent (step correlateDecorrelate g) g :=
  fun db => step_sound correlateDecorrelate g db

/-! ## Adversarial Counterexamples to Missing Premises -/

/-- Counterexample: dropping `fetch = some 1` on `correlate .inner` when the right side
    has > 1 matching rows is UNSOUND. -/
theorem correlate_inner_fetch_counterexample :
    joinRows .inner (.const true) [[1]] [[10], [20]] (some 1) ≠
      joinRows .inner (.const true) [[1]] [[10], [20]] none := by
  decide

/-- Counterexample: turning `correlate .semi p (some 0)` into `join .semi p` is UNSOUND
    when the right side is non-empty. -/
theorem correlate_semi_fetch_zero_counterexample :
    joinRows .semi (.const true) [[1]] [[10]] (some 0) ≠
      joinRows .semi (.const true) [[1]] [[10]] none := by
  decide

/-- Counterexample: turning `correlate (.left 1)` into `join .inner` when the right side
    is empty drops unmatched outer rows (the classic LEFT/COUNT decorrelation bug). -/
theorem correlate_left_to_inner_counterexample :
    joinRows (.left 1) (.const true) [[1], [1]] [] none ≠
      joinRows .inner (.const true) [[1], [1]] [] none := by
  decide

/-- Counterexample: duplicate outer rows must remain distinct in `correlate .semi`
    (deduplicating outer bindings changes multiplicity). -/
theorem correlate_duplicate_outer_counterexample :
    joinRows .semi (.eq (.col 0) (.col 1)) [[1], [1]] [[1]] (some 1) ≠
      joinRows .semi (.eq (.col 0) (.col 1)) [[1]] [[1]] (some 1) := by
  decide

end SummonDB.Rules.Decorrelation
