import Mathlib.Data.List.Dedup
import SummonDB.DAG
import SummonDB.Simplify

namespace SummonDB.DAG

variable [cat : Catalog]

def Node.shift : Node → Node
  | .window f i => .window f (i+1)
  | .flatMap f i => .flatMap f (i+1)
  | .alias i => .alias (i+1)
  | .filter p i => .filter p (i+1)
  | .project es i => .project es (i+1)
  | .filterProject p es i => .filterProject p es (i+1)
  | .join p i j => .join p (i+1) (j+1)
  | .filterPair p q i => .filterPair p q (i+1)
  | .filterUnion p i j => .filterUnion p (i+1) (j+1)
  | .unionAll i j => .unionAll (i+1) (j+1)
  | n => n

theorem shift_exec (db : DB) (n : Node) (a : Table) (xs : List Table) :
    n.shift.exec db (read (a :: xs)) = n.exec db (read xs) := by cases n <;> rfl

/-- Express an older instruction's operands relative to the current position. -/
def prior : Graph → Nat → Node
  | [], _ => .empty
  | n :: _, 0 => n.shift
  | _ :: g, i+1 => (prior g i).shift

theorem prior_exec (db : DB) (g : Graph) (i : Nat) :
    (prior g i).exec db (read (tables db g)) = read (tables db g) i := by
  induction g generalizing i with
  | nil => cases i <;> rfl
  | cons n g ih =>
    cases i with
    | zero => rw [prior, tables_cons, shift_exec]; rfl
    | succ i => rw [prior, tables_cons, shift_exec, ih, read_cons]

structure Local where
  apply : Graph → Node → Node
  sound : ∀ db g n, (apply g n).exec db (read (tables db g)) =
    n.exec db (read (tables db g))

def Local.visit (r : Local) : Graph → Graph
  | [] => []
  | n :: g =>
    let out := r.visit g
    r.apply out n :: out

theorem Local.correct (r : Local) (db : DB) (g : Graph) :
    tables db (r.visit g) = tables db g := by
  induction g with
  | nil => rfl
  | cons n g ih => rw [visit, tables_cons, r.sound, ih, tables_cons]

/-- Replace a repeated instruction by a reference to its stored result. -/
def share : Local where
  apply g n :=
    match (List.range g.length).find? (fun i => prior g i == n) with
    | some i => .alias i
    | none => n
  sound := by
    intro db g n
    split
    · next i h =>
        have he := List.find?_some h
        have e : prior g i = n := eq_of_beq he
        rw [← e, prior_exec]
        rfl
    · rfl

def pushNode (g : Graph) : Node → Node
  | .filter p i =>
    match prior g i with
    | .project es j => .filterProject (p.mapExpr (Expr.substCols es)) es j
    | .filter q j => .filter (.and p q) j
    | .unionAll j k => .filterUnion p j k
    | .join q j k => .join (.and p q) j k
    | _ => .filter p i
  | n => n

def pushDown : Local where
  apply := pushNode
  sound := by
    intro db g n
    unfold pushNode
    split
    · next p i =>
        have h := prior_exec db g i
        have hand (q : Pred) : test (.and p q) = fun r => test p r && test q r := rfl
        split
        · next es j he =>
            have hp : test (p.mapExpr (Expr.substCols es)) = test p ∘ project es :=
              funext fun r => Pred.map_eval _ _ _ (Expr.subst_eval es r) p
            rw [he] at h
            simp only [Node.exec, ← h, List.filter_map, hp]
        · next q j he =>
            rw [he] at h
            simp only [Node.exec, ← h, List.filter_filter, hand]
        · next j k he =>
            rw [he] at h
            simp only [Node.exec, ← h, List.filter_append]
        · next q j k he =>
            rw [he] at h
            simp only [Node.exec, ← h, List.filter_filter, hand]
        · rfl
    · rfl

/-- Reorder this consumer's filters without changing other uses of the producer. -/
def swapFilters : Local where
  apply g n := match n with
    | .filter p i => match prior g i with
      | .filter q j => .filterPair p q j
      | _ => n
    | _ => n
  sound := by
    intro db g n
    split
    · next p i =>
      split
      · next q j he =>
        have h := prior_exec db g i
        rw [he] at h
        simp only [Node.exec, ← h, List.filter_filter, Bool.and_comm]
      · rfl
    · rfl

def trivial : Local where
  apply _ n := match n with
    | .filter (.const true) i => .alias i
    | .filter (.const false) _ => .empty
    | n => n
  sound := by
    intro db g n
    split
    · symm
      apply List.filter_eq_self.mpr
      intros
      rfl
    · simp [Node.exec, test, Pred.eval]
    · rfl

def simplify : Local where
  apply _ n := match n with
    | .filter p i => .filter p.simplify i
    | .project es i => .project (es.map Expr.simplify) i
    | .join p i j => .join p.simplify i j
    | .filterPair p q i => .filterPair p.simplify q.simplify i
    | .filterUnion p i j => .filterUnion p.simplify i j
    | .filterProject p es i => .filterProject p.simplify (es.map Expr.simplify) i
    | n => n
  sound := by
    intro db g n
    have hp (p : Pred) : test p.simplify = test p := funext fun r => Pred.sound r p
    have he (es : List Expr) : project (es.map Expr.simplify) = project es := by
      funext r
      simp [project, List.map_map, Function.comp_def]
    cases n <;> simp [Node.exec, hp, he]

/-- Limit a rewrite to one producer, numbered from the oldest instruction. -/
def Local.atIndex (r : Local) (i : Nat) : Local where
  apply g n := if g.length = i then r.apply g n else n
  sound := by
    intro db g n
    split
    · exact r.sound db g n
    · rfl

theorem exec_congr (db : DB) (n : Node) (a b : Nat → Table)
    (h : ∀ i ∈ n.refs, a i = b i) : n.exec db a = n.exec db b := by
  cases n <;> simp [Node.refs] at h <;> simp_all [Node.exec]

/-- Propagate demand backwards. Empty slots preserve relative offsets. -/
def older (live : List Nat) := live.filterMap fun i => match i with | 0 => none | j+1 => some j

def prune : Graph → List Nat → Graph
  | [], _ => []
  | n :: g, live =>
    let keep := if 0 ∈ live then n else Node.empty
    keep :: prune g (keep.refs ++ older live).dedup

theorem prune_correct (db : DB) (g : Graph) (live : List Nat) (i : Nat) (hi : i ∈ live) :
    read (tables db (prune g live)) i = read (tables db g) i := by
  induction g generalizing live i with
  | nil => rfl
  | cons n g ih =>
    rw [prune]
    cases i with
    | zero =>
      rw [if_pos hi]
      apply exec_congr
      intro j hj
      apply ih
      simp [hj]
    | succ i =>
      rw [tables_cons, tables_cons, read_cons, read_cons]
      apply ih
      rw [List.mem_dedup, List.mem_append]
      exact .inr (List.mem_filterMap.mpr ⟨i+1, hi, rfl⟩)

end SummonDB.DAG
