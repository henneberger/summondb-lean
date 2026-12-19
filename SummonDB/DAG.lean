import SummonDB.Cost

namespace SummonDB.DAG

/-- Newest instruction first. Operand zero names the immediately preceding
instruction, one the next older instruction, and so on. -/
inductive Node where
  | empty
  | scan (name : String)
  | alias (i : Nat)
  | filter (p : Pred) (i : Nat)
  | project (es : List Expr) (i : Nat)
  | unionAll (i j : Nat)
  | join (p : Pred) (i j : Nat)
  | filterProject (p : Pred) (es : List Expr) (i : Nat)
  deriving Repr, DecidableEq, Hashable

abbrev Graph := List Node

def Node.refs : Node → List Nat
  | .empty | .scan _ => []
  | .alias i | .filter _ i | .project _ i | .filterProject _ _ i => [i]
  | .unionAll i j | .join _ i j => [i, j]

def valid : Graph → Bool
  | [] => true
  | n :: g => n.refs.all (· < g.length) && valid g

def read {α : Type} [Inhabited α] (xs : List α) (i : Nat) := xs[i]?.getD default

def Node.exec (db : DB) (get : Nat → Table) : Node → Table
  | .empty => []
  | .scan s => db s
  | .alias i => get i
  | .filter p i => (get i).filter (test p)
  | .project es i => (get i).map (SummonDB.project es)
  | .unionAll i j => get i ++ get j
  | .join p i j => ((get i).flatMap fun a => (get j).map (a ++ ·)).filter (test p)
  | .filterProject p es i => ((get i).filter (test p)).map (SummonDB.project es)

/-- Materialize each instruction once. Consumers look up the stored result. -/
def tabulate {α : Type} [Inhabited α] (step : (Nat → α) → Node → α) : Graph → List α
  | [] => []
  | n :: g =>
    let cache := tabulate step g
    step (read cache) n :: cache

def tables (db : DB) := tabulate (Node.exec db)
def eval (db : DB) (g : Graph) := read (tables db g) 0

instance : Inhabited Plan := ⟨.empty⟩

def Node.expand (get : Nat → Plan) : Node → Plan
  | .empty => .empty
  | .scan s => .scan s
  | .alias i => get i
  | .filter p i => .filter p (get i)
  | .project es i => .project es (get i)
  | .unionAll i j => .unionAll (get i) (get j)
  | .join p i j => .join p (get i) (get j)
  | .filterProject p es i => .project es (.filter p (get i))

/-- Reference semantics only. Optimization and execution never expand the DAG. -/
def expand (g : Graph) := read (tabulate Node.expand g) 0

theorem read_cons {α : Type} [Inhabited α] (a : α) (xs : List α) (i : Nat) :
    read (a :: xs) (i+1) = read xs i := rfl

theorem tables_cons (db : DB) (n : Node) (g : Graph) :
    tables db (n :: g) = n.exec db (read (tables db g)) :: tables db g := rfl

theorem expand_correct (db : DB) (g : Graph) : (expand g).eval db = eval db g := by
  suffices ∀ i, (read (tabulate Node.expand g) i).eval db = read (tables db g) i from this 0
  induction g with
  | nil => intro i; cases i <;> rfl
  | cons n g ih =>
    intro i
    cases i with
    | succ i => exact ih i
    | zero =>
      change (n.expand (read (tabulate Node.expand g))).eval db = n.exec db (read (tables db g))
      cases n <;> simp [Node.expand, Plan.eval, Node.exec, ih]

instance : Inhabited Estimate := ⟨⟨0,0⟩⟩

/-- Only local work is recorded here. A consumer reads cardinality, never
the cumulative cost of a producer. -/
def Node.localCost (s : Stats) (w : Weights) (get : Nat → Estimate) : Node → Estimate
  | .empty => ⟨0, 0⟩
  | .scan name => ⟨s.rows name, s.rows name * w.scan⟩
  | .alias i => ⟨(get i).rows, 0⟩
  | .filter p i => ⟨s.kept p (get i).rows, (get i).rows * p.work * w.scalar⟩
  | .project es i => ⟨(get i).rows, (get i).rows * (w.emitRow + (es.map Expr.work).sum * w.scalar)⟩
  | .filterProject p es i =>
    let k := s.kept p (get i).rows
    ⟨k, (get i).rows * p.work * w.scalar + k * (w.emitRow + (es.map Expr.work).sum * w.scalar)⟩
  | .unionAll i j =>
    let k := (get i).rows + (get j).rows
    ⟨k, k * w.emitRow⟩
  | .join p i j =>
    let k := (get i).rows * (get j).rows
    ⟨s.kept p k, k * (w.pair + p.work * w.scalar)⟩

def cost (s : Stats) (w : Weights := {}) (g : Graph) :=
  ((tabulate (Node.localCost s w) g).map Estimate.cost).sum

theorem cost_cons (s : Stats) (w : Weights) (n : Node) (g : Graph) :
    cost s w (n :: g) =
    (n.localCost s w (read (tabulate (Node.localCost s w) g))).cost + cost s w g := by
  simp [cost, tabulate]

end SummonDB.DAG
