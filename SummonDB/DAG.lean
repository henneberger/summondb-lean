import SummonDB.Cost

namespace SummonDB.DAG

variable [cat : Catalog]

/-- Newest instruction first. Operand zero names the immediately preceding
instruction, one the next older instruction, and so on. -/
inductive Node where
  | window (f : Key cat.windows) (i : Nat)
  | flatMap (f : Key cat.tables) (i : Nat)
  | empty
  | scan (name : String)
  | alias (i : Nat)
  | filter (p : Pred) (i : Nat)
  | project (es : List Expr) (i : Nat)
  | unionAll (i j : Nat)
  | join (p : Pred) (i j : Nat)
  | filterPair (first second : Pred) (i : Nat)
  | filterUnion (p : Pred) (i j : Nat)
  | filterProject (p : Pred) (es : List Expr) (i : Nat)
  deriving Repr, DecidableEq, Hashable

abbrev Graph := List Node

def Node.refs : Node → List Nat
  | .empty | .scan _ => []
  | .filterPair _ _ i | .window _ i | .flatMap _ i | .alias i | .filter _ i | .project _ i | .filterProject _ _ i => [i]
  | .filterUnion _ i j | .unionAll i j | .join _ i j => [i, j]

def valid : Graph → Bool
  | [] => true
  | n :: g => n.refs.all (· < g.length) && valid g

def read {α : Type} [Inhabited α] (xs : List α) (i : Nat) := xs[i]?.getD default

def Node.exec (db : DB) (get : Nat → Table) : Node → Table
  | .empty => []
  | .scan s => db s
  | .window f i => applyWindow f (get i)
  | .flatMap f i => (get i).flatMap f.get.eval
  | .alias i => get i
  | .filter p i => (get i).filter (test p)
  | .project es i => (get i).map (SummonDB.project es)
  | .filterPair p q i => ((get i).filter (test p)).filter (test q)
  | .filterUnion p i j => (get i).filter (test p) ++ (get j).filter (test p)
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

omit cat in
theorem read_cons {α : Type} [Inhabited α] (a : α) (xs : List α) (i : Nat) :
    read (a :: xs) (i+1) = read xs i := rfl

theorem tables_cons (db : DB) (n : Node) (g : Graph) :
    tables db (n :: g) = n.exec db (read (tables db g)) :: tables db g := rfl

instance : Inhabited Estimate := ⟨⟨0,0⟩⟩

/-- Only local work is recorded here. A consumer reads cardinality, never
the cumulative cost of a producer. -/
def Node.localCost (s : Stats) (w : Weights) (get : Nat → Estimate) : Node → Estimate
  | .empty => ⟨0, 0⟩
  | .scan name => ⟨s.rows name, s.rows name * w.scan⟩
  | .window f i => ⟨(get i).rows, (get i).rows * f.get.estimates.work [] * w.scalar⟩
  | .flatMap f i => ⟨f.get.rows (get i).rows, (get i).rows * f.get.estimates.work [] * w.scalar⟩
  | .alias i => ⟨(get i).rows, 0⟩
  | .filter p i => ⟨s.kept p (get i).rows, (get i).rows * p.workAt s * w.scalar⟩
  | .project es i => ⟨(get i).rows, (get i).rows * (w.emitRow + (es.map (Expr.workAt s)).sum * w.scalar)⟩
  | .filterProject p es i =>
    let k := s.kept p (get i).rows
    ⟨k, (get i).rows * p.workAt s * w.scalar + k * (w.emitRow + (es.map (Expr.workAt s)).sum * w.scalar)⟩
  | .filterPair p q i =>
    let k := s.kept p (get i).rows
    ⟨s.kept q k, ((get i).rows * p.workAt s + k * q.workAt s) * w.scalar⟩
  | .filterUnion p i j =>
    let k := s.kept p (get i).rows + s.kept p (get j).rows
    ⟨k, ((get i).rows + (get j).rows) * p.workAt s * w.scalar + k * w.emitRow⟩
  | .unionAll i j =>
    let k := (get i).rows + (get j).rows
    ⟨k, k * w.emitRow⟩
  | .join p i j =>
    let k := (get i).rows * (get j).rows
    ⟨s.kept p k, k * (w.pair + p.workAt s * w.scalar)⟩

def cost (s : Stats) (w : Weights := {}) (g : Graph) :=
  ((tabulate (Node.localCost s w) g).map Estimate.cost).sum

theorem cost_cons (s : Stats) (w : Weights) (n : Node) (g : Graph) :
    cost s w (n :: g) =
    (n.localCost s w (read (tabulate (Node.localCost s w) g))).cost + cost s w g := by
  simp [cost, tabulate]

end SummonDB.DAG
