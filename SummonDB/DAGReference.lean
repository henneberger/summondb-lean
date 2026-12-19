import SummonDB.DAG

/- Independent reference semantics used only to verify DAG execution. -/
namespace SummonDB.DAG.Reference
variable [cat : Catalog]

inductive Term where
  | window (f : Key cat.windows) (input : Term)
  | flatMap (f : Key cat.tables) (input : Term)
  | scan (name : String)
  | empty
  | filter (p : Pred) (input : Term)
  | project (es : List Expr) (input : Term)
  | unionAll (l r : Term)
  | join (onPred : Pred) (l r : Term)
  deriving Repr, DecidableEq, Hashable

def Term.eval (db : DB) : Term → Table
  | .window f t => applyWindow f (t.eval db)
  | .flatMap f t => (t.eval db).flatMap f.get.eval
  | .scan name => db name
  | .empty => []
  | .filter p t => (t.eval db).filter (test p)
  | .project es t => (t.eval db).map (SummonDB.project es)
  | .unionAll l r => l.eval db ++ r.eval db
  | .join p l r =>
    ((l.eval db).flatMap fun a => (r.eval db).map (a ++ ·)).filter (test p)

instance : Inhabited Term := ⟨.empty⟩

def toTerm (get : Nat → Term) : Node → Term
  | .empty => .empty
  | .scan s => .scan s
  | .window f i => .window f (get i)
  | .flatMap f i => .flatMap f (get i)
  | .alias i => get i
  | .filter p i => .filter p (get i)
  | .project es i => .project es (get i)
  | .filterPair p q i => .filter q (.filter p (get i))
  | .filterUnion p i j => .unionAll (.filter p (get i)) (.filter p (get j))
  | .unionAll i j => .unionAll (get i) (get j)
  | .join p i j => .join p (get i) (get j)
  | .filterProject p es i => .project es (.filter p (get i))

/-- Reference semantics only. Optimization and execution never expand the DAG. -/
def expand (g : Graph) := read (tabulate toTerm g) 0

theorem expand_correct (db : DB) (g : Graph) : (expand g).eval db = eval db g := by
  suffices ∀ i, (read (tabulate toTerm g) i).eval db = read (tables db g) i from this 0
  induction g with
  | nil => intro i; cases i <;> rfl
  | cons n g ih =>
    intro i
    cases i with
    | succ i => exact ih i
    | zero =>
      change (toTerm (read (tabulate toTerm g)) n).eval db = n.exec db (read (tables db g))
      cases n <;> simp [toTerm, Term.eval, Node.exec, ih]

end SummonDB.DAG.Reference
