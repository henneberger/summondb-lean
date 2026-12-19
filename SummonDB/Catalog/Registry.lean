import SummonDB.Aggregate
import SummonDB.Catalog.Rewrite

namespace SummonDB

/-- Separate overload sets enforce arity and argument/result types. -/
inductive Entry where
  | unary (f : Unary)
  | binary (f : Binary)
  | predicate (f : FunctionDef Int Bool)
  | comparison (f : FunctionDef (Int × Int) Bool)
  | logic (f : FunctionDef (Bool × Bool) Bool)
  | boolean (f : FunctionDef Bool Bool)
  | aggregate (f : AggregateDef)
  | window (f : Window)
  | table (f : TableFunction)

def Catalog.register (c : Catalog) (name : String) : Entry → Catalog
  | .unary f => { c with unary := c.unary ++ [⟨name,f⟩] }
  | .binary f => { c with binary := c.binary ++ [⟨name,f⟩] }
  | .predicate f => { c with predicates := c.predicates ++ [⟨name,f⟩] }
  | .comparison f => { c with comparisons := c.comparisons ++ [⟨name,f⟩] }
  | .logic f => { c with logic := c.logic ++ [⟨name,f⟩] }
  | .boolean f => { c with boolean := c.boolean ++ [⟨name,f⟩] }
  | .aggregate f => { c with aggregates := c.aggregates ++ [⟨name,f⟩] }
  | .window f => { c with windows := c.windows ++ [⟨name,f⟩] }
  | .table f => { c with tables := c.tables ++ [⟨name,f⟩] }

/-- Static lookup for rules. Missing or ambiguous names fail at elaboration. -/
def Key.named {α : Type u} (xs : List (Named α)) (name : String)
    (h : (resolve xs name).toOption.isSome := by decide) : Key xs :=
  (resolve xs name).toOption.get h

variable [cat : Catalog]

def Expr.invoke (name : String) (x : Expr) : Except String Expr :=
  do return .call (← resolve cat.unary name) x

def Expr.invoke₂ (name : String) (x y : Expr) : Except String Expr :=
  do return .call₂ (← resolve cat.binary name) x y

def Pred.invoke (name : String) (x : Expr) : Except String Pred :=
  do return .call (← resolve cat.predicates name) x

def Pred.invoke₂ (name : String) (x y : Expr) : Except String Pred :=
  do return .compare (← resolve cat.comparisons name) x y

def Pred.connect (name : String) (x y : Pred) : Except String Pred :=
  do return .logic (← resolve cat.logic name) x y

def Pred.modify (name : String) (x : Pred) : Except String Pred :=
  do return .boolean (← resolve cat.boolean name) x

def Aggregate.invoke (name : String) (x : Expr) : Except String Aggregate :=
  do return .call (← resolve cat.aggregates name) x

def DAG.withWindow (name : String) (t : DAG.Graph) : Except String DAG.Graph :=
  do return .window (← resolve cat.windows name) 0 :: t

def DAG.expandRows (name : String) (t : DAG.Graph) : Except String DAG.Graph :=
  do return .flatMap (← resolve cat.tables name) 0 :: t

theorem Aggregate.call_spec (f : Key cat.aggregates) (e : Expr) (xs : Table) :
    (Aggregate.call f e).eval xs = f.get.spec (xs.map fun r => e.eval r) :=
  f.get.sound _

def Aggregate.partition (a : Aggregate) (xs ys : Table) : Option ℚ :=
  match a with
  | .call f e => f.get.partition (xs.map fun r => e.eval r) (ys.map fun r => e.eval r)
  | a => a.eval (xs ++ ys)

theorem Aggregate.partition_sound (a : Aggregate) (xs ys : Table) :
    a.partition xs ys = a.eval (xs ++ ys) := by
  cases a with
  | call f e => rw [partition, AggregateDef.partition_sound, call_spec, List.map_append]
  | _ => rfl

def Aggregate.work (s : Stats) : Aggregate → Nat
  | .call f e => e.workAt s + f.get.estimates.work [e.stats s]
  | .count => 1
  | .avg e | .sum e => e.workAt s + 1

def Optimizer.graphAggregateCost (o : Optimizer) (fs : List Aggregate) (g : DAG.Graph) :=
  let es := DAG.tabulate (DAG.Node.localCost o.stats o.weights) g
  (es.map Estimate.cost).sum +
    (DAG.read es 0).rows * (fs.map (Aggregate.work o.stats)).sum * o.weights.scalar

/-- Read both partitions from the same cache, including shared producers. -/
def DAG.aggregate (fs : List Aggregate) (g : DAG.Graph) (db : DB) :=
  match g with
  | .unionAll i j :: rest =>
    let cache := DAG.tables db rest
    fs.map fun (f : Aggregate) => f.partition (DAG.read cache i) (DAG.read cache j)
  | _ => fs.map (Aggregate.eval (DAG.eval db g))

theorem DAG.aggregate_sound (fs : List Aggregate) (g : DAG.Graph) (db : DB) :
    DAG.aggregate fs g db = fs.map (Aggregate.eval (DAG.eval db g)) := by
  unfold DAG.aggregate
  split
  · simp only [Aggregate.partition_sound]; rfl
  · rfl

def Optimizer.graphAggregate (o : Optimizer) (fs : List Aggregate) (g : DAG.Graph)
    (db : DB) (width : Option Nat := none) :=
  let out := DAG.optimize (o.graphAggregateCost fs) g o.passes width
  DAG.aggregate fs out db

theorem Optimizer.graphAggregate_sound (o : Optimizer) (fs : List Aggregate)
    (g : DAG.Graph) (db : DB) (w : Option Nat) :
    o.graphAggregate fs g db w = fs.map (Aggregate.eval (DAG.eval db g)) := by
  simp only [graphAggregate, DAG.aggregate_sound, DAG.optimize_sound]

end SummonDB
