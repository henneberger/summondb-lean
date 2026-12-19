import SummonDB

namespace SummonDB.CatalogExamples

def twice : Unary where
  eval x := x + x
  injective := some ⟨by intro a b h; dsimp at h; omega⟩
  monotone := some ⟨by intro a b h; omega⟩
  estimates := {
    cpu := fun _ => 7
    memory := fun _ => 1
    output := fun args => { lower := args.head?.bind fun s => s.lower.map (2 * ·) }
  }

def positive : FunctionDef Int Bool where
  eval x := decide (x > 0)
  estimates := { selectivity := fun _ => some 2500 }

def lastValue : AggregateDef where
  State := Option Int
  init := none
  update _ x := some x
  finish := Option.map Int.cast
  spec xs := xs.getLast?.map Int.cast
  sound := by
    intro xs
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      cases xs with
      | nil => rfl
      | cons b xs => rw [List.getLast?_cons_cons]; exact ih

def extras := Catalog.empty
  |>.register "twice" (.unary twice)
  |>.register "positive" (.predicate positive)
  |>.register "last" (.aggregate lastValue)
  |>.register "repeat_row" (.table { eval := fun r => [r,r], rows := (2 * ·) })

local instance custom : Catalog := Standard.catalog.combine extras

-- Surface construction uses checked lookup, even for the built-ins.
def query : Except String DAG.Graph := do
  let x ← Expr.invoke "twice" (.col 0)
  let p ← Pred.invoke "positive" (.col 0)
  return [.project [x] 0, .filter p 0, .scan "numbers"]

-- A static identifier lets the proof reduce this entry's definition.
def twiceKey : Key custom.unary := Key.named custom.unary "twice"

def inlineTwice : Rewrite where
  name := "inline twice"
  expr e := match e with
    | .call f x => if f = twiceKey then .add x x else e
    | _ => e
  expr_sound := by
    intro r e
    split
    · split
      · next h => subst_vars; rfl
      · rfl
    · rfl

def opt : Optimizer := { stats := { rows := fun _ => 4 }, rules := [inlineTwice] }
def db : DB := fun _ => [[-1],[2],[3],[0]]
def x : Expr := .call twiceKey (.col 0)
def p : Pred := .call (Key.named custom.predicates "positive") (.col 0)
def g : DAG.Graph := [.project [x] 0, .filter p 0, .scan "numbers"]
def cheaperExpr : Expr := .add (.col 0) (.col 0)

#guard query.toOption == some g
#guard DAG.eval db g == [[4],[6]]
#guard DAG.valid (opt.graph g)
#guard DAG.eval db (opt.graph g (some 2)) == [[4],[6]]
#guard opt.graph g == [.project [cheaperExpr] 0, .filter p 0, .scan "numbers"]
#guard DAG.eval db (opt.graph g (some 1)) == DAG.eval db g
#guard (DAG.read (DAG.tabulate (DAG.Node.localCost opt.stats {}) g) 0).rows == 1
#guard x.work == 9
#guard (Expr.invoke "missing" x).toOption.isNone
#guard (Expr.invoke "add" x).toOption.isNone
#guard (resolve (extras.combine extras).unary "twice").toOption.isNone
#guard (do
  let a ← Expr.invoke "abs" x
  let b ← Expr.invoke "abs" a
  return b.simplify == a : Except String Bool).toOption == some true
#guard (Expr.invoke₂ "mul" x (.lit 1)).toOption.map Expr.simplify == some x
#guard (Pred.invoke₂ "gt" (.lit 4) (.lit 2)).toOption.map Pred.simplify == some (.const true)
#guard (DAG.withWindow "row_number" g).toOption.map (DAG.eval db) == some [[4,1],[6,2]]
#guard (DAG.expandRows "repeat_row" g).toOption.map (DAG.eval db) == some [[4],[4],[6],[6]]

def results : Except String (List (Option ℚ)) := do
  let fs ← ["count","sum","avg","last"].mapM fun n => Aggregate.invoke n (.col 0)
  return opt.graphAggregate fs (.unionAll 0 0 :: g) db

#guard results.toOption == some [some 4, some 20, some 5, some 6]
#guard Standard.avg.partition [] [] == none
#guard Standard.avg.partition [1,2] [4] == some (7/3)
#guard lastValue.partition [1,2] [] == some 2

#guard Rewrite.algebra.visit (.eq x x) == .eq (.col 0) (.col 0)
#guard Rewrite.algebra.visit (.gt x x) == .gt (.col 0) (.col 0)
#guard (Expr.invoke₂ "mul" x (.lit 0)).toOption.map Rewrite.algebra.walk == some (.lit 0)
#guard (x.stats {opt.stats with columns := fun _ => {lower := some 2}}).lower == some 4
#guard (do
  let a ← Aggregate.invoke "last" (.col 0)
  return opt.graphAggregate [a] g db : Except String (List (Option ℚ))).toOption == some [some 6]
#guard DAG.eval db [.window (Key.named custom.windows "row_number") 0,
  .flatMap (Key.named custom.tables "repeat_row") 0,
  .scan "x"] |> List.length |> (· == 8)

end SummonDB.CatalogExamples
