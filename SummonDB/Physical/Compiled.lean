import Std.Data.HashMap
import SummonDB.Semantics.Evaluation

namespace SummonDB.Physical
open DAG

namespace Compiled

def dictionary (xs : List (Cell × Cell)) : Std.HashMap Cell Cell :=
  xs.foldr (fun kv dict => dict.insert kv.1 kv.2) ∅

theorem dictionary_get (xs : List (Cell × Cell)) (key fallback : Cell) :
    (dictionary xs).getD key fallback =
      ((xs.find? fun kv => kv.1 == key).map Prod.snd).getD fallback := by
  haveI : LawfulHashable Cell := ⟨fun _ _ h => by rw [eq_of_beq h]⟩
  unfold dictionary
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.foldr_cons, Std.HashMap.getD_insert, List.find?_cons]
    by_cases h : a.1 = key
    · simp [h, ih]
    · have hb : (a.1 == key) = false := beq_false_of_ne h
      simp [h, ih, hb]

def kernel : Expr → Row → Cell
  | .call (.lookup t cases) a b =>
    let dict := dictionary cases
    let key := kernel a
    let other := kernel b
    fun r =>
      let k := key r
      t.checked (if k = .null then other r else dict.getD k (other r))
  | .call (.field name kind) a _ =>
    let field := kernel a
    fun r => match field r with
      | .record xs =>
        (DataType.scalar kind).checked (((xs.find? fun kv => kv.1 == name).map
          (Cell.scalar ∘ Prod.snd)).getD .null)
      | _ => .null
  | .call op a b =>
    let x := kernel a
    let y := kernel b
    fun r => op.eval (x r) (y r)
  | .lit v => fun _ => v
  | .col c => fun r => r.atCol c
  | .abs x =>
    let get := kernel x
    fun r => (get r).absolute
  | .add a b =>
    let x := kernel a
    let y := kernel b
    fun r => Cell.arith (· + ·) (x r) (y r)
  | .mul a b =>
    let x := kernel a
    let y := kernel b
    fun r => Cell.arith (· * ·) (x r) (y r)

theorem kernel_eq (r : Row) (e : Expr) : kernel e r = e.eval r := by
  induction e with
  | call op a b ha hb =>
    cases op with
    | lookup t xs => simp [kernel, ha, hb, dictionary_get, Expr.eval, Builtin.eval, Builtin.raw, Builtin.result]
    | field name kind =>
      simp only [kernel, ha, Expr.eval, Builtin.eval, Builtin.raw, Builtin.result]
      cases a.eval r <;> simp [DataType.checked]
    | _ => simp [kernel, ha, hb, Expr.eval]
  | _ => simp_all [kernel, Expr.eval]

def projection (es : List Expr) : Row → Row :=
  let fs := es.map kernel
  fun r => fs.map fun f => f r

theorem projection_eq (es : List Expr) : projection es = project es := by
  funext r
  simp [projection, project, List.map_map, Function.comp_def, kernel_eq]

def batch (es : List Expr) (rows : Table) :=
  let emit := projection es
  (rows.toArray.map emit).toList

theorem batch_eq (es : List Expr) (rows : Table) :
    batch es rows = rows.map (project es) := by simp [batch, projection_eq]

def offer (db : DB) (get : Nat → Table) (n : Node) :
    Option {out : Table // out = n.exec db get} :=
  match n with
  | .project es i => some ⟨batch es (get i), batch_eq ..⟩
  | .calc p es i => some ⟨batch es ((get i).filter (test p)), batch_eq ..⟩
  | _ => none
end Compiled
end SummonDB.Physical
