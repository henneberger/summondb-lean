import SummonDB.Metadata.Schema.Inference

namespace SummonDB
namespace DAG

@[simp] def checkedSchemasFrom (g : Graph) (schemas : List (Option Schema)) :
    Option (List (Option Schema)) := do
  guard (valid g)
  guard (schemas.all Option.isSome)
  return schemas

def checkedSchemas (sources : Schemas) (g : Graph) : Option (List (Option Schema)) :=
  checkedSchemasFrom g (tabulate (Node.schema sources) g)

def validate (sources : Schemas) (g : Graph) : Option Schema := do
  read (← checkedSchemas sources g) 0

theorem validate_valid (s : Schemas) (g : Graph) (t : Schema) (h : validate s g = some t) :
    valid g := by
  cases hv : valid g
  · unfold validate checkedSchemas checkedSchemasFrom at h
    rw [hv] at h
    contradiction
  · rfl

namespace MultiRoot

def validate (sources : Schemas) (m : MultiRoot) : Option (List Schema) := do
  let schemas ← checkedSchemas sources m.graph
  m.roots.mapM (read schemas)

theorem validate_valid {sources : Schemas} {m : MultiRoot} {ss : List Schema}
    (h : m.validate sources = some ss) : m.valid := by
  unfold validate checkedSchemas checkedSchemasFrom at h
  cases hv : DAG.valid m.graph <;> cases hs : (tabulate (Node.schema sources) m.graph).all Option.isSome <;>
    simp [hv, hs, guard, failure, -List.all_eq_true] at h
  simp only [valid, hv, Bool.true_and, List.all_eq_true, decide_eq_true_eq]
  intro i hi
  generalize he : tabulate (Node.schema sources) m.graph = ts at h
  have hm : ∀ rs : List Nat, ∀ ys, rs.mapM (read ts) = some ys → i ∈ rs → i < ts.length := by
    intro rs
    induction rs with
    | nil => simp
    | cons j rs ih =>
      intro ys hy hi
      cases hj : read ts j with
      | none => simp [List.mapM_cons, hj] at hy
      | some a =>
        rcases List.mem_cons.mp hi with rfl | hi
        · by_contra! hbad
          simp [read, List.getElem?_eq_none hbad] at hj
        · cases ht : rs.mapM (read ts) with
          | none => simp [List.mapM_cons, hj, ht] at hy
          | some b => exact ih _ ht hi
  have ht := hm m.roots ss h hi
  rw [← he, tabulate_length] at ht
  exact ht

end MultiRoot
end DAG
end SummonDB
