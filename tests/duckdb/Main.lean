import SummonDB.Optimizer.Pipeline.Optimize
import SummonDB.DAG.Compaction.Dense

open SummonDB

namespace DuckDBTest

/-- Only export a representation that decodes to the optimizer's selected reachable DAG.
    The certificate applies to every optimizer, request, rule set and ordered set of roots. -/
def checkedExport {α : Type} {o : Optimizer} {q : OptimizationRequest}
    (r : OptimizationResult o q) (encode : DAG.MultiRoot → Option α) (decode : α → DAG.MultiRoot) :
    Option {x : α // (decode x).Equivalent q.plan ∧
      (decode x).validate q.sources = q.plan.validate q.sources} := do
  let selected := r.plan.compact
  let x ← encode selected
  if he : decode x = selected then
    if ht : (decode x).validate q.sources = r.plan.validate q.sources then
      return ⟨x, fun db => by
        rw [he]
        exact (r.plan.compact_equivalent db).trans (r.sound db), ht.trans r.typed⟩
    else none
  else none

private def optimizer : Optimizer :=
  { stats := {rows := fun _ => 100, selectivity := fun _ => 1000} }

private def projection (refs : List Nat) : DAG.Node := .project (refs.map Expr.col) 0

private def decode (refs : List Nat) : DAG.MultiRoot :=
  ⟨[projection refs, .scan "input"], [0]⟩

private def encode (m : DAG.MultiRoot) : Option (List Nat) := do
  let .project es _ :: _ := m.graph | none
  es.mapM fun | .col i => some i | _ => none

-- The input below the projection stack is opaque. Keep its bound output schema.
def optimizeWith (disabled : List String) (types : List Nat) (layers : List (List Nat)) :
    Option (List Nat) := do
  let schema ← types.mapM fun
    | 0 => some DataType.number
    | 1 => some (DataType.scalar .text)
    | _ => none
  let q : OptimizationRequest := {
    plan := ⟨layers.map projection ++ [.scan "input"], [0]⟩
    disabled := disabled
    sources := fun _ => some schema
    strategy := .hep 1 }
  let r ← optimizer.optimize q
  return (← checkedExport r encode decode).val

#guard optimizeWith [] [0, 1] [[0, 1, 0], [1, 0]] == some [1, 0, 1]
#guard optimizeWith [] [0] [[1], [0]] == none
-- A valid outer projection by itself would have the right schema but the wrong values.
-- Without composition the selected plan still contains both layers, so export must fail.
#guard optimizeWith ["proj.compose"] [0, 0] [[0, 1], [1, 0]] == none

def elide (width : Nat) (refs : List Nat) : Bool :=
  let identity : Option { _witness : Unit // ∀ rows : Table, (∀ r ∈ rows, r.length = width) →
      rows.map (project (refs.map Expr.col)) = rows } :=
    if h : refs = List.range width then
      some ⟨(), fun _ hw => h.symm ▸ ProjectionLaws.project_id_of_width hw⟩
    else none
  identity.isSome

end DuckDBTest

@[extern "l_runDuckDB"]
opaque runDuckDB (rewrite : List Nat → List (List Nat) → Option (List Nat))
    (elide : Nat → List Nat → Bool) : IO Unit

def main : IO Unit := runDuckDB (DuckDBTest.optimizeWith []) DuckDBTest.elide
