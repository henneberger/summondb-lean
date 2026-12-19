import SummonDB.Rewrite.Proofs.Cached
import SummonDB.Rules.Join.Reduce

namespace SummonDB.DAG

/-- Predicate matcher for literal `false` and `unknown` conditions. -/
def isEmptyPredicate : Pred → Bool
  | .const false | .unknown => true
  | _ => false

theorem isEmptyPredicate_sound {p : Pred} (h : isEmptyPredicate p = true) (r : Row) :
    test p r = false := by
  cases p with
  | const b =>
    cases b with
    | false => exact test_const_false r
    | true => simp [isEmptyPredicate] at h
  | unknown => exact test_unknown r
  | _ => simp [isEmptyPredicate] at h

/-- Node matcher for filters, calcs, and inner/semi joins whose condition is `false` or `unknown`. -/
def isEmptyNode : Node → Bool
  | .filter p _ => isEmptyPredicate p
  | .calc p _ _ => isEmptyPredicate p
  | .join .inner p _ _ => isEmptyPredicate p
  | .join .semi p _ _ => isEmptyPredicate p
  | _ => false

theorem isEmptyNode_exec (db : DB) (get : Nat → Table) (n : Node)
    (h : isEmptyNode n = true) : n.exec db get = [] := by
  cases n with
  | filter p i =>
    have hp := isEmptyPredicate_sound h
    simp [Node.exec, List.filter_eq_nil_iff, hp]
  | «calc» p es i =>
    have hp := isEmptyPredicate_sound h
    simp [Node.exec, List.filter_eq_nil_iff, hp]
  | join k p i j =>
    cases k with
    | inner => exact joinRows_inner_of_test_false p (isEmptyPredicate_sound h) (get i) (get j)
    | semi => exact joinRows_semi_of_test_false p (isEmptyPredicate_sound h) (get i) (get j)
    | _ => simp [isEmptyNode] at h
  | _ => simp [isEmptyNode] at h

/-- Replace a false/unknown filter, calc, or inner/semi join with empty `.values s []`
    using its actual inferred schema `s`. Untyped nodes fall back unchanged. -/
def emptyWithSchema (schema : Option Schema) (n : Node) : Node :=
  if isEmptyNode n then
    match schema with
    | some s => .values s []
    | none => n
  else n

def typedEmptyNode (sources : Schemas) (g : Graph) (n : Node) : Node :=
  emptyWithSchema (n.schema sources (read (tabulate (Node.schema sources) g))) n

theorem typedEmptyNode_exec (sources : Schemas) (db : DB) (g : Graph) (n : Node) :
    (typedEmptyNode sources g n).exec db (read (tables db g)) =
      n.exec db (read (tables db g)) := by
  unfold typedEmptyNode emptyWithSchema
  split
  · next h =>
    cases hs : n.schema sources (read (tabulate (Node.schema sources) g)) with
    | none => rfl
    | some s =>
      exact (isEmptyNode_exec db (read (tables db g)) n h).symm
  · rfl

theorem typedEmptyNode_schema (sources : Schemas) (g : Graph) (n : Node) :
    (typedEmptyNode sources g n).schema sources (read (tabulate (Node.schema sources) g)) =
      n.schema sources (read (tabulate (Node.schema sources) g)) := by
  unfold typedEmptyNode emptyWithSchema
  split
  · cases hs : n.schema sources (read (tabulate (Node.schema sources) g)) with
    | none => simp [hs]
    | some s => simp [Node.schema]
  · rfl

theorem typedEmptyNode_refs_valid (sources : Schemas) (g : Graph) (n : Node)
    (h : n.refs.all (· < g.length) = true) :
    (typedEmptyNode sources g n).refs.all (· < g.length) = true := by
  unfold typedEmptyNode emptyWithSchema
  split
  · cases n.schema sources (read (tabulate (Node.schema sources) g)) with
    | none => exact h
    | some s => rfl
  · exact h

/-- Local rewrite replacing false/unknown filter, calc, and inner/semi join nodes with
    schema-preserving empty `.values s []` nodes (including shared interior nodes). -/
def typedEmptyLocal (sources : Schemas) : Local where
  apply := typedEmptyNode sources
  sound := typedEmptyNode_exec sources

/-- Schema-preserving pass replacing false/unknown filters, calcs, and inner/semi joins
    with typed empty `.values s []` nodes using `sources`. -/
def typedEmpty (sources : Schemas) : Pass :=
  (typedEmptyLocal sources).toPass "typedEmpty"

/-- Targeted variant replacing only producer `id` (numbered from oldest) when applicable. -/
def typedEmptyAt (sources : Schemas) (id : Nat) : Pass :=
  ((typedEmptyLocal sources).atIndex id).toPass s!"typedEmpty[{id}]"

/-! ## Soundness, Validity, Schema Preservation, and Idempotence of `typedEmpty` -/

theorem typedEmpty_tabulate (sources : Schemas) (g : Graph) :
    tabulate (Node.schema sources) ((typedEmptyLocal sources).visit g) =
      tabulate (Node.schema sources) g :=
  (typedEmptyLocal sources).visit_tabulate sources (typedEmptyNode_schema sources) g

theorem typedEmpty_sound (sources : Schemas) (db : DB) (g : Graph) :
    eval db ((typedEmpty sources).apply g) = eval db g :=
  (typedEmpty sources).sound db g

theorem step_typedEmpty_sound (sources : Schemas) (db : DB) (g : Graph) :
    eval db (step (typedEmpty sources) g) = eval db g :=
  step_sound (typedEmpty sources) g db

theorem typedEmpty_equivalent (sources : Schemas) (g : Graph) :
    Equivalent ((typedEmpty sources).apply g) g :=
  fun db => typedEmpty_sound sources db g

theorem step_typedEmpty_equivalent (sources : Schemas) (g : Graph) :
    Equivalent (step (typedEmpty sources) g) g :=
  fun db => step_typedEmpty_sound sources db g

theorem typedEmpty_multiRoot_equivalent (sources : Schemas) (m : MultiRoot) :
    MultiRoot.Equivalent ((typedEmpty sources).run m) m :=
  fun db => (typedEmpty sources).preserves db m

theorem typedEmpty_multiRoot_step_equivalent (sources : Schemas) (m : MultiRoot) :
    MultiRoot.Equivalent (MultiRoot.step (typedEmpty sources) m) m :=
  fun db => MultiRoot.step_sound (typedEmpty sources) m db

theorem typedEmpty_valid (sources : Schemas) (g : Graph) (h : valid g = true) :
    valid ((typedEmpty sources).apply g) = true :=
  (typedEmptyLocal sources).visit_valid (typedEmptyNode_refs_valid sources) g h

theorem step_typedEmpty_valid (sources : Schemas) (g : Graph) (h : valid g = true) :
    valid (step (typedEmpty sources) g) = true :=
  step_valid (typedEmpty sources) g h

theorem typedEmpty_validate (sources : Schemas) (g : Graph) (s : Schema)
    (h : validate sources g = some s) :
    validate sources ((typedEmpty sources).apply g) = some s :=
  (typedEmptyLocal sources).toPass_validate "typedEmpty" sources
    (typedEmptyNode_schema sources) (typedEmptyNode_refs_valid sources) g s h

theorem step_typedEmpty_validate (sources : Schemas) (g : Graph) (s : Schema)
    (h : validate sources g = some s) :
    validate sources (step (typedEmpty sources) g) = some s :=
  step_validate _ _ _ _ (typedEmpty_validate sources g s h)

theorem typedEmpty_run_validate (sources : Schemas) (m : MultiRoot) (ss : List Schema)
    (h : m.validate sources = some ss) :
    ((typedEmpty sources).run m).validate sources = some ss :=
  (typedEmptyLocal sources).toPass_multiRoot_validate "typedEmpty" sources
    (typedEmptyNode_schema sources) (typedEmptyNode_refs_valid sources) m ss h

theorem typedEmpty_multiRoot_step_validate (sources : Schemas) (m : MultiRoot) (ss : List Schema)
    (h : m.validate sources = some ss) :
    (MultiRoot.step (typedEmpty sources) m).validate sources = some ss :=
  multiRoot_step_validate (typedEmpty sources) sources m ss
    (typedEmpty_run_validate sources m ss h)

theorem typedEmpty_multiRoot_step_sound (sources : Schemas) (m : MultiRoot) (db : DB) :
    (MultiRoot.step (typedEmpty sources) m).eval db = m.eval db :=
  MultiRoot.step_sound (typedEmpty sources) m db

theorem typedEmpty_multiRoot_step_valid (sources : Schemas) (m : MultiRoot) (h : m.valid = true) :
    (MultiRoot.step (typedEmpty sources) m).valid = true :=
  MultiRoot.step_valid (typedEmpty sources) m h

theorem typedEmptyNode_idem (sources : Schemas) (g : Graph) (n : Node) :
    typedEmptyNode sources g (typedEmptyNode sources g n) = typedEmptyNode sources g n := by
  unfold typedEmptyNode emptyWithSchema
  split
  · next h =>
    cases hs : n.schema sources (read (tabulate (Node.schema sources) g)) with
    | none => simp [h, hs]
    | some s => simp [isEmptyNode]
  · next h => simp [h]

theorem typedEmpty_visit_idem (sources : Schemas) (g : Graph) :
    (typedEmptyLocal sources).visit ((typedEmptyLocal sources).visit g) =
      (typedEmptyLocal sources).visit g := by
  induction g with
  | nil => rfl
  | cons n g ih =>
    simp only [Local.visit, ih]
    congr 1
    change typedEmptyNode sources ((typedEmptyLocal sources).visit g)
      (typedEmptyNode sources ((typedEmptyLocal sources).visit g) n) = _
    exact typedEmptyNode_idem sources _ n

theorem typedEmpty_run_idem (sources : Schemas) (m : MultiRoot) :
    (typedEmpty sources).run ((typedEmpty sources).run m) = (typedEmpty sources).run m := by
  cases m
  simp only [typedEmpty, Local.toPass, typedEmpty_visit_idem]

/-! ## Targeted `typedEmptyAt` Schema-Preservation Theorems -/

private theorem typedEmptyAt_schema (sources : Schemas) (id : Nat) (g : Graph) (n : Node) :
    (((typedEmptyLocal sources).atIndex id).apply g n).schema sources
      (read (tabulate (Node.schema sources) g)) =
      n.schema sources (read (tabulate (Node.schema sources) g)) := by
  unfold Local.atIndex
  dsimp only
  split
  · exact typedEmptyNode_schema sources g n
  · rfl

private theorem typedEmptyAt_refs_valid (sources : Schemas) (id : Nat) (g : Graph) (n : Node)
    (h : n.refs.all (· < g.length) = true) :
    (((typedEmptyLocal sources).atIndex id).apply g n).refs.all (· < g.length) = true := by
  unfold Local.atIndex
  dsimp only
  split
  · exact typedEmptyNode_refs_valid sources g n h
  · exact h

theorem typedEmptyAt_validate (sources : Schemas) (id : Nat) (g : Graph) (s : Schema)
    (h : validate sources g = some s) :
    validate sources ((typedEmptyAt sources id).apply g) = some s :=
  ((typedEmptyLocal sources).atIndex id).toPass_validate s!"typedEmpty[{id}]" sources
    (typedEmptyAt_schema sources id) (typedEmptyAt_refs_valid sources id) g s h

theorem step_typedEmptyAt_validate (sources : Schemas) (id : Nat) (g : Graph) (s : Schema)
    (h : validate sources g = some s) :
    validate sources (step (typedEmptyAt sources id) g) = some s :=
  step_validate _ _ _ _ (typedEmptyAt_validate sources id g s h)

theorem typedEmptyAt_run_validate (sources : Schemas) (id : Nat) (m : MultiRoot)
    (ss : List Schema) (h : m.validate sources = some ss) :
    ((typedEmptyAt sources id).run m).validate sources = some ss :=
  ((typedEmptyLocal sources).atIndex id).toPass_multiRoot_validate s!"typedEmpty[{id}]" sources
    (typedEmptyAt_schema sources id) (typedEmptyAt_refs_valid sources id) m ss h

theorem typedEmptyAt_multiRoot_step_validate (sources : Schemas) (id : Nat) (m : MultiRoot)
    (ss : List Schema) (h : m.validate sources = some ss) :
    (MultiRoot.step (typedEmptyAt sources id) m).validate sources = some ss :=
  multiRoot_step_validate (typedEmptyAt sources id) sources m ss
    (typedEmptyAt_run_validate sources id m ss h)

def typedEmptyAlternatives {s : Schemas} (p : CertifiedPlan s) : List (Alternative p) :=
  let out := p.mapSchemas emptyWithSchema
  (Alternative.propose p out
    (p.mapSchemas_correct emptyWithSchema (typedEmptyLocal s) (fun _ _ => rfl)
      (typedEmptyNode_schema s))).toList

end SummonDB.DAG
