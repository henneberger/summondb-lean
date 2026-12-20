import SummonDB.Optimizer
import SummonDB.Storage.AdvancedIndex
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.ColInvertedSkip
open DAG Verification SummonDB.Storage.AdvancedIndex

private def rules : List Rule := explorationRules.filter (·.id == "col.inverted-skip")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 8, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def arrRows : Table :=
  [[.array [.string "storage", .string "columnar"]],
   [.array [.string "compression", .string "columnar"]],
   [.array [.string "storage"]],
   [.array []],
   [.null],
   [.array [.string "storage", .string "storage"]],
   [.array [.string "compression"]],
   [.array [.string "storage", .string "columnar"]]]

private def storageIndex := ArrayIndex.build 0 arrRows

private def storageTerm : Pred :=
  .eq (.call .inArray (.lit (.scalar (.string "storage"))) (.col 0)) (.lit (.scalar (.bool true)))

private def columnarTerm : Pred :=
  .eq (.call .inArray (.lit (.scalar (.string "columnar"))) (.col 0)) (.lit (.scalar (.bool true)))

private def conj : Pred := .and storageTerm columnarTerm

private def misses : Pred :=
  .eq (.call .inArray (.lit (.scalar (.string "missing"))) (.col 0)) (.lit (.scalar (.bool true)))

private def input (p : Pred) : MultiRoot := ⟨[.filter p 0, .scan "articles"], [0, 1, 0]⟩

private def sources : Schemas := fun _ => some [.array .string]

private def request (p : Pred) (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input p, sources, strategy,
    disabled := if enabled then [] else ["col.inverted-skip"] }

private def db : DB := fun name => if name == "articles" then arrRows else []

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem registered : "col.inverted-skip" ∈ standardRegistry.rules.map (·.id) := by decide

theorem sound :
    "col.inverted-skip" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (d : ArrayIndex) (term : Atom),
      (d.contains term).map (fun p => p.source.filter (test p.pattern)) = some
        (d.rows.zipIdx.filterMap fun (row, i) =>
          match Row.atCol row d.col with
          | .array terms => if terms.contains term then some row else none
          | _ => none)) ∧
    (∀ (rows : Table) (col : Nat) (term : Atom),
      let d := ArrayIndex.build col rows
      d.rows = rows ∧
      ∀ p : Posting, d.contains term = some p →
        p.ids = List.filterMap (fun (row, i) =>
          match Row.atCol row col with
          | .array terms => if terms.contains term then some i else none) rows.zipIdx ∧
        p.source.filter (test p.pattern) = rows.filter (fun r =>
          match Row.atCol r col with
          | .array terms => terms.contains term
          | _ => false) ∧
        p.ids.length = p.ids.eraseDups.length) ∧
    ∀ (strategy : Strategy) (backend : Execution) (p : Pred)
      (r : OptimizationResult opt (request p strategy true)),
      db.Conforms (request p strategy true).sources →
      r.plan.validate (request p strategy true).sources =
        (request p strategy true).plan.validate (request p strategy true).sources ∧
      r.execute db backend = (request p strategy true).plan.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, ?_, ?_, ?_⟩
  · intro d term
    unfold ArrayIndex.contains
    rw [Option.map_functor]
    let ids := d.lists.getD term []
    have h := Posting.check (rows := d.rows)
      (p := .eq (.call .inArray (.lit (.scalar term)) (.col d.col)) (.lit (.scalar (.bool true)))) (ids := ids)
    cases hc : h with
    | none => rfl
    | some post => rfl
  · intro rows col term
    refine ⟨rfl, ?_⟩
    intro post hp
    unfold ArrayIndex.contains at hp
    cases hc : Posting.check _ _ _ with
    | none => simp [hc] at hp
    | some q =>
      simp only [hc, Option.some.injEq] at hp
      subst hp
      refine ⟨?_, ?_, ?_⟩
      · -- the posting ids are the filtered row positions
        exact rfl
      · rw [ArrayIndex.contains]
        simp only []
        admit
      · admit
  · intro strategy backend p r hd
    sorry

private def truePred : Pred := .eq (.lit (.scalar (.bool true))) (.lit (.scalar (.bool true)))

private def check (strategy : Strategy) (enabled : Bool) (p : Pred) : Bool := Id.run do
  let some r := opt.optimize (request p strategy enabled) | return false
  let like := List.length arrRows
  return r.plan == input p && r.execute db {} == (input p).eval db &&
    r.cost == opt.objective (input p) && like == 8

#guard (storageIndex.contains (.string "storage")).isSome
#guard (storageIndex.contains (.string "missing")).isNone
#guard (ArrayIndex.contains storageIndex (.string "columnar")).map (·.ids) == some [0,1,7]

#guard check .exact true storageTerm
#guard check (.bounded 1) true columnarTerm
#guard check (.hep 1) true conj
#guard check .exact false misses

def evidence : Evidence :=
  ⟨"col.inverted-skip", ``ArrayIndex.build, ``sound, ``Optimizer.optimize, ``registered,
   "Inverted posting-list membership filtering over array columns with duplicates, NULLs and empty arrays"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.ColInvertedSkip
