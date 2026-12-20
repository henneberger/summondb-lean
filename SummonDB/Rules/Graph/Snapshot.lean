import SummonDB.Metadata.Properties
import SummonDB.DAG.Inputs
import SummonDB.Rewrite.Expansion

namespace SummonDB.Rules.Graph.Snapshot
open SummonDB.DAG

/-! Certification for small, closed graph fragments. A proposal supplies an
independent implementation or a replacement plan. The checker compares its
entire ordered output with the original fragment, including duplicate and NULL
rows. Neither an absent fact nor a database scan is interpreted as an empty table.
The budgets bound planner work, independently of the soundness argument. -/

private def supported : Node → Bool
  | .values .. | .project .. | .filter .. | .calc .. | .join .. | .union ..
  | .sort .. | .aggregate .. | .repeatUnion .. | .correlate .. | .uncollect .. => true
  | _ => false

private def affordable (get : Nat → Table) : Node → Bool
  | .values _ xs => xs.length ≤ 256
  | .join _ _ i j | .correlate _ _ _ i j => (get i).length * (get j).length ≤ 8192
  | .repeatUnion s i j =>
    s.limit ≤ 8 && (get i).length * ((get j).length + 1) ^ s.limit ≤ 8192
  | .aggregate _ i | .sort _ _ _ i => (get i).length ≤ 512
  | .uncollect c _ i =>
    match get i with
    | [row] =>
      match row.atCol c with
      | .array xs => xs.length ≤ 256
      | _ => false
    | _ => false
  | _ => true

private def derive (facts : Nat → Option Table) (n : Node) : Option Table :=
  let get := fun i => (facts i).getD []
  if supported n && n.refs.all (fun i => (facts i).isSome) && affordable get n then
    let rows := n.exec (fun _ => []) get
    if rows.length ≤ 1024 then some rows else none
  else none

private theorem independent (db : DB) (n : Node) (get : Nat → Table) (h : supported n) :
    n.exec (fun _ => []) get = n.exec db get := by
  cases n <;> first | rfl | cases h

private def exactRows : Property (Option Table) where
  derive := derive
  holds fact rows := ∀ xs, fact = some xs → rows = xs
  empty := by intro _ h; cases h
  sound := by
    intro db _ facts tables h n xs hx
    simp only [derive] at hx
    split at hx
    · next he =>
      simp only [Bool.and_eq_true] at he
      split at hx
      · have eq := Option.some.inj hx
        rw [← eq, independent db n _ he.1.1]
        apply exec_congr
        intro i hi
        have hs := List.all_eq_true.mp he.1.2 i hi
        cases hf : facts i with
        | none => simp [hf] at hs
        | some rows => exact h i rows hf
      · cases hx
    · cases hx

private def certifies (g : Graph) (n : Node) (a : Replacement) : Bool :=
  let facts := tabulate exactRows.derive g
  match exactRows.derive (read facts) n with
  | none => false
  | some rows => read (tabulate exactRows.derive (a.nodes ++ g)) a.output == some rows

private theorem certifies_sound (db : DB) (g : Graph) (n : Node) (a : Replacement)
    (h : certifies g n a) : a.result db g = n.exec db (read (tables db g)) := by
  simp only [certifies] at h
  split at h
  · cases h
  · next rows hn =>
    exact (exactRows.correct db trivial (a.nodes ++ g) a.output rows (eq_of_beq h)).trans
      (exactRows.correct db trivial (n :: g) 0 rows hn).symm

abbrev Proposal := Graph → Node → Option Replacement

def checked (propose : Proposal) : Expansion where
  apply g n := match propose g n with
    | some a => if certifies g n a then a else .keep n
    | none => .keep n
  sound := by
    intro db g n
    split
    · split
      · next h => exact certifies_sound db g n _ h
      · rfl
    · rfl

def literal (g : Graph) (i : Nat) : Option Table :=
  match prior g i with
  | .values _ xs => if xs.length ≤ 256 then some xs else none
  | _ => none

def pairs (g : Graph) (i : Nat) : Option Table := do
  let xs ← literal g i
  guard (xs.all fun r => r.length == 2)
  return xs

def numbers (width : Nat) (xs : Table) : Replacement :=
  .keep (.values (List.replicate width .number) xs)

end SummonDB.Rules.Graph.Snapshot
