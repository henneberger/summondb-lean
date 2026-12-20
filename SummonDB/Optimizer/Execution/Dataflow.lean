import SummonDB.DAG.References
import SummonDB.DAG.Traversal.Indexed
import SummonDB.Semantics.Evaluation

namespace SummonDB.Execution
open DAG

structure Scheduling where
  maxInFlight : Nat := 8
  isolateFunctions : Bool := true
  localExchange : Bool := true

namespace Scheduling

def waits (g : Graph) (i j : Nat) : Prop := j ∈ inputsAt g i

theorem wait_chain_forward (g : Graph) (i j : Nat)
    (h : Relation.TransGen (waits g) i j) : i < j := by
  induction h with
  | single edge => exact inputsAt_lt edge
  | tail _ edge ih => exact Nat.lt_trans ih (inputsAt_lt edge)

theorem no_wait_cycle (g : Graph) (i : Nat) :
    ¬Relation.TransGen (waits g) i i :=
  fun h => Nat.lt_irrefl i (wait_chain_forward g i i h)

structure Pending where
  job : Task Table

instance : Inhabited Pending := ⟨⟨Task.pure []⟩⟩

def Pending.rows (p : Pending) := p.job.get

def barrier (s : Scheduling) (i : Nat) (n : Node) : Bool :=
  match n with
  | .tableSpool _ | .tableModify .. => true
  | .exchange _ _ => !s.localExchange
  | .tableFunctionScan _ => !s.isolateFunctions
  | _ => s.maxInFlight ≤ 1 || i % (max 1 s.maxInFlight) == 0

def submit (s : Scheduling) (f : Nat → (Nat → Table) → Node → Table)
    (i : Nat) (get : Nat → Pending) (n : Node) : Pending :=
  let eval := fun (_ : Unit) => f i (fun k => (get k).rows) n
  if s.barrier i n then ⟨Task.pure (eval ())⟩ else
    match n.refs with
    | [] => ⟨Task.spawn eval⟩
    | first :: _ => ⟨Task.map (fun _ => eval ()) (get first).job⟩

theorem submit_eq (s : Scheduling) (f : Nat → (Nat → Table) → Node → Table)
    (i : Nat) (get : Nat → Pending) (n : Node) :
    (s.submit f i get n).rows = f i (fun k => (get k).rows) n := by
  unfold submit
  split
  · rfl
  · split <;> rfl

def fanout (g : Graph) : Array Nat :=
  g.zipIdx.foldl (fun counts pair =>
    pair.1.refs.foldl (fun acc ref =>
      let offset := pair.2 + 1 + ref
      acc.setIfInBounds offset (acc[offset]?.getD 0 + 1)) counts)
    (Array.replicate g.length 0)

def stage (s : Scheduling) (counts : Array Nat) (base : Nat)
    (f : Nat → (Nat → Table) → Node → Table) (i : Nat) (get : Nat → Pending) (n : Node) :=
  if counts[i-base]?.getD 0 > 1 then
    Pending.mk (Task.pure (f i (fun k => (get k).rows) n))
  else s.submit f i get n

theorem stage_eq (s : Scheduling) (counts : Array Nat) (base : Nat)
    (f : Nat → (Nat → Table) → Node → Table) (i : Nat) (get : Nat → Pending) (n : Node) :
    (s.stage counts base f i get n).rows = f i (fun k => (get k).rows) n := by
  unfold stage
  split
  · rfl
  · exact submit_eq ..

def run (s : Scheduling) (f : Nat → (Nat → Table) → Node → Table) (g : Graph) (i : Nat) :=
  (tabulateAt (s.stage (fanout g) i f) g i).map Pending.rows

private theorem read_rows (xs : List Pending) :
    (fun k => (read xs k).rows) = read (xs.map Pending.rows) := by
  funext k
  unfold DAG.read
  rw [List.getElem?_map]
  cases xs[k]? <;> rfl

theorem run_eq (s : Scheduling) (f : Nat → (Nat → Table) → Node → Table) (g : Graph) (i : Nat) :
    s.run f g i = tabulateAt f g i := by
  unfold run
  suffices h : ∀ (xs : Graph) (j : Nat),
      (tabulateAt (s.stage (fanout g) i f) xs j).map Pending.rows = tabulateAt f xs j from h g i
  intro xs j
  induction xs generalizing j with
  | nil => rfl
  | cons n g ih =>
    rw [tabulateAt, List.map_cons, stage_eq, read_rows, ih, tabulateAt]

end Scheduling
end SummonDB.Execution
