import Batteries.Data.List.Basic

namespace SummonDB.Physical

/-- Per-node physical implementation decision. Omitted offsets use logical execution. -/
inductive Decision where
  | hashJoin (leftWidth : Nat)
  | indexFilter
  | streamAgg
  deriving DecidableEq, Hashable, Repr

/-- Unified sparse physical policy over a multi-root DAG. -/
structure Policy where
  decisions : List (Nat × Decision) := []
  maxBuildRows : Option Nat := none
  deriving DecidableEq, Hashable, Repr, Inhabited

def Policy.decisionAt (policy : Policy) (offset : Nat) : Option Decision :=
  policy.decisions.lookup offset

def Policy.hashJoins (p : Policy) : List (Nat × Nat) :=
  p.decisions.filterMap fun
    | (i, .hashJoin w) => some (i,w)
    | _ => none

def Policy.widthAt (policy : Policy) (offset : Nat) : Option Nat :=
  match policy.decisionAt offset with
  | some (.hashJoin w) => some w
  | _ => none

end SummonDB.Physical
