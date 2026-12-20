import SummonDB.DAG.Reachability

namespace SummonDB
open DAG

structure Requirements where
  joinGroups : List (List String) := []
  barriers : List (String × Pred) := []
  outputOrders : List (Nat × List SortKey) := []

namespace Requirements

private def names (get : Nat → List String) (n : Node) : List String :=
  match n with
  | .scan s => [s]
  | _ => (n.refs.flatMap get).eraseDups

private def fenced (m : MultiRoot) (s : String) (policy : Pred) : Bool :=
  m.graph.zipIdx.all fun (n,i) =>
    match n with
    | .scan name =>
      name != s || (!m.roots.contains i && m.graph.zipIdx.all fun (user,j) =>
        user.refs.all fun ref =>
          if j+1+ref == i then user == .filter policy ref else true)
    | _ => true

private def keepsOrder (m : MultiRoot) (slot : Nat) (keys : List SortKey) : Bool :=
  match m.roots[slot]?.bind (fun i => m.graph[i]?) with
  | some (.sort ks ..) | some (.sortExchange _ ks _) => ks.take keys.length == keys
  | _ => keys.isEmpty

def allows (req : Requirements) (m : MultiRoot) : Bool :=
  (req.barriers.all fun (s,p) => fenced m s p) &&
  (req.outputOrders.all fun (i,ks) => keepsOrder m i ks) &&
  (req.joinGroups.isEmpty ||
    let sets := tabulate names m.graph
    let live := m.reachable
    req.joinGroups.all fun group =>
      live.any fun i =>
        match m.graph[i]? with
        | some (.join ..) =>
          let found := read sets i
          group.all found.contains && found.all group.contains
        | _ => false)

theorem allows_default (m : MultiRoot) : allows {} m = true := rfl

theorem barrier_kept {req : Requirements} {m : MultiRoot} (h : req.allows m)
    {s : String} {p : Pred} (hp : (s,p) ∈ req.barriers) :
    fenced m s p := by
  simp only [allows, Bool.and_eq_true] at h
  exact List.all_eq_true.mp h.1.1 _ hp

end Requirements
end SummonDB
