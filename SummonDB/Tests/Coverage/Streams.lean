import SummonDB.Stream.Updates
import SummonDB.Tests.Integration.Harness

namespace SummonDB.Tests.Integration
open DAG SummonDB.Stream

private def start := DBSnapshot.ofDB (fun _ => [[1], [1], [4], [.null]])
private def update : DBDelta := fun name =>
  if name == "left" then Delta.upsert [1] [4] else Delta.insert [4]

private def shared (g : Graph) (op : Node → Bool) : Bool := Id.run do
  let plan : MultiRoot := ⟨g, [0,1,0]⟩
  let opt : Optimizer := {stats := {rows := fun _ => 100}}
  let disabled := (standardRegistry.rules.map (·.id)).erase "materialize.share"
  let some r := opt.optimize {plan, sources := fun _ => some [.number], disabled}
    | return false
  let old := DBSnapshot.toDB start
  let new := DBSnapshot.toDB (DBSnapshot.apply start update)
  return checkWitness {id := "materialize.share", graph := g, roots := plan.roots, db := new} &&
    g.countP op == 2 && r.plan.graph.countP op == 1 &&
    r.execute old == plan.eval old && r.execute new == plan.eval new &&
    r.execute old != r.execute new

private def keep : Pred := .gt (.col 0) (.lit 0)
private def eqKey : Pred := .eq (.col 0) (.col 1)

#guard shared [.filter keep 1, .filter keep 0, .scan "left"]
  (fun | .filter .. => true | _ => false)
#guard shared [.join .inner eqKey 1 2, .join .inner eqKey 0 1, .scan "left", .scan "right"]
  (fun | .join .. => true | _ => false)
#guard shared [.project [double] 1, .filter keep 1, .scan "left", .scan "left"]
  (fun | .scan .. => true | _ => false)

def streamTopics : List (String × String) :=
  [("stream.subplan-reuse", "Share a filtered source across sinks before and after an upsert"),
   ("stream.dag-subjoin-cse", "Share repeated equijoins across roots under updates to both relations"),
   ("stream.multi-query-dag-fusion", "Fuse identical sources feeding different sinks at each committed snapshot")]

end SummonDB.Tests.Integration
