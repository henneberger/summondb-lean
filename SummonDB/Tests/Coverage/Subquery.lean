import SummonDB.Tests.Integration.Relational

namespace SummonDB.Tests.Integration
open DAG Optimizer Verification Rules.Join.Wave09

def subqueryTopics : List (String × String × String) :=
  [("subq.count-gt-zero-to-exists", "subq.count-gt-zero-to-exists",
      "Replace a global COUNT(*) > 0 semijoin condition by existence of a source row"),
   ("subq.sj-table-pullout", "subq.sj-table-pullout",
      "Substitute a singleton VALUES relation into a semijoin condition"),
   ("subq.uncorrelated-once", "subq.uncorrelated-once",
      "Precompute a right-only existence condition once per DAG execution"),
   ("subq.magic-decorrelate", "subq.magic-decorrelate",
      "Prefilter inner rows using a distinct domain of outer bindings for semi and anti apply"),
   ("subq.delim-elim", "subq.delim-elim",
      "Remove a redundant semijoin against the same distinct outer bindings"),
   ("subq.corr-in-lateral", "subq.corr-in-lateral",
      "Pull a filtered positive-fetch IN apply into a semijoin with a combined condition"),
   ("subq.sj-materialization", "subq.sj-materialization",
      "Spool distinct inner rows before semijoin probes"),
   ("subq.sj-loosescan", "subq.sj-loosescan",
      "Inner join over deduplicated single-column keys and restore outer columns"),
   ("subq.in-to-exists", "subq.in-to-exists",
      "Lower a filter-context IN semijoin to correlated existence with a single match"),
   ("subq.any-all", "decorrelate.unnest",
      "Lower filter-context = ANY or > ANY to a semijoin"),
   ("subq.checked-output", "decorrelate.unnest",
      "Certify every root schema before accepting a decorrelated semijoin"),
   ("subq.cost-based-unnest", "decorrelate.unnest",
      "Compare retained and decorrelated plans using exact search"),
   ("subq.sj-firstmatch", "subq.in-to-exists",
      "Short circuit the inner scan at the first accepted match"),
   ("subq.cache", "subq.in-to-exists",
      "Memoize positive and negative single-match probes by full outer binding"),
   ("subq.mat-vs-exists", "subq.sj-materialization",
      "Compare a materialized distinct spool with correlated existence in the same search")]

#guard checkWitness {id := "decorrelate.unnest", graph :=
  [.correlate .semi (.gt (.col 0) (.col 2)) (some 1) 0 1, lhsNode, rhsNode], roots := [0,2,0]}

private def testOpt : Optimizer :=
  {stats := {rows := fun _ => 100, selectivity := fun _ => 1000}}

private def request (plan : MultiRoot) (ids : List String) : OptimizationRequest :=
  {plan, sources := fun _ => none, physicalDepth := some 0,
   disabled := (standardRules.map (·.id)).filter (!ids.contains ·)}

#guard Id.run do
  let plan : MultiRoot := ⟨[.join .semi eq02 0 1, lhsNode, rhsNode], [0,2,0]⟩
  let req := request plan ["subq.sj-materialization", "subq.in-to-exists"]
  let some r := testOpt.optimize req | return false
  let xs := enumerate (Candidate.steps testOpt req r.input) (Candidate.initial testOpt req r.input)
  let forms := xs.map (·.logical.output.dag)
  let spool : MultiRoot :=
    ⟨[.join .semi eq02 2 0, .tableSpool 0, .union false 1 1, lhsNode, rhsNode], [0,4,0]⟩
  let existsPlan : MultiRoot :=
    ⟨[.correlate .semi eq02 (some 1) 0 1, lhsNode, rhsNode], [0,2,0]⟩
  let some cached := testOpt.optimize (request existsPlan []) | return false
  return forms.contains plan && forms.contains spool && forms.contains existsPlan &&
    xs.contains r.selected && xs.all (fun c => r.cost ≤ c.price) &&
    cached.plan == existsPlan && cached.execute Tests.db == plan.eval Tests.db &&
    r.execute Tests.db == plan.eval Tests.db

#guard Id.run do
  let plan : MultiRoot :=
    ⟨[.correlate .semi eq02 (some 1) 0 1, lhsNode, rhsNode], [0,2,0]⟩
  let req := request plan ["decorrelate.unnest"]
  let some r := testOpt.optimize req | return false
  let xs := enumerate (Candidate.steps testOpt req r.input) (Candidate.initial testOpt req r.input)
  let forms := xs.map (·.logical.output.dag)
  return forms.contains plan && forms.contains ⟨[.join .semi eq02 0 1, lhsNode, rhsNode], [0,2,0]⟩ &&
    xs.contains r.selected && xs.all (fun c => r.cost ≤ c.price) &&
    forms.all (fun g => g.validate req.sources == plan.validate req.sources) &&
    r.execute Tests.db == plan.eval Tests.db

end SummonDB.Tests.Integration
