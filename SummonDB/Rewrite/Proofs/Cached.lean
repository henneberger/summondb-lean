import SummonDB.Rewrite.Proofs.Schema
import SummonDB.Rewrite.Alternatives.Core

namespace SummonDB.DAG

/-- A schema-local rule may reuse the input analysis if it leaves every node schema intact. -/
theorem Local.zip_schemas (r : Local) (s : Schemas)
    (f : Option Schema → Node → Node)
    (eq : ∀ g n, r.apply g n = f (n.schema s (read (tabulate (Node.schema s) g))) n)
    (pres : ∀ g n, (r.apply g n).schema s (read (tabulate (Node.schema s) g)) =
      n.schema s (read (tabulate (Node.schema s) g))) (g : Graph) :
    List.zipWith f (tabulate (Node.schema s) g) g = r.visit g := by
  induction g with
  | nil => rfl
  | cons n g ih =>
    rw [tabulate, List.zipWith_cons_cons, ih, Local.visit, eq, r.visit_tabulate s pres]

def CertifiedPlan.mapSchemas {s : Schemas} (p : CertifiedPlan s)
    (f : Option Schema → Node → Node) : MultiRoot :=
  { p.dag with graph := List.zipWith f (p.analysis.entries.map Prod.fst) p.dag.graph }

theorem CertifiedPlan.mapSchemas_correct {s : Schemas} (p : CertifiedPlan s)
    (f : Option Schema → Node → Node) (r : Local)
    (eq : ∀ g n, r.apply g n = f (n.schema s (read (tabulate (Node.schema s) g))) n)
    (pres : ∀ g n, (r.apply g n).schema s (read (tabulate (Node.schema s) g)) =
      n.schema s (read (tabulate (Node.schema s) g))) :
    (p.mapSchemas f).Equivalent p.dag := by
  intro db
  unfold mapSchemas
  rw [p.analysis.correct, Analysis.transfer, Transfer.map_pair_fst, r.zip_schemas s f eq pres]
  exact (r.toPass "").preserves db p.dag

end SummonDB.DAG
