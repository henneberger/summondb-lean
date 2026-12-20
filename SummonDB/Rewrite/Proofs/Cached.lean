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

theorem CertifiedPlan.mapSchemas_eq_visit {s : Schemas} (p : CertifiedPlan s)
    (f : Option Schema → Node → Node) (r : Local)
    (eq : ∀ g n, r.apply g n = f (n.schema s (read (tabulate (Node.schema s) g))) n)
    (pres : ∀ g n, (r.apply g n).schema s (read (tabulate (Node.schema s) g)) =
      n.schema s (read (tabulate (Node.schema s) g))) :
    p.mapSchemas f = (r.toPass "").run p.dag := by
  unfold mapSchemas Local.toPass
  rw [p.analysis.correct, Analysis.transfer, Transfer.map_pair_fst, r.zip_schemas s f eq pres]

theorem CertifiedPlan.mapSchemas_validate {s : Schemas} (p : CertifiedPlan s)
    (f : Option Schema → Node → Node) (r : Local)
    (eq : ∀ g n, r.apply g n = f (n.schema s (read (tabulate (Node.schema s) g))) n)
    (pres : ∀ g n, (r.apply g n).schema s (read (tabulate (Node.schema s) g)) =
      n.schema s (read (tabulate (Node.schema s) g)))
    (hr : ∀ g n, n.refs.all (· < g.length) = true →
      (r.apply g n).refs.all (· < g.length) = true) :
    (p.mapSchemas f).validate s = some p.schemas := by
  rw [p.mapSchemas_eq_visit f r eq pres]
  exact r.toPass_multiRoot_validate "" s pres hr p.dag p.schemas p.typed

def CertifiedPlan.schemaAt {s : Schemas} (p : CertifiedPlan s) (i : Nat) : Option Schema :=
  (p.analysis.lookup i).1

theorem CertifiedPlan.schemaAt_eq {s : Schemas} (p : CertifiedPlan s) (i : Nat) :
    p.schemaAt i = read (tabulate (Node.schema s) p.dag.graph) i := by
  simp [schemaAt, Analysis.lookup_eq]

def CertifiedPlan.factsAt {s : Schemas} (p : CertifiedPlan s) (i : Nat) :=
  (p.analysis.lookup i).2

theorem CertifiedPlan.factsAt_sound {s : Schemas} (p : CertifiedPlan s) (db : DB) (i : Nat) :
    Analysis.facts.holds (p.factsAt i) (read (tables db p.dag.graph) i) :=
  p.analysis.lookup_sound db i

/-- A local rule that preserves the full cached analysis transfer may read cached entries directly. -/
theorem Local.zip_analysis (r : Local) (s : Schemas)
    (f : Analysis.Entry → Node → Node)
    (eq : ∀ g n, r.apply g n = f (Analysis.transfer s (read (tabulate (Analysis.transfer s) g)) n) n)
    (pres : ∀ g n,
      Analysis.transfer s (read (tabulate (Analysis.transfer s) g)) (r.apply g n) =
        Analysis.transfer s (read (tabulate (Analysis.transfer s) g)) n) (g : Graph) :
    List.zipWith f (tabulate (Analysis.transfer s) g) g = r.visit g := by
  have htab : ∀ u, tabulate (Analysis.transfer s) (r.visit u) = tabulate (Analysis.transfer s) u := by
    intro u
    induction u with
    | nil => rfl
    | cons n u ih => rw [Local.visit, tabulate, pres, ih, tabulate]
  induction g with
  | nil => rfl
  | cons n g ih =>
    rw [tabulate, List.zipWith_cons_cons, ih, Local.visit, eq, htab]

def CertifiedPlan.mapAnalysis {s : Schemas} (p : CertifiedPlan s)
    (f : Analysis.Entry → Node → Node) : MultiRoot :=
  { p.dag with graph := List.zipWith f p.analysis.entries p.dag.graph }

theorem CertifiedPlan.mapAnalysis_correct {s : Schemas} (p : CertifiedPlan s)
    (f : Analysis.Entry → Node → Node) (r : Local)
    (eq : ∀ g n, r.apply g n = f (Analysis.transfer s (read (tabulate (Analysis.transfer s) g)) n) n)
    (pres : ∀ g n,
      Analysis.transfer s (read (tabulate (Analysis.transfer s) g)) (r.apply g n) =
        Analysis.transfer s (read (tabulate (Analysis.transfer s) g)) n) :
    (p.mapAnalysis f).Equivalent p.dag := by
  intro db
  unfold mapAnalysis
  rw [p.analysis.correct, r.zip_analysis s f eq pres]
  exact (r.toPass "").preserves db p.dag

end SummonDB.DAG
