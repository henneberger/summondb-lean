import SummonDB.Metadata.Cache.Refresh
import SummonDB.Metadata.Cardinality
import SummonDB.Metadata.Facts
import SummonDB.Metadata.Schema

namespace SummonDB.DAG

namespace Analysis

abbrev Entry := Option Schema × CardBound × Option Nat × Option Pred × Bool

def facts :=
  (cardProperty TableBounds.none).prod
    (rowWidthProperty.prod (rowPredProperty.prod nodupTableProperty))

def transfer (sources : Schemas) : Transfer Entry :=
  Transfer.pair (Node.schema sources) facts.derive

end Analysis

structure Analysis (sources : Schemas) (m : MultiRoot) where
  entries : List Analysis.Entry
  correct : entries = tabulate (Analysis.transfer sources) m.graph

namespace Analysis

def build (sources : Schemas) (m : MultiRoot) : Analysis sources m :=
  ⟨tabulate (transfer sources) m.graph, rfl⟩

variable {sources : Schemas} {m : MultiRoot}

instance : Subsingleton (Analysis sources m) where
  allEq a b := by
    rcases a with ⟨_, rfl⟩
    rcases b with ⟨_, rfl⟩
    rfl

def refresh (a : Analysis sources m) (u : MultiRoot) : Analysis sources u :=
  ⟨Transfer.refresh (transfer sources) m.graph u.graph a.entries,
    Transfer.refresh_eq _ _ _ _ a.correct⟩

theorem refresh_eq (a : Analysis sources m) (u : MultiRoot) :
    a.refresh u = build sources u := Subsingleton.elim _ _

def lookup (a : Analysis sources m) (i : Nat) : Entry := read a.entries i

theorem lookup_eq (a : Analysis sources m) (i : Nat) :
    a.lookup i = (read (tabulate (Node.schema sources) m.graph) i,
      read (tabulate facts.derive m.graph) i) := by
  rw [lookup, a.correct]
  exact Transfer.read_pair _ _ _ _

theorem lookup_sound (a : Analysis sources m) (db : DB) (i : Nat) :
    facts.holds (a.lookup i).2 (read (tables db m.graph) i) := by
  rw [lookup_eq]
  exact facts.correct db ⟨TableBounds.holds_none db, trivial, trivial, trivial⟩ m.graph i

def validate (a : Analysis sources m) : Option (List Schema) := do
  let schemas ← checkedSchemasFrom m.graph (a.entries.map Prod.fst)
  m.roots.mapM (read schemas)

theorem validate_eq (a : Analysis sources m) : a.validate = m.validate sources := by
  unfold validate MultiRoot.validate checkedSchemas
  rw [a.correct, transfer, Transfer.map_pair_fst]

end Analysis
end SummonDB.DAG
