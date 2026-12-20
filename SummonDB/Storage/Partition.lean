import SummonDB.Storage.Pruning.Scan
import SummonDB.Physical.Access.IndexScan

namespace SummonDB.Storage
open Physical

def pointProbe {t : Table} (idx : EquiIndex) (h : idx.Matches t) (p : Pred) :
    Option {out : Table // out = t.filter (test p)} :=
  let spec := extractPointLookup p
  if same : idx.cols = spec.cols then
    if spec.eligible then some ⟨idx.pointScan spec, idx.pointScan_extract_eq_filter p t same h⟩
    else none
  else none

structure PartialIndex (rows : Table) where
  condition : Pred
  index : EquiIndex
  valid : index.Matches (rows.filter (test condition))

def PartialIndex.probe {rows : Table} (idx : PartialIndex rows) (p : Pred) :
    Option {out : Table // out = rows.filter (test p)} :=
  match p with
  | .and a b =>
    if h : idx.condition = a then do
      let result ← pointProbe idx.index idx.valid b
      return ⟨result.val, by
        rw [result.property, h, List.filter_filter]
        apply List.filter_congr
        intro x _
        simp [test_and, Bool.and_comm]⟩
    else none
  | _ => none

structure Partition where
  summary : Segment
  valid : summary.Valid
  groups : List Segment
  grouped : concatSegments groups = summary.rows
  certified : ∀ g ∈ groups, g.Valid
  suffixIndex : Option {idx : EquiIndex // idx.Matches summary.rows} := none

def Partition.probe (part : Partition) (p : Pred) :
    Option {out : Table // out = part.summary.rows.filter (test p)} := do
  let idx ← part.suffixIndex
  pointProbe idx.val idx.property p

def Partition.scan (part : Partition) (p : Pred) : Table :=
  match decideSegment part.summary p with
  | .skip => []
  | .acceptAll => part.summary.rows
  | .residual q =>
    match part.probe q with
    | some hit => hit.val
    | none => scanSegments q part.groups

theorem Partition.scan_correct (part : Partition) (p : Pred) :
    part.scan p = part.summary.rows.filter (test p) := by
  rw [← evalDecision_eq_filter (decideSegment_sound _ part.valid p)]
  unfold scan
  cases decideSegment part.summary p with
  | residual q =>
    dsimp only
    split
    · next hit _ => exact hit.property
    · rw [scanSegments_eq_filter _ _ part.certified, part.grouped]; rfl
  | _ => rfl

end SummonDB.Storage
