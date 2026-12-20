import SummonDB.Physical.Join.Kinds
import SummonDB.Storage.Connector

namespace SummonDB.Storage
open Physical

abbrev ChildArrays := Std.HashMap Row (Array Row)

namespace ChildArrays

def push (cols : List Nat) (m : ChildArrays) (row : Row) : ChildArrays :=
  match extractKey? cols row with
  | none => m
  | some k => m.insert k ((m.getD k #[]).push row)

private theorem push_eq (cols : List Nat) (m : ChildArrays) (row k : Row) :
    ((push cols m row).getD k #[]).toList =
      (m.getD k #[]).toList ++ (if extractKey? cols row == some k then [row] else []) := by
  haveI : LawfulHashable Row := ⟨fun _ _ h => by rw [eq_of_beq h]⟩
  unfold push
  cases extractKey? cols row with
  | none => simp
  | some key =>
    rw [Std.HashMap.getD_insert]
    by_cases h : key = k
    · subst key; simp
    · simp [h]

theorem fold_eq (cols : List Nat) (rows : Table) (k : Row) (m : ChildArrays) :
    ((rows.foldl (push cols) m).getD k #[]).toList =
      (m.getD k #[]).toList ++ rows.filter (fun r => extractKey? cols r == some k) := by
  induction rows generalizing m with
  | nil => simp
  | cons r rs ih =>
    rw [List.foldl_cons, ih, push_eq, List.filter_cons, List.append_assoc]
    split <;> simp

end ChildArrays

structure BatchRollup where
  cols : List Nat
  source : Table
  children : ChildArrays
  valid : ∀ k, (children.getD k #[]).toList =
    source.filter (fun b => extractKey? cols b == some k)

namespace BatchRollup

def build (cols : List Nat) (rows : Table) : BatchRollup :=
  ⟨cols, rows, rows.foldl (ChildArrays.push cols) ∅, by
    intro k
    rw [ChildArrays.fold_eq]
    simp⟩

structure Binding where
  parent : Row
  children : Array Row

def bind (s : BatchRollup) (spec : EquiJoinSpec) (a : Row) : Binding :=
  let children := match extractKey? spec.leftCols a with
    | none => #[]
    | some k => s.children.getD k #[]
  ⟨a, children⟩

def Binding.expand (residual : Pred) (b : Binding) : Table :=
  HashIndex.probeBucket residual b.parent b.children.toList

def Binding.existsRow (residual : Pred) (b : Binding) : Bool :=
  if residual == .const true then !b.children.isEmpty
  else b.children.any (fun child => test residual (b.parent ++ child))

private theorem children_eq (s : BatchRollup) (k : Row) :
    (s.children.getD k #[]).toList = (EquiIndex.build s.cols s.source).index.lookup k :=
  (s.valid k).trans (HashIndex.build_matches (extractKey? s.cols) s.source k).symm

private theorem expand_eq (s : BatchRollup) (spec : EquiJoinSpec) (a : Row) :
    (s.bind spec a).expand spec.residual =
      (EquiIndex.build s.cols s.source).index.probeRow (extractKey? spec.leftCols) spec.residual a := by
  cases h : extractKey? spec.leftCols a with
  | none =>
    simp [bind, h, Binding.expand, HashIndex.probeRow, HashIndex.probeBucket]
  | some k =>
    simp only [bind, h, Binding.expand, HashIndex.probeRow, children_eq]

private theorem exists_eq (s : BatchRollup) (spec : EquiJoinSpec) (a : Row) :
    (s.bind spec a).existsRow spec.residual =
      (EquiIndex.build s.cols s.source).index.probeSemiRow (extractKey? spec.leftCols)
        spec.residual a := by
  cases h : extractKey? spec.leftCols a with
  | none => simp [bind, h, Binding.existsRow, HashIndex.probeSemiRow]
  | some k =>
    simp only [bind, h, Binding.existsRow, HashIndex.probeSemiRow, ← s.children_eq k]
    simp

def offer (s : BatchRollup) (kind : JoinKind) (p : Pred) (l r : Table) :
    Option {out : Table // out = joinRows kind p l r} := do
  let first ← l.head?
  let spec := extractEquiSpec first.length p
  guard spec.eligible
  if h : s.cols = spec.rightCols ∧ s.source = r ∧ ∀ a ∈ l, a.length = first.length then
    let idx := EquiIndex.build s.cols s.source
    have hi : idx.Matches r := by
      rw [← h.2.1]
      exact EquiIndex.build_matches s.cols s.source
    match kind with
    | .inner =>
      let groups := l.map (s.bind spec)
      some ⟨groups.flatMap (Binding.expand spec.residual), by
        refine Eq.trans ?_ (idx.probeInner_extract_eq_joinRows first.length p l r h.1 hi h.2.2)
        rw [show groups = l.map (s.bind spec) from rfl, List.flatMap_map]
        apply ListCompat.flatMap_congr
        exact fun a _ => s.expand_eq spec a⟩
    | .semi =>
      some ⟨l.filter (fun a => (s.bind spec a).existsRow spec.residual), by
        refine Eq.trans ?_ (idx.probeSemi_extract_eq_joinRows first.length p l r h.1 hi h.2.2)
        apply List.filter_congr
        exact fun a _ => s.exists_eq spec a⟩
    | _ => none
  else none

end BatchRollup

structure MultiInput where
  inputs : List Table
  parallel : Bool := true

private def calcRows (p : Pred) (es : List Expr) (rows : Table) : Table :=
  rows.filterMap (fun row => if test p row then some (project es row) else none)

private theorem calcRows_eq (p : Pred) (es : List Expr) (rows : Table) :
    calcRows p es rows = (rows.filter (test p)).map (project es) := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    unfold calcRows at ih ⊢
    cases h : test p r <;>
      simp only [List.filterMap_cons, List.filter_cons, h, Bool.false_eq_true,
        ↓reduceIte, List.map_cons, ih]

def MultiInput.calc (s : MultiInput) (p : Pred) (es : List Expr) (rows : Table) :
    Option {out : Table // out = (rows.filter (test p)).map (project es)} :=
  if h : s.inputs.flatten = rows then
    let blocks : SourceBlocks rows :=
      {site := "local", blocks := s.inputs, exactRows := h, parallel := s.parallel}
    let out := blocks.run (calcRows p es) rfl (by
      intro left right
      simp [calcRows_eq])
    some ⟨out.val, out.property.trans (calcRows_eq p es rows)⟩
  else none

end SummonDB.Storage
