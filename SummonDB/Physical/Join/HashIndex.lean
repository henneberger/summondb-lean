import Std.Data.HashMap
import SummonDB.IR.Types.Schema
import SummonDB.Semantics.Joins
import SummonDB.Semantics.Predicates
import SummonDB.Semantics.Evaluation
import SummonDB.Cost.Resources
import SummonDB.Cost.Operators.Scalar

namespace SummonDB.Physical

/-- Generic hash-indexed bucket map over a lawful key type. -/
structure HashIndex (κ : Type) [BEq κ] [Hashable κ] where
  buckets : Std.HashMap κ Table

namespace HashIndex

variable {κ : Type} [BEq κ] [Hashable κ]

/-- Insert a row into its key bucket, skipping rows with a `none` (NULL) key. -/
def insertRow (keyOf : Row → Option κ) (m : Std.HashMap κ Table) (r : Row) :
    Std.HashMap κ Table :=
  match keyOf r with
  | none => m
  | some k => m.insert k (r :: m.getD k [])

/-- Build a hash index preserving original input order inside every bucket. -/
def build (keyOf : Row → Option κ) (rows : Table) : HashIndex κ :=
  ⟨rows.reverse.foldl (insertRow keyOf) ∅⟩

/-- Look up the ordered bucket of build rows matching `k`. -/
def lookup (idx : HashIndex κ) (k : κ) : Table :=
  idx.buckets.getD k []

/-- Number of distinct non-NULL key buckets stored in the index. -/
def bucketCount (idx : HashIndex κ) : Nat :=
  idx.buckets.size

/-- Index completeness and exact order invariant against a build table. -/
def Matches (idx : HashIndex κ) (keyOf : Row → Option κ) (rows : Table) : Prop :=
  ∀ k : κ, idx.lookup k = rows.filter fun b => keyOf b == some k

private theorem lawfulHashable_of_lawfulBEq [LawfulBEq κ] : LawfulHashable κ :=
  ⟨fun _ _ h => by rw [eq_of_beq h]⟩

theorem insertRow_getD [LawfulBEq κ] (keyOf : Row → Option κ)
    (m : Std.HashMap κ Table) (r : Row) (k : κ) :
    (insertRow keyOf m r).getD k [] =
      if keyOf r == some k then r :: m.getD k [] else m.getD k [] := by
  haveI : LawfulHashable κ := lawfulHashable_of_lawfulBEq
  unfold insertRow
  cases hk : keyOf r with
  | none => simp
  | some k' =>
    rw [Std.HashMap.getD_insert]
    by_cases h : k' = k
    · subst h; simp
    · have hne : (k' == k) = false := beq_false_of_ne h
      have hne' : (some k' == some k) = false := by simp [h]
      simp [hne, hne']

theorem build_matches [LawfulBEq κ] (keyOf : Row → Option κ) (rows : Table) :
    (build keyOf rows).Matches keyOf rows := by
  intro k
  unfold lookup build
  rw [List.foldl_reverse]
  induction rows with
  | nil =>
    simp
  | cons r rs ih =>
    simp only [List.foldr_cons, List.filter_cons]
    rw [insertRow_getD, ih]

/-- Filter and concatenate a matching bucket against outer row `a`, skipping filtering
when the residual predicate is trivially `true`. -/
def probeBucket (residual : Pred) (a : Row) (bucket : Table) : Table :=
  if residual == .const true then
    bucket.map (a ++ ·)
  else
    (bucket.filter fun b => test residual (a ++ b)).map (a ++ ·)

/-- Probe a single outer row against the hash index with an optional residual predicate. -/
def probeRow (idx : HashIndex κ) (leftKey? : Row → Option κ)
    (residual : Pred) (a : Row) : Table :=
  match leftKey? a with
  | none => []
  | some k => probeBucket residual a (idx.lookup k)

theorem probeRow_eq (idx : HashIndex κ) (leftKey? : Row → Option κ)
    (residual : Pred) (a : Row) :
    idx.probeRow leftKey? residual a =
      match leftKey? a with
      | none => []
      | some k => ((idx.lookup k).filter fun b => test residual (a ++ b)).map (a ++ ·) := by
  unfold probeRow probeBucket
  cases leftKey? a with
  | none => rfl
  | some k =>
    dsimp only
    split
    · rename_i h
      have hr : residual = .const true := eq_of_beq h
      subst hr
      simp [test, Pred.eval, Truth.accept]
      exact congrArg (List.map (a ++ ·)) (List.filter_eq_self.mpr fun _ _ => rfl).symm
    · rfl

/-- Probe an entire outer table against the hash index. -/
def probeInner (idx : HashIndex κ) (leftKey? : Row → Option κ)
    (residual : Pred) (left : Table) : Table :=
  left.flatMap (idx.probeRow leftKey? residual)

end HashIndex

/-- Exact nested-loop formulation of `joinRows .inner`. -/
def nestedLoopInnerJoin (p : Pred) (left right : Table) : Table :=
  left.flatMap fun a => (right.filter fun b => test p (a ++ b)).map (a ++ ·)

theorem nestedLoopInnerJoin_eq_joinRows (p : Pred) (left right : Table) :
    nestedLoopInnerJoin p left right = joinRows .inner p left right := by
  simp [nestedLoopInnerJoin, joinRows, List.filter_flatMap, List.filter_map, Function.comp_def]

theorem HashIndex.probeInner_eq_joinRows {κ : Type} [BEq κ] [Hashable κ]
    (idx : HashIndex κ) (leftKey? rightKey? : Row → Option κ)
    (residual p : Pred) (left right : Table)
    (hIdx : idx.Matches rightKey? right)
    (hPred : ∀ a ∈ left, ∀ b ∈ right,
      test p (a ++ b) =
        match leftKey? a with
        | none => false
        | some k => (rightKey? b == some k) && test residual (a ++ b)) :
    idx.probeInner leftKey? residual left = joinRows .inner p left right := by
  rw [← nestedLoopInnerJoin_eq_joinRows]
  unfold HashIndex.probeInner nestedLoopInnerJoin
  induction left with
  | nil => rfl
  | cons a as ih =>
    simp only [List.flatMap_cons]
    congr 1
    · rw [HashIndex.probeRow_eq]
      have ha : a ∈ a :: as := List.mem_cons_self
      cases hk : leftKey? a with
      | none =>
        have hnil : right.filter (fun b => test p (a ++ b)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro b hb
          have hp := hPred a ha b hb
          rw [hk] at hp
          simp [hp]
        rw [hnil]
        rfl
      | some k =>
        dsimp only
        rw [hIdx k, List.filter_filter]
        congr 1
        apply List.filter_congr
        intro b hb
        have hp := hPred a ha b hb
        rw [hk] at hp
        rw [hp, Bool.and_comm]
    · exact ih (fun x hx b hb => hPred x (List.mem_cons_of_mem a hx) b hb)

end SummonDB.Physical
