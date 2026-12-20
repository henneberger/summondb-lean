import Mathlib.Algebra.Order.Field.Rat
import SummonDB.Physical.Join.HashIndex
import SummonDB.Semantics.Aggregates
import SummonDB.Semantics.Predicates

namespace SummonDB.Stream.EventTime

def tick (r : Row) : ℚ := (Row.atCol r 0).number?.getD 0

def after (lo : ℚ) (r : Row) : Bool :=
  r == [Cell.num (tick r)] && decide (lo ≤ tick r)

structure Frontier where
  left : ℚ
  right : ℚ
  budget : Nat := 0

structure Band where
  left : ℚ
  right : ℚ

def Band.predicate (b : Band) : Pred :=
  .and (.gt (.add (.col 0) (.lit (.num b.left))) (.col 1))
    (.gt (.add (.col 1) (.lit (.num b.right))) (.col 0))

def extract : Pred → Option Band
  | .and (.gt (.add (.col 0) (.lit (.scalar (.num x)))) (.col 1))
      (.gt (.add (.col 1) (.lit (.scalar (.num y)))) (.col 0)) => some ⟨x,y⟩
  | _ => none

theorem hit (b : Band) (a c : ℚ)
    (h : test b.predicate [.num a,.num c]) : c < a + b.left ∧ a < c + b.right := by
  simp only [Band.predicate, test_and, Bool.and_eq_true] at h
  change Truth.accept ((Cell.num (a + b.left)).sqlGt (.num c)) = true ∧
    Truth.accept ((Cell.num (c + b.right)).sqlGt (.num a)) = true at h
  simp [Cell.sqlGt, Cell.compare?, Cell.num, Truth.accept] at h
  split_ifs at h <;> simp_all
  rename_i hab hne hba hne'
  exact ⟨lt_of_le_of_ne hab (Ne.symm hne), lt_of_le_of_ne hba (Ne.symm hne')⟩

private theorem keepBoth (p : Pred) (l r : Table) (f g : Row → Bool)
    (h : ∀ x ∈ l, ∀ y ∈ r, test p (x ++ y) → f x ∧ g y) :
    joinRows .inner p (l.filter f) (r.filter g) = joinRows .inner p l r := by
  rw [← Physical.nestedLoopInnerJoin_eq_joinRows, ← Physical.nestedLoopInnerJoin_eq_joinRows]
  unfold Physical.nestedLoopInnerJoin
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x (by simp)
    have hi := ih (fun a ha => h a (by simp [ha]))
    rw [List.filter_cons, List.flatMap_cons]
    split
    · rw [List.flatMap_cons, hi, List.filter_filter]
      congr 2
      apply List.filter_congr
      intro y hy
      cases he : test p (x ++ y)
      · simp
      · simp [(hx y hy he).2]
    · next hn =>
        have hem : (r.filter fun y => test p (x ++ y)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro y hy he
          exact hn (hx y hy he).1
        rw [hi, hem]; rfl

def retain (rows budget : Nat) (water slack : ℚ) (row : Row) : Bool :=
  rows ≤ budget || water < tick row + slack

def bounded (w : Frontier) (b : Band) (l r : Table) :=
  let lhs := l.filter (retain l.length w.budget w.right b.left)
  let rhs := r.filter (retain r.length w.budget w.left b.right)
  joinRows .inner b.predicate lhs rhs

theorem bounded_eq (w : Frontier) (b : Band) (l r : Table)
    (hl : l.all (after w.left)) (hr : r.all (after w.right)) :
    bounded w b l r = joinRows .inner b.predicate l r := by
  apply keepBoth
  intro x hx y hy hp
  have ha := List.all_eq_true.mp hl x hx
  have hc := List.all_eq_true.mp hr y hy
  simp only [after, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ha hc
  rw [ha.1, hc.1] at hp
  have h := hit b (tick x) (tick y) hp
  exact ⟨by simp [retain, lt_of_le_of_lt hc.2 h.1],
    by simp [retain, lt_of_le_of_lt ha.2 h.2]⟩

def interval (w : Frontier) (p : Pred) (l r : Table) :
    Option {out : Table // out = joinRows .inner p l r} := do
  let b ← extract p
  if h : b.predicate = p ∧ l.all (after w.left) ∧ r.all (after w.right) then
    some ⟨bounded w b l r, by rw [bounded_eq w b l r h.2.1 h.2.2, h.1]⟩
  else none


def pane (lo hi : ℚ) : Pred :=
  .and (.gt (.col 0) (.lit (.num lo))) (.neg (.gt (.col 0) (.lit (.num hi))))

structure Hop where
  start : ℚ
  step : ℚ

namespace Hop

def first (w : Hop) := pane w.start (w.start + w.step)
def middle (w : Hop) := pane (w.start + w.step) (w.start + w.step + w.step)
def last (w : Hop) := pane (w.start + w.step + w.step) (w.start + w.step + w.step + w.step)

def spec (w : Hop) : Grouping :=
  {calls := [{fn := .count, filter := .or w.first w.middle},
             {fn := .count, filter := .or w.middle w.last}]}

structure Panes where
  first : Nat := 0
  middle : Nat := 0
  last : Nat := 0

def Panes.totals (p : Panes) := (p.first + p.middle, p.middle + p.last)

def accumulate (w : Hop) (p : Panes) (row : Row) : Panes :=
  if test w.middle row then {p with middle := p.middle + 1}
  else {p with first := p.first + (test w.first row).toNat,
               last := p.last + (test w.last row).toNat}

private theorem accept_or (a b : Pred) (r : Row) :
    test (.or a b) r = (test a r || test b r) := by
  simp only [test, Pred.eval]
  rcases a.eval r with _ | (_ | _) <;> rcases b.eval r with _ | (_ | _) <;> decide

private theorem filter_length (p : Pred) (x : Row) (xs : Table) :
    ((x :: xs).filter (test p)).length =
      (xs.filter (test p)).length + (test p x).toNat := by
  cases h : test p x <;> simp [h]

theorem fold_eq (w : Hop) (t : Table) (p : Panes) :
    (t.foldl w.accumulate p).totals = (p.totals.1 + (t.filter (test (.or w.first w.middle))).length,
      p.totals.2 + (t.filter (test (.or w.middle w.last))).length) := by
  induction t generalizing p with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons, ih, filter_length, filter_length, accept_or, accept_or]
    cases h : test w.middle x <;> simp [accumulate, h, Panes.totals] <;> omega

def output (w : Hop) (rows : Table) : Table :=
  let totals := (rows.foldl w.accumulate {}).totals
  [[.num totals.1, .num totals.2]]

theorem output_eq (w : Hop) (rows : Table) : w.output rows = w.spec.run rows := by
  unfold output
  rw [fold_eq]
  simp [Panes.totals, spec, Grouping.run, project, AggCall.run, orderRows, Aggregate.eval, SummonDB.count]

structure Firing where
  late : Bool
  counts : Panes

structure Trigger where
  earlyEvery : Nat
  lateEvery : Nat

structure State (w : Hop) where
  rows : Table
  counts : Panes
  valid : counts = rows.foldl w.accumulate {}
  lastFire : ℚ
  history : List Firing

def init (w : Hop) : State w := ⟨[], {}, rfl, w.start, []⟩

def advance {w : Hop} (s : State w) (trigger : Trigger) (watermark : ℚ) (batch : Table) : State w :=
  let late := decide (w.start + w.step + w.step + w.step ≤ watermark)
  let delay := if late then trigger.lateEvery else trigger.earlyEvery
  let emitNow := decide (s.lastFire + delay ≤ watermark)
  let next := batch.foldl w.accumulate s.counts
  {rows := s.rows ++ batch
   counts := next
   valid := by rw [List.foldl_append, ← s.valid]
   lastFire := if emitNow then watermark else s.lastFire
   history := if emitNow then ⟨late, next⟩ :: s.history else s.history}

def State.result {w : Hop} (s : State w) (spec : Grouping) (t : Table) :
    Option {out : Table // out = spec.run t} :=
  if h : s.rows = t ∧ w.spec = spec then
    some ⟨[[.num s.counts.totals.1, .num s.counts.totals.2]], by
      rw [s.valid, ← h.1, ← h.2]
      exact w.output_eq s.rows⟩
  else none

end Hop

def timeKeys : List SortKey := [{col := 0}]

def ready (watermark : ℚ) (r : Row) :=
  r == [Cell.num (tick r)] && decide (tick r ≤ watermark)

def ordered : Table → Bool
  | x :: y :: rest => decide (tick x ≤ tick y) && ordered (y :: rest)
  | _ => true

private theorem ordered_all (x : Row) (xs : Table) (ho : ordered (x :: xs)) :
    ∀ y ∈ xs, tick x ≤ tick y := by
  induction xs generalizing x with
  | nil => simp
  | cons y ys ih =>
    rw [ordered, Bool.and_eq_true, decide_eq_true_eq] at ho
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact ho.1
    · exact ho.1.trans (ih y ho.2 z hz)

private theorem pairwise (water : ℚ) (t : Table) (hr : t.all (ready water)) (ho : ordered t) :
    t.Pairwise (fun a b => (compareRows a b timeKeys != .gt) = true) := by
  induction t with
  | nil => exact .nil
  | cons x xs ih =>
    rw [List.all_cons, Bool.and_eq_true] at hr
    apply List.Pairwise.cons
    · intro y hy
      have h := ordered_all x xs ho y hy
      have hx := (Bool.and_eq_true_iff.mp hr.1).1
      have hy' := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hr.2 y hy)).1
      rw [eq_of_beq hx, eq_of_beq hy']
      rcases h.eq_or_lt with h | h
      · rw [h]; simp [timeKeys, compareRows, SortKey.compareRows]
      · simp [timeKeys, compareRows, SortKey.compareRows, Row.atCol, Cell.num, Cell.null,
          Cell.compare?, h, h.ne]
    · apply ih hr.2
      cases xs with
      | nil => rfl
      | cons y ys => exact (Bool.and_eq_true_iff.mp ho).2

def emit (watermark : ℚ) (t : Table) :
    Option {out : Table // out = orderRows timeKeys t} :=
  if h : t.all (ready watermark) ∧ ordered t then
    some ⟨t, (List.mergeSort_of_sorted (pairwise watermark t h.1 h.2)).symm⟩
  else none

def lowerBound (watermark : ℚ) : Pred := .gt (.col 0) (.lit (.num watermark))

structure SourceCut where
  watermark : ℚ
  expired : Table
  pending : Table
  closed : ∀ r ∈ expired, ¬test (lowerBound watermark) r
  fresh : ∀ r ∈ pending, test (lowerBound watermark) r

def cut (watermark : ℚ) (expired pending : Table) : Option SourceCut :=
  if h : (∀ r ∈ expired, ¬test (lowerBound watermark) r) ∧
         (∀ r ∈ pending, test (lowerBound watermark) r) then
    some ⟨watermark, expired, pending, h.1, h.2⟩
  else none

def SourceCut.select (s : SourceCut) (p : Pred) (rows : Table) :
    Option {out : Table // out = rows.filter (test p)} :=
  if h : lowerBound s.watermark = p ∧ s.expired ++ s.pending = rows then
    some ⟨s.pending, by
      rw [← h.1, ← h.2, List.filter_append, List.filter_eq_nil_iff.mpr s.closed,
        List.filter_eq_self.mpr s.fresh, List.nil_append]⟩
  else none

structure Config where
  source : Option SourceCut := none
  watermark : Option ℚ := none
  frontier : Option Frontier := none
  windows : Option ((w : Hop) × Hop.State w) := none

def Config.aggregate (c : Config) (spec : Grouping) (t : Table) :
    Option {out : Table // out = spec.run t} := do
  let ⟨_, state⟩ ← c.windows
  state.result spec t

end SummonDB.Stream.EventTime
