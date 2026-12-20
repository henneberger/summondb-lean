import SummonDB.Rewrite.Registry.Core
import SummonDB.Rules.Predicate.Facts
import SummonDB.Semantics.Predicates

namespace SummonDB.Rules.Stream

open SummonDB DAG

/-! ## NULL-Aware 3-Valued Equality & Negated-Equality Lemmas -/

theorem sqlEq_comm (x y : Cell) : Cell.sqlEq x y = Cell.sqlEq y x := by
  unfold Cell.sqlEq
  by_cases hx : x = .null <;> by_cases hy : y = .null <;> simp [hx, hy, eq_comm]

theorem neq_eval_null_left (a b : Expr) (r : Row) (h : a.eval r = .null) :
    (Pred.neg (.eq a b)).eval r = none := by
  simp [Pred.eval, Cell.sqlEq, Truth.neg, h]

theorem neq_eval_null_right (a b : Expr) (r : Row) (h : b.eval r = .null) :
    (Pred.neg (.eq a b)).eval r = none := by
  simp [Pred.eval, Cell.sqlEq, Truth.neg, h]

theorem neq_test_null_left (a b : Expr) (r : Row) (h : a.eval r = .null) :
    test (.neg (.eq a b)) r = false := by
  simp [test, neq_eval_null_left a b r h, Truth.accept]

theorem neq_test_null_right (a b : Expr) (r : Row) (h : b.eval r = .null) :
    test (.neg (.eq a b)) r = false := by
  simp [test, neq_eval_null_right a b r h, Truth.accept]

private theorem test_eq_true_iff (p : Pred) (r : Row) :
    test p r = true ↔ p.eval r = some true := by
  unfold test Truth.accept
  cases p.eval r with
  | none => simp
  | some b => cases b <;> simp

/-! ## Equivalence-Class Join Inequality Deduplication (`stream.eq-class-neq-dedup`) -/

/-- Extract symmetric column-equality pairs from sibling conjuncts (`.eq` and `.notDistinct`
on column references). -/
def colEqPairs (cs : List Pred) : List (Nat × Nat) :=
  cs.flatMap fun
    | .eq (.col a) (.col b) => if a == b then [] else [(a, b), (b, a)]
    | .notDistinct (.col a) (.col b) => if a == b then [] else [(a, b), (b, a)]
    | _ => []

/-- Expand a column set by one step along `pairs`. -/
def expandCols (pairs : List (Nat × Nat)) (cols : List Nat) : List Nat :=
  let next := pairs.filterMap fun (a, b) =>
    if cols.contains a && !cols.contains b then some b else none
  cols ++ next

/-- Iteratively compute the equivalence class of columns reachable from `cols` via `pairs`. -/
def eqClassLoop (pairs : List (Nat × Nat)) : Nat → List Nat → List Nat
  | 0, cols => cols
  | n + 1, cols =>
    let cols' := expandCols pairs cols
    if cols'.length == cols.length then cols else eqClassLoop pairs n cols'

/-- Canonical representative of column `c` in its sibling-equality equivalence class:
the minimum column index reachable from `c` along `pairs`. -/
def canonicalCol (pairs : List (Nat × Nat)) (c : Nat) : Nat :=
  (eqClassLoop pairs pairs.length [c]).foldl Nat.min c

/-- Match a negated column equality `¬(col a = col b)`. -/
def neqCols? : Pred → Option (Nat × Nat)
  | .neg (.eq (.col a) (.col b)) => some (a, b)
  | _ => none

/-- Canonical unordered equivalence-class pair for a negated column equality. -/
def canonicalNeqKey (pairs : List (Nat × Nat)) (a b : Nat) : Nat × Nat :=
  let ra := canonicalCol pairs a
  let rb := canonicalCol pairs b
  if ra ≤ rb then (ra, rb) else (rb, ra)

/-- Single left-to-right pass dropping duplicate negated column equalities whose
canonical unordered equivalence-class pair was already seen. All other conjuncts
(including all sibling equalities) are preserved verbatim. -/
def dedupNeqLoop (pairs : List (Nat × Nat)) : List (Nat × Nat) → List Pred → List Pred
  | _, [] => []
  | seen, c :: rest =>
    match neqCols? c with
    | some (a, b) =>
      let key := canonicalNeqKey pairs a b
      if seen.contains key then
        dedupNeqLoop pairs seen rest
      else
        c :: dedupNeqLoop pairs (key :: seen) rest
    | none =>
      c :: dedupNeqLoop pairs seen rest

/-- Eliminate duplicate negated column equalities in a join `ON` conjunction modulo
sibling column equalities and operand symmetry. Returns `p` unchanged if no duplicate
is eliminated (preventing spurious re-association). -/
def dedupJoinIneqs (p : Pred) : Pred :=
  let cs := p.conjuncts
  let pairs := colEqPairs cs
  let deduped := dedupNeqLoop pairs [] cs
  if deduped.length < cs.length then
    Pred.ofConjuncts deduped
  else
    p

/-- Iterate `dedupJoinIneqs` until it reaches a fixed point (or `limit` iterations).
One pass can leave a residual duplicate when the canonical pair is not the first
occurrence of its equivalence class; iterating reaches the normal form where at most one
negated column equality survives per equivalence-class key. -/
def dedupJoinIneqsLoop : Nat → Pred → Pred
  | 0, p => p
  | n + 1, p =>
    let p' := dedupJoinIneqs p
    if p' = p then p else dedupJoinIneqsLoop n p'

/-- Full equivalence-class join inequality deduplication: all redundant cross-side `<>`
conjuncts removed modulo sibling column equalities, operand symmetry and transitivity.
The iteration budget is the conjunct count, which is an upper bound on the number of
shortening steps since each non-terminal step strictly shortens the conjunction. -/
def dedupJoinIneqsFix (p : Pred) : Pred := dedupJoinIneqsLoop (p.conjuncts.length + 1) p

/-! ## Soundness Proofs -/

private theorem expandCols_eval (pairs : List (Nat × Nat)) (r : Row)
    (hp : ∀ pair ∈ pairs, Row.atCol r pair.1 = Row.atCol r pair.2)
    (cols : List Nat) (c : Nat)
    (hcols : ∀ x ∈ cols, Row.atCol r x = Row.atCol r c) :
    ∀ x ∈ expandCols pairs cols, Row.atCol r x = Row.atCol r c := by
  intro x hx
  simp only [expandCols, List.mem_append, List.mem_filterMap] at hx
  rcases hx with hx | ⟨⟨a, b⟩, hab, hsome⟩
  · exact hcols x hx
  · split at hsome
    · next hcond =>
      simp only [Option.some.injEq] at hsome
      subst hsome
      simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hcond
      rw [← hp (a, b) hab]
      exact hcols a hcond.1
    · next hcond =>
      simp only [Option.some.injEq] at hsome
      subst hsome
      simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hcond
      rw [hp (a, b) hab]
      exact hcols b hcond.1
    · cases hsome

private theorem eqClassLoop_eval (pairs : List (Nat × Nat)) (r : Row)
    (hp : ∀ pair ∈ pairs, Row.atCol r pair.1 = Row.atCol r pair.2) (c : Nat) :
    ∀ (n : Nat) (cols : List Nat),
      (∀ x ∈ cols, Row.atCol r x = Row.atCol r c) →
      ∀ x ∈ eqClassLoop pairs n cols, Row.atCol r x = Row.atCol r c
  | 0, _, hcols => hcols
  | n + 1, cols, hcols => by
    unfold eqClassLoop
    dsimp only
    split
    · exact hcols
    · exact eqClassLoop_eval pairs r hp c n (expandCols pairs cols)
        (expandCols_eval pairs r hp cols c hcols)

private theorem foldl_min_eval (r : Row) (c : Nat) :
    ∀ (xs : List Nat) (acc : Nat),
      Row.atCol r acc = Row.atCol r c →
      (∀ x ∈ xs, Row.atCol r x = Row.atCol r c) →
      Row.atCol r (xs.foldl Nat.min acc) = Row.atCol r c
  | [], acc, hacc, _ => hacc
  | x :: xs, acc, hacc, hxs => by
    simp only [List.foldl_cons]
    apply foldl_min_eval r c xs (Nat.min acc x)
    · unfold Nat.min
      rw [min_def]
      split
      · exact hacc
      · exact hxs x (by simp)
    · intro y hy
      exact hxs y (List.mem_cons_of_mem x hy)

theorem canonicalCol_eval (pairs : List (Nat × Nat)) (r : Row)
    (hp : ∀ pair ∈ pairs, Row.atCol r pair.1 = Row.atCol r pair.2) (c : Nat) :
    Row.atCol r (canonicalCol pairs c) = Row.atCol r c := by
  unfold canonicalCol
  apply foldl_min_eval r c _ c rfl
  apply eqClassLoop_eval pairs r hp c pairs.length [c]
  intro x hx
  simp only [List.mem_singleton] at hx
  rw [hx]

/-- Exact 3-valued (`Truth`, including `none` / UNKNOWN for NULLs) equivalence of two
negated column equalities sharing a canonical unordered equivalence-class key. -/
theorem canonicalNeqKey_eval (pairs : List (Nat × Nat)) (r : Row)
    (hp : ∀ pair ∈ pairs, Row.atCol r pair.1 = Row.atCol r pair.2)
    (a b c d : Nat)
    (hkey : canonicalNeqKey pairs a b = canonicalNeqKey pairs c d) :
    (Pred.neg (.eq (.col a) (.col b))).eval r =
      (Pred.neg (.eq (.col c) (.col d))).eval r := by
  have ha := canonicalCol_eval pairs r hp a
  have hb := canonicalCol_eval pairs r hp b
  have hc := canonicalCol_eval pairs r hp c
  have hd := canonicalCol_eval pairs r hp d
  unfold canonicalNeqKey at hkey
  dsimp only at hkey
  split at hkey <;> split at hkey <;>
    simp only [Prod.mk.injEq] at hkey <;>
    rcases hkey with ⟨h1, h2⟩
  · simp only [Pred.eval, Expr.eval, ← ha, ← hb, ← hc, ← hd, h1, h2]
  · simp only [Pred.eval, Expr.eval, ← ha, ← hb, ← hc, ← hd, h1, h2]
    rw [sqlEq_comm]
  · simp only [Pred.eval, Expr.eval, ← ha, ← hb, ← hc, ← hd, h1, h2]
    rw [sqlEq_comm]
  · simp only [Pred.eval, Expr.eval, ← ha, ← hb, ← hc, ← hd, h1, h2]

private theorem dedupNeqLoop_subset (pairs : List (Nat × Nat)) :
    ∀ (seen : List (Nat × Nat)) (xs : List Pred) (q : Pred),
      q ∈ dedupNeqLoop pairs seen xs → q ∈ xs
  | _, [], _, h => by simp [dedupNeqLoop] at h
  | seen, x :: rest, q, h => by
    unfold dedupNeqLoop at h
    cases hneq : neqCols? x with
    | none =>
      rw [hneq] at h
      simp only [List.mem_cons] at h ⊢
      rcases h with rfl | hr
      · exact Or.inl rfl
      · exact Or.inr (dedupNeqLoop_subset pairs seen rest q hr)
    | some ab =>
      rw [hneq] at h
      dsimp only at h
      split at h
      · exact List.mem_cons_of_mem x (dedupNeqLoop_subset pairs seen rest q h)
      · simp only [List.mem_cons] at h ⊢
        rcases h with rfl | hr
        · exact Or.inl rfl
        · exact Or.inr (dedupNeqLoop_subset pairs _ rest q hr)

private theorem dedupNeqLoop_keeps_nonNeq (pairs : List (Nat × Nat)) :
    ∀ (seen : List (Nat × Nat)) (xs : List Pred) (q : Pred),
      q ∈ xs → neqCols? q = none → q ∈ dedupNeqLoop pairs seen xs
  | _, [], _, hq, _ => by cases hq
  | seen, x :: rest, q, hq, hnone => by
    unfold dedupNeqLoop
    simp only [List.mem_cons] at hq
    rcases hq with rfl | hr
    · rw [hnone]
      simp
    · cases hneq : neqCols? x with
      | none =>
        exact List.mem_cons_of_mem x (dedupNeqLoop_keeps_nonNeq pairs seen rest q hr hnone)
      | some ab =>
        dsimp only
        split
        · exact dedupNeqLoop_keeps_nonNeq pairs seen rest q hr hnone
        · exact List.mem_cons_of_mem x (dedupNeqLoop_keeps_nonNeq pairs _ rest q hr hnone)

private theorem colEqPairs_sound_of_dedup (cs : List Pred) (r : Row)
    (hkept : ∀ q ∈ dedupNeqLoop (colEqPairs cs) [] cs, test q r = true) :
    ∀ pair ∈ colEqPairs cs, Row.atCol r pair.1 = Row.atCol r pair.2 := by
  intro pair hpair
  simp only [colEqPairs, List.mem_flatMap] at hpair
  rcases hpair with ⟨c, hc, hmem⟩
  cases c with
  | eq a b =>
    cases a with
    | col i =>
      cases b with
      | col j =>
        have hinc : Pred.eq (.col i) (.col j) ∈ dedupNeqLoop (colEqPairs cs) [] cs :=
          dedupNeqLoop_keeps_nonNeq _ [] cs _ hc rfl
        have htr := (test_eq_true_iff _ r).mp (hkept _ hinc)
        have heq := ((Pred.eq_spec r (.col i) (.col j)).mp htr).2
        dsimp only at hmem
        split at hmem
        · cases hmem
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with rfl | rfl
          · exact heq
          · exact heq.symm
      | _ => simp at hmem
    | _ => simp at hmem
  | notDistinct a b =>
    cases a with
    | col i =>
      cases b with
      | col j =>
        have hinc : Pred.notDistinct (.col i) (.col j) ∈ dedupNeqLoop (colEqPairs cs) [] cs :=
          dedupNeqLoop_keeps_nonNeq _ [] cs _ hc rfl
        have htr := (test_eq_true_iff _ r).mp (hkept _ hinc)
        have heq : Row.atCol r i = Row.atCol r j := by
          simpa [Pred.eval, Expr.eval] using htr
        dsimp only at hmem
        split at hmem
        · cases hmem
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with rfl | rfl
          · exact heq
          · exact heq.symm
      | _ => simp at hmem
    | _ => simp at hmem
  | _ => simp at hmem

private theorem neqCols?_spec {q : Pred} {a b : Nat} (h : neqCols? q = some (a, b)) :
    q = .neg (.eq (.col a) (.col b)) := by
  cases q with
  | neg p =>
    cases p with
    | eq x y =>
      cases x with
      | col i =>
        cases y with
        | col j =>
          simp only [neqCols?, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          rfl
        | _ => simp [neqCols?] at h
      | _ => simp [neqCols?] at h
    | _ => simp [neqCols?] at h
  | _ => simp [neqCols?] at h

private theorem dedupNeqLoop_complete (pairs : List (Nat × Nat)) (r : Row)
    (hp : ∀ pair ∈ pairs, Row.atCol r pair.1 = Row.atCol r pair.2) :
    ∀ (seen : List (Nat × Nat)) (xs : List Pred),
      (∀ k ∈ seen, ∃ a b, canonicalNeqKey pairs a b = k ∧
        test (.neg (.eq (.col a) (.col b))) r = true) →
      (∀ q ∈ dedupNeqLoop pairs seen xs, test q r = true) →
      ∀ q ∈ xs, test q r = true
  | _, [], _, _, _, hq => by cases hq
  | seen, x :: rest, hseen, hkept, q, hq => by
    unfold dedupNeqLoop at hkept
    simp only [List.mem_cons] at hq
    cases hneq : neqCols? x with
    | none =>
      rw [hneq] at hkept
      rcases hq with rfl | hr
      · exact hkept q (by simp)
      · exact dedupNeqLoop_complete pairs r hp seen rest hseen
          (fun y hy => hkept y (List.mem_cons_of_mem x hy)) q hr
    | some ab =>
      rcases ab with ⟨a, b⟩
      rw [hneq] at hkept
      dsimp only at hkept
      have hx : x = .neg (.eq (.col a) (.col b)) := neqCols?_spec hneq
      split at hkept
      · next hcont =>
        rcases hq with rfl | hr
        · have hmem : canonicalNeqKey pairs a b ∈ seen := by
            simpa [List.contains_eq_mem] using hcont
          obtain ⟨c, d, hkey, hcd⟩ := hseen _ hmem
          have heval := canonicalNeqKey_eval pairs r hp a b c d hkey.symm
          rw [hx, test, heval]
          exact hcd
        · exact dedupNeqLoop_complete pairs r hp seen rest hseen hkept q hr
      · rcases hq with rfl | hr
        · exact hkept q (by simp)
        · have hxt : test (.neg (.eq (.col a) (.col b))) r = true := by
            rw [← hx]
            exact hkept x (by simp)
          have hseen' : ∀ k ∈ canonicalNeqKey pairs a b :: seen,
              ∃ c d, canonicalNeqKey pairs c d = k ∧
                test (.neg (.eq (.col c) (.col d))) r = true := by
            intro k hk
            simp only [List.mem_cons] at hk
            rcases hk with rfl | hk
            · exact ⟨a, b, rfl, hxt⟩
            · exact hseen k hk
          exact dedupNeqLoop_complete pairs r hp _ rest hseen'
            (fun y hy => hkept y (List.mem_cons_of_mem x hy)) q hr

theorem dedupJoinIneqs_test (p : Pred) (r : Row) :
    test (dedupJoinIneqs p) r = test p r := by
  unfold dedupJoinIneqs
  dsimp only
  split
  · rw [Pred.test_ofConjuncts, ← Pred.test_conjuncts]
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true]
    constructor
    · intro hkept
      have hp := colEqPairs_sound_of_dedup p.conjuncts r hkept
      exact dedupNeqLoop_complete (colEqPairs p.conjuncts) r hp [] p.conjuncts
        (fun _ h => by cases h) hkept
    · intro hall q hq
      exact hall q (dedupNeqLoop_subset _ [] p.conjuncts q hq)
  · rfl

theorem joinRows_dedupJoinIneqs (k : JoinKind) (p : Pred) (l r : Table) :
    joinRows k (dedupJoinIneqs p) l r = joinRows k p l r := by
  have hfun : test (dedupJoinIneqs p) = test p := funext (dedupJoinIneqs_test p)
  cases k <;> simp only [joinRows, hfun]

/-- Each iteration of the deduplication loop preserves predicate acceptance. -/
theorem dedupJoinIneqsLoop_test (n : Nat) (p : Pred) (r : Row) :
    test (dedupJoinIneqsLoop n p) r = test p r := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    unfold dedupJoinIneqsLoop
    dsimp only
    split
    · next h => rw [h]
    · exact (ih (dedupJoinIneqs p)).trans (dedupJoinIneqs_test p r)

/-- Full equivalence-class deduplication preserves predicate acceptance under 3-valued
NULL semantics. -/
theorem dedupJoinIneqsFix_test (p : Pred) (r : Row) :
    test (dedupJoinIneqsFix p) r = test p r :=
  dedupJoinIneqsLoop_test _ p r

theorem joinRows_dedupJoinIneqsFix (k : JoinKind) (p : Pred) (l r : Table) :
    joinRows k (dedupJoinIneqsFix p) l r = joinRows k p l r := by
  have hfun : test (dedupJoinIneqsFix p) = test p := funext (dedupJoinIneqsFix_test p)
  cases k <;> simp only [joinRows, hfun]

/-- **Equivalence-Class Join Inequality Deduplication (`stream.eq-class-neq-dedup`)**:
Within a `.join` node's `ON` conjunction, eliminates duplicate negated column equalities
modulo sibling column equalities (transitivity/symmetry) and swapped operands, with full
3-valued NULL soundness across all join kinds. -/
def eqClassNeqDedupExpansion : Expansion where
  apply _ n :=
    match n with
    | .join k p i j => .keep (.join k (dedupJoinIneqsFix p) i j)
    | _ => .keep n
  sound := by
    intro db g n
    cases n with
    | join k p i j =>
      simp only [Replacement.result, Node.exec]
      exact joinRows_dedupJoinIneqsFix k p _ _
    | _ => rfl

end SummonDB.Rules.Stream

namespace SummonDB.DAG

/-- Certified topic rule for `stream.eq-class-neq-dedup` (exploration phase, priority 45). -/
def InequalityTopicRule : Rule :=
  .ofExpansion
    ⟨"stream.eq-class-neq-dedup", "stream", [.explore], 45,
      fun | .join _ (.and ..) _ _ => true | _ => false⟩
    Rules.Stream.eqClassNeqDedupExpansion

end SummonDB.DAG
