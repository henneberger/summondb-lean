import SummonDB.Rewrite.Registry.Core

namespace SummonDB.DAG

/-- Returns `true` when `e` does not reference any input column. -/
def isConstExpr : Expr → Bool
  | .lit _ => true
  | .col _ => false
  | .abs x => isConstExpr x
  | .add a b | .mul a b | .call _ a b => isConstExpr a && isConstExpr b

theorem isConstExpr_eval_eq {e : Expr} (h : isConstExpr e = true) (r₁ r₂ : Row) :
    e.eval r₁ = e.eval r₂ := by
  induction e with
  | lit _ => rfl
  | col _ => simp [isConstExpr] at h
  | abs x ih =>
    simp only [isConstExpr] at h
    simp [Expr.eval, ih h]
  | add a b iha ihb =>
    simp only [isConstExpr, Bool.and_eq_true] at h
    simp [Expr.eval, iha h.1, ihb h.2]
  | call builtin a b iha ihb =>
    simp only [isConstExpr, Bool.and_eq_true] at h
    simp [Expr.eval, iha h.1, ihb h.2]
  | mul a b iha ihb =>
    simp only [isConstExpr, Bool.and_eq_true] at h
    simp [Expr.eval, iha h.1, ihb h.2]

theorem project_const_eq {es : List Expr} (h : es.all isConstExpr = true) (r₁ r₂ : Row) :
    SummonDB.project es r₁ = SummonDB.project es r₂ := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [SummonDB.project, List.map_cons, isConstExpr_eval_eq h.1 r₁ r₂]
    exact congrArg _ (ih h.2)

/-- Extracts a non-negative integer literal from a `Cell`. -/
def natLit? : Cell → Option Nat
  | .scalar (.num q) =>
    if q.den = 1 && 0 ≤ q.num then some q.num.toNat else none
  | _ => none

theorem natLit?_eq_some {c : Cell} {k : Nat} (h : natLit? c = some k) :
    c = Cell.num (k : ℚ) := by
  cases c with
  | scalar a =>
    cases a with
    | num q =>
      simp only [natLit?, Bool.and_eq_true, decide_eq_true_eq] at h
      split at h
      · next hq =>
        cases h
        rcases hq with ⟨hden, hnonneg⟩
        have hqeq : q = ((q.num.toNat : Nat) : ℚ) := by
          have hdiv := q.num_div_den
          rw [hden] at hdiv
          simp only [Nat.cast_one, div_one] at hdiv
          rw [← hdiv]
          have hzn : (q.num.toNat : Int) = q.num := Int.toNat_of_nonneg hnonneg
          exact_mod_cast hzn.symm
        simpa [Cell.num] using hqeq
      · cases h
    | _ => simp [natLit?] at h
  | _ => simp [natLit?] at h

/-- Normalized comparison direction over a non-negative integer count threshold. -/
inductive CountOp where
  | gt (k : Nat)
  | ge (k : Nat)
  | lt (k : Nat)
  | le (k : Nat)
  deriving DecidableEq, Repr, Hashable

/-- Matches a single-threshold comparison on the aggregate output column 0:
    `COUNT(*) > k`, `COUNT(*) >= k`, `COUNT(*) < k`, `COUNT(*) <= k`. -/
def countCompare? : Pred → Option CountOp
  | .gt (.col 0) (.lit c) => match natLit? c with | some k => some (.gt k) | none => none
  | .neg (.gt (.col 0) (.lit c)) =>
    match natLit? c with
    | some k => if 0 < k then some (.ge k) else none
    | none => none
  | .gt (.lit c) (.col 0) => match natLit? c with | some k => some (.lt k) | none => none
  | .neg (.gt (.lit c) (.col 0)) =>
    match natLit? c with
    | some k => if 0 < k then some (.le (k - 1)) else none
    | none => none
  | _ => none

/-- The `COUNT(*) > k` shape used by the legacy applicability predicate. -/
def countGtThreshold? (p : Pred) : Option Nat :=
  match countCompare? p with
  | some (.gt k) => some k
  | _ => none

/-- The `LIMIT` value inserted below the aggregate: rows past this bound cannot change
    the truth value of the comparison. -/
def CountOp.limit : CountOp → Nat
  | .gt k => k + 1
  | .ge k => if k = 0 then 0 else k
  | .lt k => k
  | .le k => k + 1

/-- Truth value of the comparison at the count `n`. -/
def CountOp.countAt (op : CountOp) (n : Nat) : Bool :=
  match op with
  | .gt k => decide (k < n)
  | .ge k => decide (k ≤ n)
  | .lt k => decide (n < k)
  | .le k => decide (n ≤ k)

/-- Clamping a count at `op.limit` preserves the truth of the comparison. -/
theorem CountOp.countAt_clamp (op : CountOp) (n : Nat) :
    op.countAt (min n (op.limit + 1)) = op.countAt n := by
  cases op with
  | gt k =>
    simp only [CountOp.limit, CountOp.countAt]
    by_cases h : k < n
    · have h1 : k < min n (k + 1 + 1) := by omega
      simp [h, h1]
    · have h1 : ¬ k < min n (k + 1 + 1) := by omega
      simp [h, h1]
  | ge k =>
    simp only [CountOp.limit, CountOp.countAt]
    by_cases hk : k = 0
    · subst hk
      simp [CountOp.countAt]
    · by_cases h : k ≤ n
      · have h1 : k ≤ min n (k + 1) := by omega
        simp [hk, h, h1]
      · have h1 : ¬ k ≤ min n (k + 1) := by omega
        simp [hk, h, h1]
  | lt k =>
    simp only [CountOp.limit, CountOp.countAt]
    by_cases h : n < k
    · have h1 : min n (k + 1) < k := by omega
      simp [h, h1]
    · have h1 : ¬ min n (k + 1) < k := by omega
      simp [h, h1]
  | le k =>
    simp only [CountOp.limit, CountOp.countAt]
    by_cases h : n ≤ k
    · have h1 : min n (k + 1 + 1) ≤ k := by omega
      simp [h, h1]
    · have h1 : ¬ min n (k + 1 + 1) ≤ k := by omega
      simp [h, h1]

/-- Truncating an input table at `op.limit` preserves the comparison's truth value at the
    aggregate output count. -/
theorem CountOp.countAt_take (op : CountOp) (t : Table) :
    op.countAt (t.take op.limit).length = op.countAt t.length := by
  rw [List.length_take]
  have h : min t.length op.limit = min t.length (op.limit + 1) := by omega
  rw [h]
  exact op.countAt_clamp t.length

/-- `test p` on a single-cell row holding count `n` equals `op.countAt n`. -/
theorem CountOp.countAt_eq_test (op : CountOp) (p : Pred)
    (hp : countCompare? p = some op) (n : Nat) : test p [Cell.num (n : ℚ)] = op.countAt n := by
  cases op with
  | gt k =>
    cases p with
    | gt a b =>
      cases a with
      | col i =>
        cases i with
        | zero =>
          cases b with
          | lit c =>
            simp only [countCompare?] at hp
            split at hp
            · next k' hk =>
              cases hp
              have hc := natLit?_eq_some hk
              subst hc
              simp only [CountOp.countAt, test, Pred.eval, Expr.eval, Row.atCol,
                List.getElem?_cons_zero, Option.getD_some, Cell.sqlGt, Cell.compare?,
                Cell.num, Option.map_some, Truth.accept]
              by_cases hlt : n < k'
              · have hq : (n : ℚ) < (k' : ℚ) := Nat.cast_lt.mpr hlt
                have hkn : ¬ k' < n := by omega
                simp [hq, hkn]
              · have hnq : ¬ (n : ℚ) < (k' : ℚ) := fun h => hlt (Nat.cast_lt.mp h)
                by_cases heq : n = k'
                · subst heq
                  simp
                · have hneq : (n : ℚ) ≠ (k' : ℚ) := fun h => heq (Nat.cast_inj.mp h)
                  have hkn : k' < n := by omega
                  simp [hnq, hneq, heq, hkn]
            · cases hp
          | _ => simp [countCompare?] at hp
        | succ _ => simp [countCompare?] at hp
      | _ => simp [countCompare?] at hp
    | _ => simp [countCompare?] at hp
  | ge k =>
    cases p with
    | neg q =>
      cases q with
      | gt a b =>
        cases a with
        | col i =>
          cases i with
          | zero =>
            cases b with
            | lit c =>
              simp only [countCompare?] at hp
              split at hp
              · next k' hk =>
                split at hp
                · next hkpos =>
                  cases hp
                  have hc := natLit?_eq_some hk
                  subst hc
                  simp only [CountOp.countAt, test, Pred.eval, Expr.eval, Row.atCol,
                    Truth.accept, Truth.neg, List.getElem?_cons_zero, Option.getD_some,
                    Cell.sqlGt, Cell.compare?, Cell.num, Option.map_some]
                  by_cases hlt : n < k'
                  · have hq : (n : ℚ) < (k' : ℚ) := Nat.cast_lt.mpr hlt
                    have hkn : ¬ k' ≤ n := by omega
                    simp [hq, hlt, hkn]
                  · have hnq : ¬ (n : ℚ) < (k' : ℚ) := fun h => hlt (Nat.cast_lt.mp h)
                    by_cases heq : n = k'
                    · subst heq
                      simp
                    · have hneq : (n : ℚ) ≠ (k' : ℚ) := fun h => heq (Nat.cast_inj.mp h)
                      have hkn : k' < n := by omega
                      have hle : k' ≤ n := by omega
                      simp [hnq, hneq, heq, hkn, hle]
                · cases hp
              · cases hp
            | _ => simp [countCompare?] at hp
          | succ _ => simp [countCompare?] at hp
        | _ => simp [countCompare?] at hp
      | _ => simp [countCompare?] at hp
    | _ => simp [countCompare?] at hp
  | lt k =>
    cases p with
    | gt a b =>
      cases a with
      | lit c =>
        cases b with
        | col i =>
          cases i with
          | zero =>
            simp only [countCompare?] at hp
            split at hp
            · next k' hk =>
              cases hp
              have hc := natLit?_eq_some hk
              subst hc
              simp only [CountOp.countAt, test, Pred.eval, Expr.eval, Row.atCol,
                List.getElem?_cons_zero, Option.getD_some, Cell.sqlGt, Cell.compare?,
                Cell.num, Option.map_some, Truth.accept]
              by_cases hlt : n < k'
              · have hq : (n : ℚ) < (k' : ℚ) := Nat.cast_lt.mpr hlt
                simp [hq, hlt]
              · have hnq : ¬ (n : ℚ) < (k' : ℚ) := fun h => hlt (Nat.cast_lt.mp h)
                by_cases heq : n = k'
                · subst heq
                  simp
                · have hneq : (n : ℚ) ≠ (k' : ℚ) := fun h => heq (Nat.cast_inj.mp h)
                  have hkn : k' < n := by omega
                  simp [hnq, hneq, heq, hkn]
            · cases hp
          | succ _ => simp [countCompare?] at hp
        | _ => simp [countCompare?] at hp
      | _ => simp [countCompare?] at hp
    | _ => simp [countCompare?] at hp
  | le k =>
    cases p with
    | neg q =>
      cases q with
      | gt a b =>
        cases a with
        | lit c =>
          cases b with
          | col i =>
            cases i with
            | zero =>
              simp only [countCompare?] at hp
              split at hp
              · next k' hk =>
                split at hp
                · next _
                  cases hp
                  have hc := natLit?_eq_some hk
                  subst hc
                  simp only [test, Pred.eval, Expr.eval, Row.atCol, Truth.accept, Truth.neg,
                    List.getElem?_cons_zero, Option.getD_some, Cell.sqlGt, Cell.compare?,
                    Cell.num, Option.map_some]
                  by_cases hlt : n < k'
                  · have hq : (n : ℚ) < (k' : ℚ) := Nat.cast_lt.mpr hlt
                    have hle : n ≤ k' := by omega
                    simp [hq, hlt, hle, CountOp.countAt]
                  · have hnq : ¬ (n : ℚ) < (k' : ℚ) := fun h => hlt (Nat.cast_lt.mp h)
                    by_cases heq : n = k'
                    · subst heq
                      simp [CountOp.countAt]
                    · have hneq : (n : ℚ) ≠ (k' : ℚ) := fun h => heq (Nat.cast_inj.mp h)
                      have hkn : k' < n := by omega
                      have hle : ¬ (n ≤ k') := by omega
                      simp [hnq, hneq, heq, hkn, hle, CountOp.countAt]
                · cases hp
              · cases hp
            | succ _ => simp [countCompare?] at hp
          | _ => simp [countCompare?] at hp
        | _ => simp [countCompare?] at hp
      | _ => simp [countCompare?] at hp
    | _ => simp [countCompare?] at hp

/-- Clamping `t` to its first `op.limit` rows preserves the comparison's truth at the
    aggregate output count. -/
theorem CountOp.test_take (op : CountOp) (p : Pred)
    (hp : countCompare? p = some op) (t : Table) :
    test p [Cell.num ((t.take op.limit).length : ℚ)] =
      test p [Cell.num (t.length : ℚ)] := by
  rw [op.countAt_eq_test p hp, op.countAt_eq_test p hp]
  exact op.countAt_take t

/-- Checks whether `spec` is a global, unfiltered, non-distinct single `COUNT(*)` aggregate. -/
def isGlobalUnfilteredCount (spec : Grouping) : Bool :=
  spec.keys.isEmpty &&
  spec.sets.isNone &&
  match spec.calls with
  | [call] =>
    call.fn == .count &&
    !call.distinct &&
    call.filter == .const true &&
    call.order.isEmpty
  | _ => false

theorem isGlobalUnfilteredCount_run {spec : Grouping} (h : isGlobalUnfilteredCount spec = true)
    (t : Table) : spec.run t = [[Cell.num (t.length : ℚ)]] := by
  cases spec with
  | mk keys sets calls =>
    simp only [isGlobalUnfilteredCount, Bool.and_eq_true] at h
    rcases h with ⟨⟨hkeys, hsets⟩, hcalls⟩
    have hk : keys = [] := List.isEmpty_iff.mp hkeys
    have hs : sets = none := Option.isNone_iff_eq_none.mp hsets
    subst hk hs
    cases calls with
    | nil => simp at hcalls
    | cons call rest =>
      cases rest with
      | nil =>
        cases call with
        | mk fn distinct filter order =>
          simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hcalls
          rcases hcalls with ⟨⟨⟨hfn, hdist⟩, hfilt⟩, hord⟩
          have ho : order = [] := List.isEmpty_iff.mp hord
          subst hfn hdist hfilt ho
          have hft : t.filter (test (.const true)) = t := by
            apply List.filter_eq_self.mpr
            intro _ _
            rfl
          simp [Grouping.run, AggCall.run, Aggregate.eval, SummonDB.count, orderRows, hft,
            SummonDB.project]
      | cons _ _ => simp at hcalls

/-- Guard against repeated insertion: `true` if `n` already caps rows to at most `limit`. -/
def alreadyLimited (n : Node) (limit : Nat) : Bool :=
  match n with
  | .sort _ _ (some m) _ => decide (m ≤ limit)
  | _ => false

/-- Generic semantic kernel: a global unfiltered single `COUNT(*)` compared against a
    constant threshold accepts or rejects every input row-count independently of the
    data, so truncating the aggregate input at `op.limit` (rows past which the comparison
    cannot change) preserves exact output rows and multiplicities. -/
theorem limitBeforeCount_sound {spec : Grouping} {p : Pred} {es : List Expr} {op : CountOp}
    (hspec : isGlobalUnfilteredCount spec = true)
    (hp : countCompare? p = some op)
    (hes : es.all isConstExpr = true)
    (t : Table) :
    ((spec.run (t.take op.limit)).filter (test p)).map (SummonDB.project es) =
      ((spec.run t).filter (test p)).map (SummonDB.project es) := by
  have htake : test p [Cell.num ((t.take op.limit).length : ℚ)] =
      test p [Cell.num (t.length : ℚ)] := op.test_take p hp t
  rw [isGlobalUnfilteredCount_run hspec (t.take op.limit), isGlobalUnfilteredCount_run hspec t]
  simp only [List.filter_cons, List.filter_nil]
  rw [htake]
  by_cases h : test p [Cell.num (t.length : ℚ)] = true
  · simp only [h, ↓reduceIte, List.map_cons, List.map_nil]
    rw [project_const_eq hes]
  · simp [h]

/-- Certified `Expansion` for `graph.limit-before-count`: inserts `LIMIT (op.limit)`
    before a global unfiltered single `COUNT(*)` aggregate compared against a constant
    threshold, in the two supported shapes (`.project` over `.filter` over `.aggregate`,
    or `.calc` over `.aggregate`), guarded against repeated insertion by `alreadyLimited`. -/
def countLimitExpansion : Expansion where
  apply g n := match n with
    | .project es f =>
      if es.all isConstExpr then
        match prior g f with
        | .filter p agg =>
          match countCompare? p with
          | some op =>
            match prior g agg with
            | .aggregate spec src =>
              if isGlobalUnfilteredCount spec && !alreadyLimited (prior g src) op.limit then
                ⟨[.project es 0, .filter p 0, .aggregate spec 0,
                  .sort [] 0 (some op.limit) src], 0⟩
              else .keep n
            | _ => .keep n
          | none => .keep n
        | _ => .keep n
      else .keep n
    | .calc p es agg =>
      if es.all isConstExpr then
        match countCompare? p with
        | some op =>
          match prior g agg with
          | .aggregate spec src =>
            if isGlobalUnfilteredCount spec && !alreadyLimited (prior g src) op.limit then
              ⟨[.calc p es 0, .aggregate spec 0, .sort [] 0 (some op.limit) src], 0⟩
            else .keep n
          | _ => .keep n
        | none => .keep n
      else .keep n
    | _ => .keep n
  sound db g n := by
    cases n with
    | project es f =>
      dsimp only
      split
      · next hes =>
        split
        · next p agg hf =>
          split
          · next op hp =>
            split
            · next spec src hagg =>
              split
              · next hcond =>
                have hspec : isGlobalUnfilteredCount spec = true :=
                  (Bool.and_eq_true _ _ ▸ hcond).1
                change ((spec.run (limitRows (some op.limit)
                    ((orderRows [] (read (tables db g) src)).drop 0))).filter (test p)).map
                    (SummonDB.project es) =
                  (read (tables db g) f).map (SummonDB.project es)
                rw [← prior_exec db g f, hf]
                change ((spec.run ((read (tables db g) src).take op.limit)).filter
                    (test p)).map (SummonDB.project es) =
                  ((read (tables db g) agg).filter (test p)).map (SummonDB.project es)
                rw [← prior_exec db g agg, hagg]
                exact limitBeforeCount_sound hspec hp hes (read (tables db g) src)
              · rfl
            · rfl
          · rfl
        · rfl
      · rfl
    | «calc» p es agg =>
      dsimp only
      split
      · next hes =>
        split
        · next op hp =>
          split
          · next spec src hagg =>
            split
            · next hcond =>
              have hspec : isGlobalUnfilteredCount spec = true :=
                (Bool.and_eq_true _ _ ▸ hcond).1
              change ((spec.run (limitRows (some op.limit)
                  ((orderRows [] (read (tables db g) src)).drop 0))).filter (test p)).map
                  (SummonDB.project es) =
                ((read (tables db g) agg).filter (test p)).map (SummonDB.project es)
              rw [← prior_exec db g agg, hagg]
              exact limitBeforeCount_sound hspec hp hes (read (tables db g) src)
            · rfl
          · rfl
        · rfl
      · rfl
    | _ => rfl

/-- Guard theorem: no re-insertion when the aggregate input is already capped (project form). -/
theorem countLimitExpansion_no_repeat_project (g : Graph) (es : List Expr) (f p_agg src : Nat)
    (p : Pred) (spec : Grouping) (op : CountOp)
    (hf : prior g f = .filter p p_agg)
    (hagg : prior g p_agg = .aggregate spec src)
    (hp : countCompare? p = some op)
    (hlim : alreadyLimited (prior g src) op.limit = true) :
    countLimitExpansion.apply g (.project es f) = .keep (.project es f) := by
  simp [countLimitExpansion, hf, hagg, hp, hlim]

/-- Guard theorem: no re-insertion when the aggregate input is already capped (calc form). -/
theorem countLimitExpansion_no_repeat_calc (g : Graph) (p : Pred) (es : List Expr)
    (agg src : Nat) (spec : Grouping) (op : CountOp)
    (hagg : prior g agg = .aggregate spec src)
    (hp : countCompare? p = some op)
    (hlim : alreadyLimited (prior g src) op.limit = true) :
    countLimitExpansion.apply g (.calc p es agg) = .keep (.calc p es agg) := by
  simp [countLimitExpansion, hagg, hp, hlim]

/-- Certified `Rule` for `graph.limit-before-count`: inserts `LIMIT (op.limit)` before a
    global unfiltered single `COUNT(*)` compared against a constant threshold. -/
def CountLimitTopicRule : Rule :=
  .ofExpansion
    ⟨"graph.limit-before-count", "graph", [.explore], 45,
      fun | .project .. | .calc .. => true | _ => false⟩
    countLimitExpansion

end SummonDB.DAG
