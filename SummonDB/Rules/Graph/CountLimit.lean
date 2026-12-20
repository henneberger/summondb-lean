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

/-- Matches `WHERE COUNT(*) > k` against column 0 for a non-negative integer literal `k`. -/
def countGtThreshold? : Pred → Option Nat
  | .gt (.col 0) (.lit c) => natLit? c
  | _ => none

theorem countGtThreshold?_test {p : Pred} {k : Nat} (hp : countGtThreshold? p = some k) (n : Nat) :
    test p [Cell.num (n : ℚ)] = decide (k < n) := by
  cases p with
  | gt a b =>
    cases a with
    | col i =>
      cases i with
      | zero =>
        cases b with
        | lit c =>
          simp only [countGtThreshold?] at hp
          have hc := natLit?_eq_some hp
          subst hc
          simp only [test, Pred.eval, Expr.eval, Row.atCol, List.getElem?_cons_zero,
            Option.getD_some, Cell.sqlGt, Cell.compare?, Cell.num, Option.map_some,
            Truth.accept]
          by_cases hlt : n < k
          · have hq : (n : ℚ) < (k : ℚ) := Nat.cast_lt.mpr hlt
            have hkn : ¬ k < n := by omega
            simp [hq, hkn]
          · have hnq : ¬ (n : ℚ) < (k : ℚ) := fun h => hlt (Nat.cast_lt.mp h)
            by_cases heq : n = k
            · subst heq
              simp
            · have hneq : (n : ℚ) ≠ (k : ℚ) := fun h => heq (Nat.cast_inj.mp h)
              have hkn : k < n := by omega
              simp [hnq, hneq, heq, hkn]
        | _ => simp [countGtThreshold?] at hp
      | succ _ => simp [countGtThreshold?] at hp
    | _ => simp [countGtThreshold?] at hp
  | _ => simp [countGtThreshold?] at hp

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

/-- Core semantic soundness lemma: for a global unfiltered single `COUNT(*)` filtered by
    `COUNT(*) > k` and followed by a constant-only projection, inserting `LIMIT (k + 1)`
    before the aggregate preserves exact output rows and multiplicities. -/
theorem limitBeforeCount_sound {spec : Grouping} {p : Pred} {es : List Expr} {k : Nat}
    (hspec : isGlobalUnfilteredCount spec = true)
    (hp : countGtThreshold? p = some k)
    (hes : es.all isConstExpr = true)
    (t : Table) :
    ((spec.run (t.take (k + 1))).filter (test p)).map (SummonDB.project es) =
      ((spec.run t).filter (test p)).map (SummonDB.project es) := by
  rw [isGlobalUnfilteredCount_run hspec (t.take (k + 1)), isGlobalUnfilteredCount_run hspec t]
  simp only [List.filter_cons, List.filter_nil]
  rw [countGtThreshold?_test hp (t.take (k + 1)).length, countGtThreshold?_test hp t.length]
  have htake : decide (k < (t.take (k + 1)).length) = decide (k < t.length) := by
    rw [List.length_take]
    by_cases h : k < t.length
    · have h1 : k < min (k + 1) t.length := by omega
      simp [h, h1]
    · have h1 : ¬ k < min (k + 1) t.length := by omega
      simp [h, h1]
  rw [htake]
  by_cases h : k < t.length
  · simp only [h, decide_true, ↓reduceIte, List.map_cons, List.map_nil]
    rw [project_const_eq hes]
  · simp [h]

/-- Certified `Expansion` for `graph.limit-before-count`: inserts `LIMIT (k + 1)`
    (`.sort [] 0 (some (k + 1))`) before a global unfiltered single `COUNT(*)` aggregate
    when filtered by `COUNT(*) > k` and followed by a constant-only projection
    (either `.project` over `.filter` over `.aggregate`, or `.calc` over `.aggregate`),
    guarded against repeated insertion via `alreadyLimited`. -/
def countLimitExpansion : Expansion where
  apply g n := match n with
    | .project es f =>
      if es.all isConstExpr then
        match prior g f with
        | .filter p agg =>
          match countGtThreshold? p with
          | some k =>
            match prior g agg with
            | .aggregate spec src =>
              if isGlobalUnfilteredCount spec && !alreadyLimited (prior g src) (k + 1) then
                ⟨[.project es 0, .filter p 0, .aggregate spec 0,
                  .sort [] 0 (some (k + 1)) src], 0⟩
              else .keep n
            | _ => .keep n
          | none => .keep n
        | _ => .keep n
      else .keep n
    | .calc p es agg =>
      if es.all isConstExpr then
        match countGtThreshold? p with
        | some k =>
          match prior g agg with
          | .aggregate spec src =>
            if isGlobalUnfilteredCount spec && !alreadyLimited (prior g src) (k + 1) then
              ⟨[.calc p es 0, .aggregate spec 0, .sort [] 0 (some (k + 1)) src], 0⟩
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
          · next k hp =>
            split
            · next spec src hagg =>
              split
              · next hcond =>
                have hspec : isGlobalUnfilteredCount spec = true :=
                  (Bool.and_eq_true _ _ ▸ hcond).1
                change ((spec.run (limitRows (some (k + 1))
                    ((orderRows [] (read (tables db g) src)).drop 0))).filter (test p)).map
                    (SummonDB.project es) =
                  (read (tables db g) f).map (SummonDB.project es)
                rw [← prior_exec db g f, hf]
                change ((spec.run ((read (tables db g) src).take (k + 1))).filter (test p)).map
                    (SummonDB.project es) =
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
        · next k hp =>
          split
          · next spec src hagg =>
            split
            · next hcond =>
              have hspec : isGlobalUnfilteredCount spec = true :=
                (Bool.and_eq_true _ _ ▸ hcond).1
              change ((spec.run (limitRows (some (k + 1))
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

/-- Guard theorem: `countLimitExpansion` does not re-insert when the aggregate input is
    already capped to at most `k + 1` rows (project-over-filter-over-aggregate form). -/
theorem countLimitExpansion_no_repeat_project (g : Graph) (es : List Expr) (f p_agg src : Nat)
    (p : Pred) (spec : Grouping) (k : Nat)
    (hf : prior g f = .filter p p_agg)
    (hagg : prior g p_agg = .aggregate spec src)
    (hp : countGtThreshold? p = some k)
    (hlim : alreadyLimited (prior g src) (k + 1) = true) :
    countLimitExpansion.apply g (.project es f) = .keep (.project es f) := by
  simp [countLimitExpansion, hf, hagg, hp, hlim]

/-- Guard theorem: `countLimitExpansion` does not re-insert when the aggregate input is
    already capped to at most `k + 1` rows (calc-over-aggregate form). -/
theorem countLimitExpansion_no_repeat_calc (g : Graph) (p : Pred) (es : List Expr)
    (agg src : Nat) (spec : Grouping) (k : Nat)
    (hagg : prior g agg = .aggregate spec src)
    (hp : countGtThreshold? p = some k)
    (hlim : alreadyLimited (prior g src) (k + 1) = true) :
    countLimitExpansion.apply g (.calc p es agg) = .keep (.calc p es agg) := by
  simp [countLimitExpansion, hagg, hp, hlim]

/-- Certified `Rule` for `graph.limit-before-count`: inserts `LIMIT (k + 1)` before
    global unfiltered single `COUNT(*)` when filtered by `COUNT(*) > k` and only constant
    outputs are projected. -/
def CountLimitTopicRule : Rule :=
  .ofExpansion
    ⟨"graph.limit-before-count", "graph", [.explore], 45,
      fun | .project .. | .calc .. => true | _ => false⟩
    countLimitExpansion

end SummonDB.DAG
