import SummonDB.Rewrite.Schema
import SummonDB.Metadata.Properties.Keys
import SummonDB.Semantics.Laws.Order

namespace SummonDB.DAG

/-- Compose the fetch bounds of an inner limit `f₁` followed by an outer offset `o₂` and fetch `f₂`. -/
def composeFetch (f₁ : Option Nat) (o₂ : Nat) (f₂ : Option Nat) : Option Nat :=
  match f₁, f₂ with
  | none, none => none
  | none, some n₂ => some n₂
  | some n₁, none => some (n₁ - o₂)
  | some n₁, some n₂ => some (min (n₁ - o₂) n₂)

/-- Compose adjacent unordered `(offset, fetch)` limits, canonicalizing zero fetch to `(0, some 0)`. -/
def composeLimit (o₁ : Nat) (f₁ : Option Nat) (o₂ : Nat) (f₂ : Option Nat) : Nat × Option Nat :=
  match composeFetch f₁ o₂ f₂ with
  | some 0 => (0, some 0)
  | f => (o₁ + o₂, f)

private def normLimit (o : Nat) (f : Option Nat) : Nat × Option Nat :=
  match f with
  | some 0 => (0, some 0)
  | _ => (o, f)

private theorem composeLimit_eq_norm (o₁ : Nat) (f₁ : Option Nat) (o₂ : Nat) (f₂ : Option Nat) :
    composeLimit o₁ f₁ o₂ f₂ = normLimit (o₁ + o₂) (composeFetch f₁ o₂ f₂) := by
  unfold composeLimit normLimit
  cases composeFetch f₁ o₂ f₂ with
  | none => rfl
  | some n => cases n <;> rfl

private theorem composeFetch_zero_left (o₂ : Nat) (f₂ : Option Nat) :
    composeFetch (some 0) o₂ f₂ = some 0 := by
  cases f₂ with
  | none => simp only [composeFetch, Nat.zero_sub]
  | some n₂ => simp only [composeFetch, Nat.zero_sub, Nat.zero_min]

private theorem composeFetch_zero_right (f₁ : Option Nat) (o₂ : Nat) :
    composeFetch f₁ o₂ (some 0) = some 0 := by
  cases f₁ with
  | none => rfl
  | some n₁ => simp only [composeFetch, Nat.min_zero]

private theorem composeFetch_assoc (f₁ : Option Nat) (o₂ : Nat) (f₂ : Option Nat)
    (o₃ : Nat) (f₃ : Option Nat) :
    composeFetch (composeFetch f₁ o₂ f₂) o₃ f₃ =
      composeFetch f₁ (o₂ + o₃) (composeFetch f₂ o₃ f₃) := by
  have hsub (a b c : Nat) : a - b - c = a - (b + c) := Nat.sub_sub a b c
  have hmin_sub (a b c : Nat) : min a b - c = min (a - c) (b - c) := by
    by_cases h : a ≤ b
    · rw [Nat.min_eq_left h, Nat.min_eq_left (Nat.sub_le_sub_right h c)]
    · have h' : b ≤ a := Nat.le_of_not_le h
      rw [Nat.min_eq_right h', Nat.min_eq_right (Nat.sub_le_sub_right h' c)]
  cases f₁ <;> cases f₂ <;> cases f₃ <;>
    simp only [composeFetch, hmin_sub, hsub, Nat.min_assoc]

theorem composeLimit_zero_fetch_left (o₁ o₂ : Nat) (f₂ : Option Nat) :
    composeLimit o₁ (some 0) o₂ f₂ = (0, some 0) := by
  rw [composeLimit_eq_norm, composeFetch_zero_left]; rfl

theorem composeLimit_zero_fetch_right (o₁ : Nat) (f₁ : Option Nat) (o₂ : Nat) :
    composeLimit o₁ f₁ o₂ (some 0) = (0, some 0) := by
  rw [composeLimit_eq_norm, composeFetch_zero_right]; rfl

theorem composeLimit_offset_exceeds (o₁ n₁ o₂ : Nat) (f₂ : Option Nat) (h : n₁ ≤ o₂) :
    composeLimit o₁ (some n₁) o₂ f₂ = (0, some 0) := by
  have hsub : n₁ - o₂ = 0 := Nat.sub_eq_zero_of_le h
  cases f₂ with
  | none => simp only [composeLimit, composeFetch, hsub]
  | some n₂ => simp only [composeLimit, composeFetch, hsub, Nat.zero_min]

theorem composeLimit_unbounded_left (o₁ o₂ : Nat) (f₂ : Option Nat) (h : f₂ ≠ some 0) :
    composeLimit o₁ none o₂ f₂ = (o₁ + o₂, f₂) := by
  cases f₂ with
  | none => rfl
  | some n₂ =>
    cases n₂ with
    | zero => exact absurd rfl h
    | succ k => rfl

theorem composeLimit_assoc (o₁ : Nat) (f₁ : Option Nat) (o₂ : Nat) (f₂ : Option Nat)
    (o₃ : Nat) (f₃ : Option Nat) :
    let p := composeLimit o₁ f₁ o₂ f₂
    let q := composeLimit o₂ f₂ o₃ f₃
    composeLimit p.1 p.2 o₃ f₃ = composeLimit o₁ f₁ q.1 q.2 := by
  dsimp only
  simp only [composeLimit_eq_norm]
  cases h₁ : composeFetch f₁ o₂ f₂ with
  | some n₁ =>
    cases n₁ with
    | zero =>
      change normLimit (0 + o₃) (composeFetch (some 0) o₃ f₃) = _
      rw [composeFetch_zero_left]
      cases h₂ : composeFetch f₂ o₃ f₃ with
      | some n₂ =>
        cases n₂ with
        | zero => change (0, some 0) = normLimit (o₁ + 0) (composeFetch f₁ 0 (some 0)); rw [composeFetch_zero_right]; rfl
        | succ k₂ =>
          have h := composeFetch_assoc f₁ o₂ f₂ o₃ f₃
          rw [h₁, h₂, composeFetch_zero_left] at h
          change (0, some 0) = normLimit (o₁ + (o₂ + o₃)) (composeFetch f₁ (o₂ + o₃) (some (k₂ + 1)))
          rw [← h]; rfl
      | none =>
        have h := composeFetch_assoc f₁ o₂ f₂ o₃ f₃
        rw [h₁, h₂, composeFetch_zero_left] at h
        change (0, some 0) = normLimit (o₁ + (o₂ + o₃)) (composeFetch f₁ (o₂ + o₃) none)
        rw [← h]; rfl
    | succ k₁ =>
      cases h₂ : composeFetch f₂ o₃ f₃ with
      | some n₂ =>
        cases n₂ with
        | zero =>
          have h := composeFetch_assoc f₁ o₂ f₂ o₃ f₃
          rw [h₁, h₂, composeFetch_zero_right] at h
          change normLimit (o₁ + o₂ + o₃) (composeFetch (some (k₁ + 1)) o₃ f₃) =
            normLimit (o₁ + 0) (composeFetch f₁ 0 (some 0))
          rw [h, composeFetch_zero_right]; rfl
        | succ k₂ =>
          have h := composeFetch_assoc f₁ o₂ f₂ o₃ f₃
          rw [h₁, h₂] at h
          change normLimit (o₁ + o₂ + o₃) (composeFetch (some (k₁ + 1)) o₃ f₃) =
            normLimit (o₁ + (o₂ + o₃)) (composeFetch f₁ (o₂ + o₃) (some (k₂ + 1)))
          rw [h, Nat.add_assoc]
      | none =>
        have h := composeFetch_assoc f₁ o₂ f₂ o₃ f₃
        rw [h₁, h₂] at h
        change normLimit (o₁ + o₂ + o₃) (composeFetch (some (k₁ + 1)) o₃ f₃) =
          normLimit (o₁ + (o₂ + o₃)) (composeFetch f₁ (o₂ + o₃) none)
        rw [h, Nat.add_assoc]
  | none =>
    cases h₂ : composeFetch f₂ o₃ f₃ with
    | some n₂ =>
      cases n₂ with
      | zero =>
        have h := composeFetch_assoc f₁ o₂ f₂ o₃ f₃
        rw [h₁, h₂, composeFetch_zero_right] at h
        change normLimit (o₁ + o₂ + o₃) (composeFetch none o₃ f₃) =
          normLimit (o₁ + 0) (composeFetch f₁ 0 (some 0))
        rw [h, composeFetch_zero_right]; rfl
      | succ k₂ =>
        have h := composeFetch_assoc f₁ o₂ f₂ o₃ f₃
        rw [h₁, h₂] at h
        change normLimit (o₁ + o₂ + o₃) (composeFetch none o₃ f₃) =
          normLimit (o₁ + (o₂ + o₃)) (composeFetch f₁ (o₂ + o₃) (some (k₂ + 1)))
        rw [h, Nat.add_assoc]
    | none =>
      have h := composeFetch_assoc f₁ o₂ f₂ o₃ f₃
      rw [h₁, h₂] at h
      change normLimit (o₁ + o₂ + o₃) (composeFetch none o₃ f₃) =
        normLimit (o₁ + (o₂ + o₃)) (composeFetch f₁ (o₂ + o₃) none)
      rw [h, Nat.add_assoc]

theorem limitRows_drop_limitRows (o₁ : Nat) (f₁ : Option Nat) (o₂ : Nat) (f₂ : Option Nat)
    (t : Table) :
    limitRows f₂ ((limitRows f₁ (t.drop o₁)).drop o₂) =
      limitRows (composeLimit o₁ f₁ o₂ f₂).2 (t.drop (composeLimit o₁ f₁ o₂ f₂).1) := by
  have hstep :
      limitRows f₂ ((limitRows f₁ (t.drop o₁)).drop o₂) =
        limitRows (composeFetch f₁ o₂ f₂) (t.drop (o₁ + o₂)) := by
    cases f₁ with
    | none =>
      cases f₂ with
      | none =>
        simp only [limitRows, composeFetch, List.drop_drop, Nat.add_comm]
      | some n₂ =>
        simp only [limitRows, composeFetch, List.drop_drop, Nat.add_comm]
    | some n₁ =>
      cases f₂ with
      | none =>
        simp only [limitRows, composeFetch, List.drop_take, List.drop_drop, Nat.add_comm]
      | some n₂ =>
        simp only [limitRows, composeFetch, List.drop_take, List.drop_drop, List.take_take,
          Nat.add_comm, Nat.min_comm]
  rw [hstep]
  unfold composeLimit
  cases h : composeFetch f₁ o₂ f₂ with
  | none => rfl
  | some n =>
    cases n with
    | zero => simp only [limitRows, List.take_zero]
    | succ k => rfl

private def limitFallback (o₂ : Nat) (f₂ : Option Nat) (i : Nat) : Replacement :=
  match f₂ with
  | some 0 => .keep (.sort [] 0 (some 0) i)
  | _ => .keep (.sort [] o₂ f₂ i)

/-- Rewrite a single unordered limit node `.sort [] o₂ f₂ i` relative to prior instructions `g`. -/
def composeUnorderedLimit (g : Graph) (o₂ : Nat) (f₂ : Option Nat) (i : Nat) : Replacement :=
  if o₂ == 0 && f₂.isNone then
    .bypass i
  else
    match prior g i with
    | .sort [] o₁ f₁ j =>
      let (o, f) := composeLimit o₁ f₁ o₂ f₂
      if o == 0 && f.isNone then .bypass j
      else if o == o₁ && f == f₁ then .bypass i
      else .keep (.sort [] o f j)
    | .sort (k :: ks) 0 none j =>
      .keep (.sort (k :: ks) o₂ f₂ j)
    | _ => limitFallback o₂ f₂ i

private theorem exec_sort_nil (db : DB) (get : Nat → Table) (o : Nat) (f : Option Nat) (i : Nat) :
    (Node.sort [] o f i).exec db get = limitRows f ((get i).drop o) := rfl

private theorem keep_result (db : DB) (g : Graph) (n : Node) :
    (Replacement.keep n).result db g = n.exec db (read (tables db g)) := rfl

private theorem bypass_result (db : DB) (g : Graph) (i : Nat) :
    (Replacement.bypass i).result db g = read (tables db g) i := rfl

private theorem limitFallback_sound (db : DB) (g : Graph) (o₂ : Nat) (f₂ : Option Nat) (i : Nat) :
    (limitFallback o₂ f₂ i).result db g = (Node.sort [] o₂ f₂ i).exec db (read (tables db g)) := by
  unfold limitFallback
  cases f₂ with
  | none => rfl
  | some n₂ =>
    cases n₂ with
    | zero => simp [keep_result, exec_sort_nil, limitRows]
    | succ m => rfl

private theorem composeUnorderedLimit_sound (db : DB) (g : Graph) (o₂ : Nat) (f₂ : Option Nat)
    (i : Nat) :
    (composeUnorderedLimit g o₂ f₂ i).result db g =
      (Node.sort [] o₂ f₂ i).exec db (read (tables db g)) := by
  unfold composeUnorderedLimit
  split
  · next hnoop =>
    simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at hnoop
    rcases hnoop with ⟨ho, hf⟩
    rw [bypass_result, exec_sort_nil, ho, hf]
    rfl
  · cases hp : prior g i with
    | sort ks₁ o₁ f₁ j =>
      cases ks₁ with
      | cons k ks =>
        cases o₁ with
        | zero =>
          cases f₁ with
          | none =>
            have hinner : read (tables db g) i = orderRows (k :: ks) (read (tables db g) j) := by
              rw [← prior_exec db g i, hp]
              rfl
            rw [keep_result, exec_sort_nil, hinner]
            rfl
          | some _ => exact limitFallback_sound db g o₂ f₂ i
        | succ _ => exact limitFallback_sound db g o₂ f₂ i
      | nil =>
        have hinner : read (tables db g) i = limitRows f₁ ((read (tables db g) j).drop o₁) := by
          rw [← prior_exec db g i, hp]
          rfl
        have hcomp := limitRows_drop_limitRows o₁ f₁ o₂ f₂ (read (tables db g) j)
        dsimp only
        split
        · next h0 =>
          simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at h0
          rcases h0 with ⟨ho, hf⟩
          rw [bypass_result, exec_sort_nil, hinner, hcomp, ho, hf]
          rfl
        · split
          · next hsame =>
            simp only [Bool.and_eq_true, beq_iff_eq] at hsame
            rcases hsame with ⟨ho, hf⟩
            rw [bypass_result, exec_sort_nil, hinner, hcomp, ho, hf]
          · rw [keep_result, exec_sort_nil, exec_sort_nil, hinner, hcomp]
    | _ => exact limitFallback_sound db g o₂ f₂ i

/-- Verified expansion rule composing adjacent unordered offset and fetch limits
and fusing an unordered limit/offset directly onto an unbounded ordered sort. -/
def composeLimitsRule : Expansion where
  apply g n := match n with
    | .sort [] o₂ f₂ i => composeUnorderedLimit g o₂ f₂ i
    | _ => .keep n
  sound := by
    intro db g n
    cases n with
    | sort keys o₂ f₂ i =>
      cases keys with
      | nil => exact composeUnorderedLimit_sound db g o₂ f₂ i
      | cons k ks => rfl
    | _ => rfl

/-- Verified expansion pushing a bounded unordered limit `.sort [] off (some len)` below a
`.project es` node when the projection sits directly over an ordered sort `.sort (_ :: _) ...`,
exposing the limit directly above the ordered sort so `composeLimitsRule` fuses them. -/
def limitThroughProjectRule : Expansion where
  apply g n := match n with
    | .sort [] off (some len) i =>
      match prior g i with
      | .project es j =>
        match prior g j with
        | .sort (_ :: _) _ _ _ =>
          ⟨[.project es 0, .sort [] off (some len) j], 0⟩
        | _ => .keep n
      | _ => .keep n
    | _ => .keep n
  sound := by
    intro db g n
    cases n with
    | sort keys off fetch i =>
      cases keys with
      | cons _ _ => rfl
      | nil =>
        cases fetch with
        | none => rfl
        | some len =>
          dsimp only
          cases hp : prior g i with
          | project es j =>
            dsimp only
            cases hpj : prior g j with
            | sort ks₁ o₁ f₁ k =>
              cases ks₁ with
              | nil => rfl
              | cons _ _ =>
                have hinner : read (tables db g) i = (read (tables db g) j).map (SummonDB.project es) := by
                  rw [← prior_exec db g i, hp]
                  rfl
                change (((read (tables db g) j).drop off).take len).map (SummonDB.project es) =
                  ((read (tables db g) i).drop off).take len
                rw [hinner, List.map_take, List.map_drop]
            | _ => rfl
          | _ => rfl
    | _ => rfl

/-- Single verified pass composing adjacent unordered offset and fetch limits. -/
def composeLimits : Pass := composeLimitsRule.toPass "composeLimits"

theorem composeLimits_sound (db : DB) (g : Graph) :
    eval db (composeLimits.apply g) = eval db g :=
  composeLimits.sound db g

theorem composeLimits_step_sound (db : DB) (g : Graph) :
    eval db (step composeLimits g) = eval db g :=
  step_sound composeLimits g db

theorem composeLimits_equivalent (g : Graph) :
    Equivalent (composeLimits.apply g) g :=
  fun db => composeLimits.sound db g

theorem composeLimits_step_equivalent (g : Graph) :
    Equivalent (step composeLimits g) g :=
  fun db => step_sound composeLimits g db

namespace LimitProof

private theorem shift_schema (sources : Schemas) (n : Node) (a : Option Schema)
    (xs : List (Option Schema)) :
    n.shift.schema sources (read (a :: xs)) = n.schema sources (read xs) := by
  cases n with
  | tableFunctionScan fn => cases fn <;> rfl
  | _ => rfl

private theorem prior_schema (sources : Schemas) (g : Graph) (i : Nat) (hi : i < g.length) :
    (prior g i).schema sources (read (tabulate (Node.schema sources) g)) =
      read (tabulate (Node.schema sources) g) i := by
  induction g generalizing i with
  | nil => contradiction
  | cons n g ih =>
    cases i with
    | zero =>
      rw [prior, tabulate, shift_schema]
      rfl
    | succ i =>
      rw [prior, tabulate, shift_schema, ih i (Nat.lt_of_succ_lt_succ hi), read_cons]

private theorem prior_refs_lt (g : Graph) (h : valid g = true) (i : Nat) (hi : i < g.length) :
    (prior g i).refs.all (· < g.length) = true := by
  induction g generalizing i with
  | nil => contradiction
  | cons n g ih =>
    simp only [valid, Bool.and_eq_true] at h
    rcases h with ⟨hn, hg⟩
    cases i with
    | zero =>
      simp only [prior, Node.shift, Node.refs_map, List.all_map, List.all_eq_true,
        Function.comp_apply, decide_eq_true_eq] at hn ⊢
      intro r hr
      exact Nat.succ_lt_succ (hn r hr)
    | succ i =>
      have hi' : i < g.length := Nat.lt_of_succ_lt_succ hi
      have hp := ih hg i hi'
      simp only [prior, Node.shift, Node.refs_map, List.all_map, List.all_eq_true,
        Function.comp_apply, decide_eq_true_eq] at hp ⊢
      intro r hr
      exact Nat.succ_lt_succ (hp r hr)

private theorem schema_sort_nil (sources : Schemas) (get : Nat → Option Schema)
    (o : Nat) (f : Option Nat) (i : Nat) :
    (Node.sort [] o f i).schema sources get = get i := by
  simp only [Node.schema, Schema.sortable, List.all_nil, guard, pure, Option.bind_eq_bind]
  cases get i <;> rfl

private theorem limitFallback_valid (g : Graph) (hg : valid g = true)
    (o₂ : Nat) (f₂ : Option Nat) (i : Nat) (hi : i < g.length) :
    let a := limitFallback o₂ f₂ i
    valid (a.nodes ++ g) = true ∧ a.output < (a.nodes ++ g).length := by
  have keepSort (o : Nat) (f : Option Nat) :
      valid ((Replacement.keep (.sort [] o f i)).nodes ++ g) = true ∧
        (Replacement.keep (.sort [] o f i)).output <
          ((Replacement.keep (.sort [] o f i)).nodes ++ g).length := by
    simp only [Replacement.keep, List.cons_append, List.nil_append, valid, Node.refs,
      List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq,
      List.length_cons]
    exact ⟨⟨hi, hg⟩, Nat.zero_lt_succ _⟩
  unfold limitFallback
  cases f₂ with
  | none => exact keepSort o₂ none
  | some n₂ =>
    cases n₂ with
    | zero => exact keepSort 0 (some 0)
    | succ m => exact keepSort o₂ (some (m + 1))

private theorem composeUnorderedLimit_valid (g : Graph) (hg : valid g = true)
    (o₂ : Nat) (f₂ : Option Nat) (i : Nat) (hi : i < g.length) :
    let a := composeUnorderedLimit g o₂ f₂ i
    valid (a.nodes ++ g) = true ∧ a.output < (a.nodes ++ g).length := by
  unfold composeUnorderedLimit
  split
  · simp [Replacement.bypass, hg, hi]
  · cases hp : prior g i with
    | sort ks₁ o₁ f₁ j =>
      cases ks₁ with
      | cons k ks =>
        cases o₁ with
        | zero =>
          cases f₁ with
          | none =>
            have hj : j < g.length := by
              have hpr := prior_refs_lt g hg i hi
              rw [hp] at hpr
              simpa [Node.refs] using hpr
            simp [Replacement.keep, valid, hg, hj, Node.refs]
          | some _ => exact limitFallback_valid g hg o₂ f₂ i hi
        | succ _ => exact limitFallback_valid g hg o₂ f₂ i hi
      | nil =>
        have hj : j < g.length := by
          have hpr := prior_refs_lt g hg i hi
          rw [hp] at hpr
          simpa [Node.refs] using hpr
        dsimp only
        split
        · simp [Replacement.bypass, hg, hj]
        · split
          · simp [Replacement.bypass, hg, hi]
          · simp [Replacement.keep, valid, hg, hj, Node.refs]
    | _ => exact limitFallback_valid g hg o₂ f₂ i hi

private theorem keep_schema_ok (sources : Schemas) (g : Graph) (n : Node)
    (hgs : (tabulate (Node.schema sources) g).all Option.isSome = true)
    (hns : (n.schema sources (read (tabulate (Node.schema sources) g))).isSome = true) :
    (tabulate (Node.schema sources) ((Replacement.keep n).nodes ++ g)).all Option.isSome = true ∧
      read (tabulate (Node.schema sources) ((Replacement.keep n).nodes ++ g))
        (Replacement.keep n).output =
        n.schema sources (read (tabulate (Node.schema sources) g)) := by
  refine ⟨?_, rfl⟩
  simp only [Replacement.keep, List.cons_append, List.nil_append, tabulate, List.all_cons,
    Bool.and_eq_true]
  exact ⟨hns, hgs⟩

private theorem limitFallback_schema (sources : Schemas) (g : Graph)
    (hgs : (tabulate (Node.schema sources) g).all Option.isSome = true)
    (o₂ : Nat) (f₂ : Option Nat) (i : Nat)
    (his : (read (tabulate (Node.schema sources) g) i).isSome = true) :
    let a := limitFallback o₂ f₂ i
    (tabulate (Node.schema sources) (a.nodes ++ g)).all Option.isSome = true ∧
      read (tabulate (Node.schema sources) (a.nodes ++ g)) a.output =
        read (tabulate (Node.schema sources) g) i := by
  unfold limitFallback
  split
  · simpa [schema_sort_nil] using
      keep_schema_ok sources g (.sort [] 0 (some 0) i) hgs (by rwa [schema_sort_nil])
  · simpa [schema_sort_nil] using
      keep_schema_ok sources g (.sort [] o₂ f₂ i) hgs (by rwa [schema_sort_nil])

private theorem composeUnorderedLimit_schema (sources : Schemas) (g : Graph)
    (hgs : (tabulate (Node.schema sources) g).all Option.isSome = true)
    (o₂ : Nat) (f₂ : Option Nat) (i : Nat) (hi : i < g.length)
    (his : (read (tabulate (Node.schema sources) g) i).isSome = true) :
    let a := composeUnorderedLimit g o₂ f₂ i
    (tabulate (Node.schema sources) (a.nodes ++ g)).all Option.isSome = true ∧
      read (tabulate (Node.schema sources) (a.nodes ++ g)) a.output =
        (Node.sort [] o₂ f₂ i).schema sources (read (tabulate (Node.schema sources) g)) := by
  rw [schema_sort_nil]
  unfold composeUnorderedLimit
  split
  · exact ⟨hgs, rfl⟩
  · cases hp : prior g i with
    | sort ks₁ o₁ f₁ j =>
      cases ks₁ with
      | cons k ks =>
        cases o₁ with
        | zero =>
          cases f₁ with
          | none =>
            have hsch :
                (Node.sort (k :: ks) o₂ f₂ j).schema sources (read (tabulate (Node.schema sources) g)) =
                  read (tabulate (Node.schema sources) g) i := by
              rw [← prior_schema sources g i hi, hp]
              rfl
            have h := keep_schema_ok sources g (.sort (k :: ks) o₂ f₂ j) hgs
              (by rw [hsch]; exact his)
            simpa [hsch] using h
          | some _ => exact limitFallback_schema sources g hgs o₂ f₂ i his
        | succ _ => exact limitFallback_schema sources g hgs o₂ f₂ i his
      | nil =>
        have hij :
            read (tabulate (Node.schema sources) g) j =
              read (tabulate (Node.schema sources) g) i := by
          rw [← prior_schema sources g i hi, hp, schema_sort_nil]
        dsimp only
        split
        · exact ⟨hgs, hij⟩
        · split
          · exact ⟨hgs, rfl⟩
          · have h := keep_schema_ok sources g
              (.sort [] (composeLimit o₁ f₁ o₂ f₂).1 (composeLimit o₁ f₁ o₂ f₂).2 j) hgs
              (by rw [schema_sort_nil, hij]; exact his)
            simpa [schema_sort_nil, hij] using h
    | _ => exact limitFallback_schema sources g hgs o₂ f₂ i his

private theorem apply_valid (g : Graph) (hg : valid g = true) (m : Node)
    (hm : m.refs.all (· < g.length) = true) :
    let a := composeLimitsRule.apply g m
    valid (a.nodes ++ g) = true ∧ a.output < (a.nodes ++ g).length := by
  cases m with
  | sort keys o₂ f₂ i =>
    cases keys with
    | nil =>
      have hi : i < g.length := by
        simpa [Node.refs] using hm
      exact composeUnorderedLimit_valid g hg o₂ f₂ i hi
    | cons k ks =>
      simp [composeLimitsRule, Replacement.keep, valid, hg, hm]
  | _ =>
    simp [composeLimitsRule, Replacement.keep, valid, hg, hm]

private theorem apply_schema (sources : Schemas) (g : Graph)
    (hgs : (tabulate (Node.schema sources) g).all Option.isSome = true)
    (m : Node) (hm : m.refs.all (· < g.length) = true)
    (hms : (m.schema sources (read (tabulate (Node.schema sources) g))).isSome = true) :
    let a := composeLimitsRule.apply g m
    (tabulate (Node.schema sources) (a.nodes ++ g)).all Option.isSome = true ∧
      read (tabulate (Node.schema sources) (a.nodes ++ g)) a.output =
        m.schema sources (read (tabulate (Node.schema sources) g)) := by
  cases m with
  | sort keys o₂ f₂ i =>
    cases keys with
    | nil =>
      have hi : i < g.length := by
        simpa [Node.refs] using hm
      have his : (read (tabulate (Node.schema sources) g) i).isSome = true := by
        rwa [schema_sort_nil] at hms
      exact composeUnorderedLimit_schema sources g hgs o₂ f₂ i hi his
    | cons k ks =>
      exact keep_schema_ok sources g _ hgs hms
  | _ =>
    exact keep_schema_ok sources g _ hgs hms

private theorem rebuild_valid (g : Graph) (hg : valid g = true) :
    let b := composeLimitsRule.rebuild none g
    valid b.graph = true ∧ ∀ i < g.length, b.translate i < b.graph.length := by
  induction g with
  | nil =>
    simp [Expansion.rebuild, valid]
  | cons n g ih =>
    simp only [valid, Bool.and_eq_true] at hg
    rcases hg with ⟨hn, hg⟩
    obtain ⟨hbv, hbt⟩ := ih hg
    let b := composeLimitsRule.rebuild none g
    let node := n.mapRefs b.translate
    have hnode : node.refs.all (· < b.graph.length) = true := by
      simp only [node, Node.refs_map, List.all_map, List.all_eq_true, Function.comp_apply,
        decide_eq_true_eq]
      intro r hr
      simp only [List.all_eq_true, decide_eq_true_eq] at hn
      exact hbt r (hn r hr)
    obtain ⟨hv', hout⟩ := apply_valid b.graph hbv node hnode
    refine ⟨?_, ?_⟩
    · simpa [Expansion.rebuild, Rebuild.prepend, b, node] using hv'
    · intro i hi
      cases i with
      | zero =>
        simpa [Expansion.rebuild, Rebuild.prepend, b, node] using hout
      | succ i =>
        have hi' : i < g.length := Nat.lt_of_succ_lt_succ hi
        have hlt := hbt i hi'
        simp only [Expansion.rebuild, Rebuild.prepend, Option.all_none, ↓reduceIte,
          List.length_append]
        omega


end LimitProof

theorem composeLimits_typed : composeLimitsRule.Typed := by
  intro src g n hv hs
  rw [valid, Bool.and_eq_true] at hv
  rw [tabulate, List.all_cons, Bool.and_eq_true] at hs
  obtain ⟨v, i⟩ := LimitProof.apply_valid g hv.2 n hv.1
  exact ⟨v, i, LimitProof.apply_schema src g hs.2 n hv.1 hs.1⟩

theorem composeLimits_valid (g : Graph) (h : valid g = true) :
    valid (composeLimits.apply g) = true :=
  valid_drop _ _ (LimitProof.rebuild_valid g h).1

theorem composeLimits_validate (sources : Schemas) (g : Graph) (s : Schema)
    (h : validate sources g = some s) : validate sources (composeLimits.apply g) = some s :=
  composeLimits_typed.validate_apply "composeLimits" none sources g s h

theorem composeLimits_step_validate (sources : Schemas) (g : Graph) (s : Schema)
    (h : validate sources g = some s) : validate sources (step composeLimits g) = some s :=
  step_validate _ _ _ _ (composeLimits_validate _ _ _ h)

/-! ## Top-N Pushdown through At-Most-One Left Join (`sort.topn-left-join-push`) -/

private def limitWidthKeysProperty : Property (Option Nat × KeySet) where
  derive get n :=
    (rowWidthProperty.derive (fun i => (get i).1) n,
     keysStep TableConstraints.none (fun i => (get i).1) (fun _ => []) (fun i => (get i).2) n)
  requires := fun _ => True
  holds entry t :=
    rowWidthProperty.holds entry.1 t ∧ entry.2.holds t
  empty := ⟨rowWidthProperty.empty, fun _ hc => by cases hc⟩
  sound db _ a b hab n :=
    ⟨rowWidthProperty.sound db trivial _ b (fun i => (hab i).1) n,
     keysStep_sound TableConstraints.none db (TableConstraints.holds_none db)
       (fun i => (a i).1) (fun _ => []) (fun i => (a i).2) b
       (fun i => (hab i).1) (fun _ _ hc => nomatch hc) (fun i => (hab i).2) n⟩

private def leftJoinProbe (rw : Nat) (p : Pred) (R : Table) (a : Row) : Row :=
  match R.filter (fun b => test p (a ++ b)) with
  | b :: _ => a ++ b
  | [] => a ++ List.replicate rw .null

private theorem leftJoin_eq_map_probe {rw : Nat} {p : Pred} {L R : Table}
    (hone : ∀ a ∈ L, (R.filter fun b => test p (a ++ b)).length ≤ 1) :
    joinRows (.left rw) p L R = L.map (leftJoinProbe rw p R) := by
  induction L with
  | nil => rfl
  | cons a as ih =>
    simp only [joinRows, limitRows, List.flatMap_cons, List.map_cons]
    have ha := hone a List.mem_cons_self
    have htail := ih (fun x hx => hone x (List.mem_cons_of_mem a hx))
    have hhead : extend a (some rw) (R.filter fun b => test p (a ++ b)) =
        [leftJoinProbe rw p R a] := by
      unfold leftJoinProbe
      cases hm : R.filter (fun b => test p (a ++ b)) with
      | nil => rfl
      | cons b bs =>
        rw [hm, List.length_cons] at ha
        have hbs : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hbs
        rfl
    rw [hhead, List.singleton_append]
    exact congrArg (leftJoinProbe rw p R a :: ·) htail

private theorem compareRows_leftJoinProbe {rw : Nat} {p : Pred} {R : Table}
    {ks : List SortKey} {lw : Nat}
    (hks : ∀ k ∈ ks, k.col < lw)
    {a b : Row} (ha : a.length = lw) (hb : b.length = lw) :
    compareRows (leftJoinProbe rw p R a) (leftJoinProbe rw p R b) ks = compareRows a b ks := by
  have hatCol : ∀ (r : Row) (c : Nat), r.length = lw → c < lw →
      Row.atCol (leftJoinProbe rw p R r) c = Row.atCol r c := by
    intro r c hr hc
    have hlt : c < r.length := hr ▸ hc
    unfold leftJoinProbe
    cases R.filter (fun y => test p (r ++ y)) <;>
      simp [Row.atCol, List.getElem?_append_left hlt]
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    have hk : k.col < lw := hks k List.mem_cons_self
    have hkey : k.compareRows (leftJoinProbe rw p R a) (leftJoinProbe rw p R b) =
        k.compareRows a b := by
      simp [SortKey.compareRows, hatCol a k.col ha hk, hatCol b k.col hb hk]
    simp only [compareRows, hkey, ih (fun k' hk' => hks k' (List.mem_cons_of_mem k hk'))]

private theorem topN_leftJoin_push_eq {rw : Nat} {p : Pred} {L R : Table}
    {k : SortKey} {ks : List SortKey} {len lw : Nat}
    (hW : ∀ a ∈ L, a.length = lw)
    (hks : ∀ sk ∈ k :: ks, sk.col < lw)
    (hone : ∀ a ∈ L, (R.filter fun b => test p (a ++ b)).length ≤ 1) :
    joinRows (.left rw) p ((orderRows (k :: ks) L).take len) R =
      (orderRows (k :: ks) (joinRows (.left rw) p L R)).take len := by
  have hone_top : ∀ a ∈ (orderRows (k :: ks) L).take len,
      (R.filter fun b => test p (a ++ b)).length ≤ 1 := fun a ha =>
    hone a ((orderRows_perm (k :: ks) L).subset (List.mem_of_mem_take ha))
  rw [leftJoin_eq_map_probe hone_top, leftJoin_eq_map_probe hone, List.map_take]
  congr 1
  simp only [orderRows, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
  let Sub := { a : Row // a ∈ L }
  let probe := leftJoinProbe rw p R
  let leSub : Sub → Sub → Bool := fun a b => compareRows a.val b.val (k :: ks) != .gt
  let leRow : Row → Row → Bool := fun a b => compareRows a b (k :: ks) != .gt
  have hcomm : ∀ a b : Sub, leRow (probe a.val) (probe b.val) = leSub a b := by
    intro a b
    simp only [leRow, leSub, probe, compareRows_leftJoinProbe hks (hW a.val a.property) (hW b.val b.property)]
  have hattach : L.attach.map Subtype.val = L := by
    rw [List.map_attach_eq_pmap]
    simp
  have h1 : (L.attach.mergeSort leSub).map Subtype.val = L.mergeSort leRow := by
    rw [List.mergeSort_map_comm Subtype.val leSub leRow (fun _ _ => rfl), hattach]
  have h2 : (L.attach.mergeSort leSub).map (fun a : Sub => probe a.val) =
      (L.map probe).mergeSort leRow := by
    rw [List.mergeSort_map_comm (fun a : Sub => probe a.val) leSub leRow hcomm]
    have hmap : L.attach.map (fun a : Sub => probe a.val) = L.map probe := by
      have hcomp : L.attach.map (fun a : Sub => probe a.val) = (L.attach.map Subtype.val).map probe := by
        rw [List.map_map]; rfl
      rw [hcomp, hattach]
    rw [hmap]
  rw [← h1, List.map_map]
  exact h2

/-- Verified expansion pushing a bounded top-N sort `.sort (k :: ks) 0 (some len)` below a
left outer join when all sort keys reference the left side and each left row matches at most
one right row (certified by `joinMatchBound`). -/
def topNLeftJoinPushRule : Expansion where
  apply g n := match n with
    | .sort (k :: ks) 0 (some len) i =>
      match prior g i with
      | .join (.left rw) p l r =>
        let info := tabulate limitWidthKeysProperty.derive g
        match (read info l).1 with
        | some lw =>
          let rk := (read info r).2
          if (k :: ks).all (fun sk => sk.col < lw) &&
              joinMatchBound (some lw) p rk none == .atMostOne then
            ⟨[.join (.left rw) p 0 (r + 1), .sort (k :: ks) 0 (some len) l], 0⟩
          else .keep n
        | none => .keep n
      | _ => .keep n
    | _ => .keep n
  sound db g n := by
    cases n with
    | sort keys off fetch i =>
      cases keys with
      | nil => rfl
      | cons k ks =>
        cases off with
        | succ _ => rfl
        | zero =>
          cases fetch with
          | none => rfl
          | some len =>
            dsimp only
            cases hp : prior g i with
            | join kind p l r =>
              cases kind with
              | left rw =>
                dsimp only
                cases hwl : (read (tabulate limitWidthKeysProperty.derive g) l).1 with
                | none => rfl
                | some lw =>
                  dsimp only
                  split
                  · rename_i hcond
                    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
                      beq_iff_eq] at hcond
                    rcases hcond with ⟨hks, hmb⟩
                    have hW : ∀ a ∈ read (tables db g) l, a.length = lw :=
                      (limitWidthKeysProperty.correct db (by trivial) g l).1 lw hwl
                    have hKr : (read (tabulate limitWidthKeysProperty.derive g) r).2.holds
                        (read (tables db g) r) :=
                      (limitWidthKeysProperty.correct db (by trivial) g r).2
                    have hone : ∀ a ∈ read (tables db g) l,
                        ((read (tables db g) r).filter fun b => test p (a ++ b)).length ≤ 1 := by
                      have h := joinMatchBound_sound
                        (wl? := some lw) (p := p)
                        (rightKeys := (read (tabulate limitWidthKeysProperty.derive g) r).2)
                        (fetch := none) (l := read (tables db g) l) (r := read (tables db g) r)
                        (fun wl h => by cases h; exact hW) hKr hmb
                      simpa [limitRows] using h
                    have hinner : read (tables db g) i =
                        joinRows (.left rw) p (read (tables db g) l) (read (tables db g) r) := by
                      rw [← prior_exec db g i, hp]
                      rfl
                    change joinRows (.left rw) p
                        ((orderRows (k :: ks) (read (tables db g) l)).take len)
                        (read (tables db g) r) =
                      (orderRows (k :: ks) (read (tables db g) i)).take len
                    rw [hinner]
                    exact topN_leftJoin_push_eq hW hks hone
                  · rfl
              | _ => rfl
            | _ => rfl
    | _ => rfl

end SummonDB.DAG
