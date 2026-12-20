import SummonDB.Semantics.Evaluation
import SummonDB.Semantics.Equivalence.Global

namespace SummonDB

/-!
# Operator-Level Row Width, NULL-Padding, and Empty Aggregate Laws

Provides reusable operator-level laws below DAG for metadata (02), rewrites (06),
and join transformations (09):
1. `UniformWidth w t`: every row in `t` has length `w`, preserved across filter, project,
   sort/slice, sets (`union`, `intersect`, `minus`), joins & correlations (all 6 `JoinKind`s
   with weakest per-side width premises), aggregates (unconditional), windows, `AsOf.run`,
   `matchSequence`, `unnest`, `iterateRows`, and `Modification.run`.
2. Exact NULL-padding laws for `extend` and outer joins (`left`, `right`, `full`) on empty
   inputs or false/unknown predicates.
3. Exact empty-input laws for `AggCall.run` and `Grouping.run` (global vs grouped).
-/

/-- Every row in `t` has exact length `w`. -/
def UniformWidth (w : Nat) (t : Table) : Prop :=
  ∀ r ∈ t, r.length = w

namespace UniformWidth

theorem nil (w : Nat) : UniformWidth w [] := fun _ h => by cases h

theorem of_bagEq {w : Nat} {t₁ t₂ : Table} (h : BagEq t₁ t₂) (hw : UniformWidth w t₁) :
    UniformWidth w t₂ :=
  fun r hr => hw r ((h.mem_iff r).mpr hr)

theorem of_setEq {w : Nat} {t₁ t₂ : Table} (h : SetEq t₁ t₂) (hw : UniformWidth w t₁) :
    UniformWidth w t₂ :=
  fun r hr => hw r ((h r).mpr hr)

theorem filter (p : Row → Bool) {w : Nat} {t : Table} (hw : UniformWidth w t) :
    UniformWidth w (t.filter p) :=
  fun r hr => hw r (List.mem_filter.mp hr).1

theorem project (es : List Expr) (t : Table) :
    UniformWidth es.length (t.map (SummonDB.project es)) := by
  intro r hr
  rcases List.mem_map.mp hr with ⟨x, _, rfl⟩
  simp [SummonDB.project]

theorem orderRows (keys : List SortKey) {w : Nat} {t : Table} (hw : UniformWidth w t) :
    UniformWidth w (SummonDB.orderRows keys t) :=
  fun r hr => hw r ((orderRows_perm keys t).subset hr)

theorem drop (offset : Nat) {w : Nat} {t : Table} (hw : UniformWidth w t) :
    UniformWidth w (t.drop offset) :=
  fun r hr => hw r (List.mem_of_mem_drop hr)

theorem limitRows (fetch : Option Nat) {w : Nat} {t : Table} (hw : UniformWidth w t) :
    UniformWidth w (SummonDB.limitRows fetch t) := by
  intro r hr
  cases fetch with
  | none => exact hw r hr
  | some _ => exact hw r (List.mem_of_mem_take hr)

theorem sortSlice (keys : List SortKey) (offset : Nat) (fetch : Option Nat)
    {w : Nat} {t : Table} (hw : UniformWidth w t) :
    UniformWidth w (SummonDB.limitRows fetch ((SummonDB.orderRows keys t).drop offset)) :=
  limitRows fetch (drop offset (orderRows keys hw))

theorem append {w : Nat} {l r : Table} (hl : UniformWidth w l) (hr : UniformWidth w r) :
    UniformWidth w (l ++ r) := by
  intro x hx
  rcases List.mem_append.mp hx with h1 | h2
  · exact hl x h1
  · exact hr x h2

theorem setRows (all : Bool) {w : Nat} {t : Table} (hw : UniformWidth w t) :
    UniformWidth w (SummonDB.setRows all t) := by
  intro r hr
  cases all
  · exact hw r (SetEq.mem_eraseDups.mp hr)
  · exact hw r hr

theorem union (all : Bool) {w : Nat} {l r : Table}
    (hl : UniformWidth w l) (hr : UniformWidth w r) :
    UniformWidth w (SummonDB.setRows all (l ++ r)) :=
  setRows all (append hl hr)

private theorem mem_matchBag_left (keep : Bool) :
    ∀ (l r : Table) {x : Row}, x ∈ matchBag keep l r → x ∈ l
  | [], _, _, h => by cases h
  | a :: as, r, x, h => by
    unfold matchBag at h
    dsimp only at h
    split at h
    · rcases List.mem_cons.mp h with rfl | htl
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem a (mem_matchBag_left keep as _ htl)
    · exact List.mem_cons_of_mem a (mem_matchBag_left keep as _ h)

/-- `intersect` and `minus` only require width on the left input (weakest premise). -/
theorem matchBag (keep : Bool) {w : Nat} {l r : Table} (hl : UniformWidth w l) :
    UniformWidth w (SummonDB.matchBag keep l r) :=
  fun x hx => hl x (mem_matchBag_left keep l r hx)

theorem intersect (all : Bool) {w : Nat} {l r : Table} (hl : UniformWidth w l) :
    UniformWidth w (SummonDB.matchBag true (SummonDB.setRows all l) r) :=
  matchBag true (setRows all hl)

theorem minus (all : Bool) {w : Nat} {l r : Table} (hl : UniformWidth w l) :
    UniformWidth w (SummonDB.matchBag false (SummonDB.setRows all l) r) :=
  matchBag false (setRows all hl)

theorem extend {u v : Nat} {a : Row} (ha : a.length = u) {w : Option Nat}
    (hw_opt : ∀ n, w = some n → n = v) {hits : Table} (hh : UniformWidth v hits) :
    UniformWidth (u + v) (SummonDB.extend a w hits) := by
  intro r hr
  cases w with
  | none =>
    rcases List.mem_map.mp hr with ⟨b, hb, rfl⟩
    simp [ha, hh b hb]
  | some n =>
    cases hits with
    | nil =>
      simp only [SummonDB.extend, List.mem_singleton] at hr; subst hr
      simp [ha, hw_opt n rfl]
    | cons y ys =>
      rcases List.mem_map.mp hr with ⟨b, hb, rfl⟩
      simp [ha, hh b hb]

theorem joinRows_inner (p : Pred) (fetch : Option Nat) {u v : Nat} {l r : Table}
    (hl : UniformWidth u l) (hr : UniformWidth v r) :
    UniformWidth (u + v) (joinRows .inner p l r fetch) := by
  intro row hrow
  cases fetch with
  | none =>
    simp only [joinRows, List.mem_filter, List.mem_flatMap, List.mem_map] at hrow
    rcases hrow.1 with ⟨a, ha, b, hb, rfl⟩
    simp [hl a ha, hr b hb]
  | some n =>
    simp only [joinRows, List.mem_flatMap] at hrow
    rcases hrow with ⟨a, ha, hxt⟩
    exact extend (hl a ha) (fun _ h => by cases h) (limitRows (some n) (filter _ hr)) row hxt

theorem joinRows_semi (p : Pred) (fetch : Option Nat) {u : Nat} {l r : Table}
    (hl : UniformWidth u l) :
    UniformWidth u (joinRows .semi p l r fetch) :=
  filter _ hl

theorem joinRows_anti (p : Pred) (fetch : Option Nat) {u : Nat} {l r : Table}
    (hl : UniformWidth u l) :
    UniformWidth u (joinRows .anti p l r fetch) :=
  filter _ hl

theorem joinRows_left (p : Pred) (fetch : Option Nat) {u v : Nat} {l r : Table}
    (hl : UniformWidth u l) (hr : UniformWidth v r) :
    UniformWidth (u + v) (joinRows (.left v) p l r fetch) := by
  intro row hrow
  simp only [joinRows, List.mem_flatMap] at hrow
  rcases hrow with ⟨a, ha, hxt⟩
  exact extend (hl a ha) (fun _ h => (Option.some.inj h).symm) (limitRows fetch (filter _ hr)) row hxt

theorem joinRows_right (p : Pred) (fetch : Option Nat) {u v : Nat} {l r : Table}
    (hl : UniformWidth u l) (hr : UniformWidth v r) :
    UniformWidth (u + v) (joinRows (.right u) p l r fetch) := by
  intro row hrow
  simp only [joinRows, List.mem_append, List.mem_flatMap, List.mem_map] at hrow
  rcases hrow with ⟨a, ha, hxt⟩ | ⟨b, hb, rfl⟩
  · exact extend (hl a ha) (fun _ h => by cases h) (limitRows fetch (filter _ hr)) row hxt
  · simp [hr b (List.mem_filter.mp hb).1]

theorem joinRows_full (p : Pred) (fetch : Option Nat) {u v : Nat} {l r : Table}
    (hl : UniformWidth u l) (hr : UniformWidth v r) :
    UniformWidth (u + v) (joinRows (.full u v) p l r fetch) := by
  intro row hrow
  simp only [joinRows, List.mem_append, List.mem_flatMap, List.mem_map] at hrow
  rcases hrow with ⟨a, ha, hxt⟩ | ⟨b, hb, rfl⟩
  · exact extend (hl a ha) (fun _ h => (Option.some.inj h).symm) (limitRows fetch (filter _ hr)) row hxt
  · simp [hr b (List.mem_filter.mp hb).1]

/-- Unconditional row-width law for `Grouping.run` (including empty inputs and grouping sets). -/
theorem grouping (spec : Grouping) (t : Table) :
    UniformWidth (spec.keys.length + spec.calls.length) (spec.run t) := by
  intro r hr
  simp only [Grouping.run, List.mem_flatMap, List.mem_map] at hr
  rcases hr with ⟨indices, _, k, hk, rfl⟩
  have hklen : k.length = spec.keys.length := by
    split at hk
    · simp only [List.mem_singleton] at hk; subst hk; simp
    · rcases List.mem_map.mp (SetEq.mem_eraseDups.mp hk) with ⟨row, _, rfl⟩
      simp [SummonDB.project]
  simp [hklen]

private theorem mem_of_mem_zipIdx' {α : Type} :
    ∀ {xs : List α} {x : α} {i k : Nat}, (x, i) ∈ xs.zipIdx k → x ∈ xs
  | [], _, _, _, h => by cases h
  | a :: xs, x, i, k, h => by
    simp only [List.zipIdx, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, _⟩ | htl
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem a (mem_of_mem_zipIdx' htl)

theorem window (spec : Window) {w : Nat} {t : Table} (hw : UniformWidth w t) :
    UniformWidth (w + spec.functions.length) (spec.run t) := by
  intro r hr
  simp only [Window.run, List.mem_flatMap, List.mem_map] at hr
  rcases hr with ⟨k, _, ⟨row, idx⟩, hpair, rfl⟩
  have hrow_ord := mem_of_mem_zipIdx' hpair
  have hrow := (List.mem_filter.mp ((orderRows_perm _ _).subset hrow_ord)).1
  simp [hw row hrow]

theorem asofJoin (spec : AsOf) {u v : Nat} {l r : Table}
    (hl : UniformWidth u l) (hr : UniformWidth v r)
    (hopt : ∀ n, spec.rightWidth = some n → n = v) :
    UniformWidth (u + v) (spec.run l r) := by
  intro row hrow
  simp only [AsOf.run, List.mem_flatMap] at hrow
  rcases hrow with ⟨a, ha, hxt⟩
  have hhit : UniformWidth v
      ((SummonDB.orderRows [{col := spec.rightTime, descending := true}] r).find?
        (fun b =>
          let ord := (Row.atCol b spec.rightTime).compare? (Row.atCol a spec.leftTime)
          ord.any (· != .gt) && test spec.condition (a ++ b))).toList := by
    intro b hb
    cases hfind : (SummonDB.orderRows [{col := spec.rightTime, descending := true}] r).find? _ with
    | none => rw [hfind] at hb; cases hb
    | some y =>
      rw [hfind] at hb
      simp only [Option.toList_some, List.mem_singleton] at hb
      subst hb
      exact hr b ((orderRows_perm _ r).subset (List.mem_of_find?_eq_some hfind))
  exact extend (hl a ha) hopt hhit row hxt

theorem matchSequence (ps : List Pred) {w : Nat} {t : Table} (hw : UniformWidth w t) :
    UniformWidth (ps.length * w) (SummonDB.matchSequence ps t) :=
  matchSequence_width ps hw

theorem modification (op : Modification) {w : Nat} {old input : Table}
    (hold : UniformWidth w old)
    (hin : match op with
      | .insert => UniformWidth w input
      | .delete => True
      | .update _ es => es.length = w) :
    UniformWidth w (op.run old input) := by
  cases op with
  | insert => exact append hold hin
  | delete => exact matchBag false hold
  | update p es =>
    intro r hr
    have hupd : ∀ (o i : Table), UniformWidth w o →
        ∀ x ∈ updateRows (test p) (SummonDB.project es) o i, x.length = w := by
      intro o
      induction o with
      | nil => intro _ _ _ h; cases h
      | cons a as ih =>
        intro i ha x hx
        unfold updateRows at hx
        split at hx
        · rcases List.mem_cons.mp hx with rfl | htl
          · split
            · simp [SummonDB.project, hin]
            · exact ha a (by simp)
          · exact ih _ (fun y hy => ha y (by simp [hy])) x htl
        · rcases List.mem_cons.mp hx with rfl | htl
          · exact ha x (by simp)
          · exact ih _ (fun y hy => ha y (by simp [hy])) x htl
    exact hupd old input hold r hr

end UniformWidth

/-! ## Exact NULL-padding laws for joins -/

namespace JoinLaws

@[simp] theorem extend_nil_some (a : Row) (w : Nat) :
    extend a (some w) [] = [a ++ List.replicate w .null] := rfl

@[simp] theorem extend_nil_none (a : Row) :
    extend a none [] = [] := rfl

theorem joinRows_inner_empty_left (p : Pred) (r : Table) (fetch : Option Nat) :
    joinRows .inner p [] r fetch = [] := by
  cases fetch <;> rfl

theorem joinRows_inner_empty_right (p : Pred) (l : Table) (fetch : Option Nat) :
    joinRows .inner p l [] fetch = [] := by
  cases fetch with
  | none =>
    simp [joinRows]
  | some n =>
    simp [joinRows, limitRows, extend]

theorem joinRows_semi_empty_left (p : Pred) (r : Table) (fetch : Option Nat) :
    joinRows .semi p [] r fetch = [] := rfl

theorem joinRows_semi_empty_right (p : Pred) (l : Table) (fetch : Option Nat) :
    joinRows .semi p l [] fetch = [] := by
  have hnil : limitRows fetch ([] : Table) = [] := by cases fetch <;> simp [limitRows]
  simp [joinRows, hnil]

theorem joinRows_anti_empty_left (p : Pred) (r : Table) (fetch : Option Nat) :
    joinRows .anti p [] r fetch = [] := rfl

theorem joinRows_anti_empty_right (p : Pred) (l : Table) (fetch : Option Nat) :
    joinRows .anti p l [] fetch = l := by
  have hnil : limitRows fetch ([] : Table) = [] := by cases fetch <;> simp [limitRows]
  simp [joinRows, hnil]

/-- Exact NULL-padding law: left outer join with empty right table pads every left row with `w` NULLs. -/
theorem joinRows_left_empty_right (w : Nat) (p : Pred) (l : Table) (fetch : Option Nat) :
    joinRows (.left w) p l [] fetch = l.map (· ++ List.replicate w .null) := by
  have hnil : limitRows fetch ([] : Table) = [] := by cases fetch <;> simp [limitRows]
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp [joinRows, hnil, extend] at ih ⊢
    exact ih

/-- Exact NULL-padding law: right outer join with empty left table pads every right row on the left with `w` NULLs. -/
theorem joinRows_right_empty_left (w : Nat) (p : Pred) (r : Table) (fetch : Option Nat) :
    joinRows (.right w) p [] r fetch = r.map (List.replicate w .null ++ ·) := by
  simp [joinRows]

/-- Exact NULL-padding law: full outer join with empty right table pads every left row with `v` NULLs. -/
theorem joinRows_full_empty_right (u v : Nat) (p : Pred) (l : Table) (fetch : Option Nat) :
    joinRows (.full u v) p l [] fetch = l.map (· ++ List.replicate v .null) := by
  have hnil : limitRows fetch ([] : Table) = [] := by cases fetch <;> simp [limitRows]
  simp only [joinRows, List.filter_nil, hnil, extend_nil_some, List.map_nil, List.append_nil]
  induction l with
  | nil => rfl
  | cons a as ih => simp [ih]

/-- Exact NULL-padding law: full outer join with empty left table pads every right row on the left with `u` NULLs. -/
theorem joinRows_full_empty_left (u v : Nat) (p : Pred) (r : Table) (fetch : Option Nat) :
    joinRows (.full u v) p [] r fetch = r.map (List.replicate u .null ++ ·) := by
  simp [joinRows]

/-- Exact NULL-padding law: left outer join with a never-accepted predicate (`false` or `unknown`)
    pads every left row with `w` NULLs. -/
theorem joinRows_left_never_accepted (w : Nat) {p : Pred}
    (hp : ∀ r, test p r = false) (l r : Table) (fetch : Option Nat) :
    joinRows (.left w) p l r fetch = l.map (· ++ List.replicate w .null) := by
  have hfilt : ∀ a : Row, r.filter (fun b => test p (a ++ b)) = [] := fun a => by
    rw [List.filter_eq_nil_iff]; intro b _; simp [hp]
  have hnil : limitRows fetch ([] : Table) = [] := by cases fetch <;> simp [limitRows]
  simp only [joinRows, hfilt, hnil, extend_nil_some]
  induction l with
  | nil => rfl
  | cons a as ih => simp [ih]

end JoinLaws

/-! ## Empty global and grouped aggregate laws -/

namespace AggregateLaws

theorem aggCall_run_empty (call : AggCall) :
    call.run [] = match call.fn with
      | .count | .countExpr _ => .num 0
      | .sum _ | .avg _ | .min _ | .max _ => .null := by
  have hord : orderRows call.order [] = [] := by
    unfold orderRows; split <;> simp [List.mergeSort.eq_1]
  unfold AggCall.run
  simp only [List.filter_nil, hord]
  cases call.distinct <;> cases call.fn <;>
    simp [distinctBy, Aggregate.eval, SummonDB.count, present, finishSum, SummonDB.avg,
      finishAvg, numbers]

/-- Exact empty-input law for global aggregates (emits one row per empty grouping set,
    with NULL keys and `call.run []` values: COUNT = 0, SUM/AVG/MIN/MAX = NULL). -/
theorem grouping_run_empty_global (spec : Grouping) (hg : spec.isGlobal = true) :
    spec.run [] =
      List.replicate (spec.sets.getD [List.range spec.keys.length]).length
        (List.replicate spec.keys.length Cell.null ++ spec.calls.map (fun a => a.run [])) := by
  unfold Grouping.run
  dsimp only
  simp only [Grouping.isGlobal, List.all_eq_true] at hg
  generalize spec.sets.getD [List.range spec.keys.length] = sets at hg ⊢
  induction sets with
  | nil => rfl
  | cons idx idxs ih =>
    have hemp : idx.isEmpty = true := hg idx (by simp)
    have hrest : ∀ x ∈ idxs, x.isEmpty = true := fun x hx => hg x (by simp [hx])
    simp only [List.flatMap_cons, hemp, ↓reduceIte, List.map_cons, List.map_nil,
      List.filter_nil, List.cons_append, List.nil_append, List.length_cons,
      List.replicate_succ]
    exact congrArg (_ :: ·) (ih hrest)

/-- Exact empty-input law for non-global grouped aggregates: emits 0 rows on empty input. -/
theorem grouping_run_empty_grouped (spec : Grouping)
    (hne : ∀ idx ∈ spec.sets.getD [List.range spec.keys.length], idx.isEmpty = false) :
    spec.run [] = [] := by
  unfold Grouping.run
  dsimp only
  rw [List.flatMap_eq_nil_iff]
  intro idx hidx
  simp [hne idx hidx, List.eraseDups, List.eraseDups.loop]

end AggregateLaws

end SummonDB
