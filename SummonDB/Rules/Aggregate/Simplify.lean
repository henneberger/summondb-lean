import SummonDB.Rules.Aggregate.UnionPushdown

namespace SummonDB

/-! ## 1. Aggregate call simplification (`agg.function-rewrite`, `agg.reduce-functions`) -/

/-- Simplify an `AggCall` by stripping redundant intra-aggregate `order`, stripping redundant
`distinct` on `min`/`max`, and simplifying `COUNT(non_null_lit)` to `COUNT(*)`. -/
def AggCall.simplify (c : AggCall) : AggCall :=
  match c.fn with
  | .min e => { fn := .min e, distinct := false, filter := c.filter, order := [] }
  | .max e => { fn := .max e, distinct := false, filter := c.filter, order := [] }
  | .countExpr (.lit v) =>
    if !c.distinct && v != .null then
      { fn := .count, distinct := false, filter := c.filter, order := [] }
    else
      { c with order := [] }
  | _ => { c with order := [] }

theorem AggCall.simplify_sound (c : AggCall) (t : Table) :
    c.simplify.run t = c.run t := by
  rw [← AggCall.run_strip_order c t]
  cases hfn : c.fn with
  | min e =>
    simpa [AggCall.simplify, hfn] using AggCall.run_min_strip_distinct e c.filter [] c.distinct t
  | max e =>
    simpa [AggCall.simplify, hfn] using AggCall.run_max_strip_distinct e c.filter [] c.distinct t
  | countExpr e =>
    cases e with
    | lit v =>
      simp only [AggCall.simplify, hfn]
      split
      · next hcond =>
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
        rcases hcond with ⟨hd, hnn⟩
        unfold AggCall.run
        simp only [hd, Bool.false_eq_true, ↓reduceIte, orderRows, List.isEmpty_nil, Aggregate.eval]
        have hpres : present (.lit v) (t.filter (test c.filter)) = t.filter (test c.filter) :=
          List.filter_eq_self.mpr (fun _ _ => hnn)
        rw [hpres]
      · rfl
    | abs _ | col _ | add _ _ | mul _ _ | call _ _ _ => simp [AggCall.simplify, hfn]
  | count | sum _ | avg _ => simp [AggCall.simplify, hfn]

def Grouping.simplifyCalls (spec : Grouping) : Grouping :=
  { spec with calls := spec.calls.map AggCall.simplify }

theorem Grouping.simplifyCalls_sound (spec : Grouping) (t : Table) :
    spec.simplifyCalls.run t = spec.run t := by
  unfold Grouping.run Grouping.simplifyCalls
  dsimp only
  apply List.flatMap_congr
  intro indices _
  apply List.map_congr_left
  intro k _
  congr 1
  rw [List.map_map]
  apply List.map_congr_left
  intro c _
  exact c.simplify_sound _

/-! ## 2. Duplicate aggregate call reuse (`agg.reuse`) -/

/-- Read a subset of the calls of an aggregate with identical grouping keys
    and input. This also permits the consumer to reorder or repeat calls. -/
def Grouping.callsProjection (spec : Grouping) (available : List AggCall) : List Expr :=
  (List.range spec.keys.length).map Expr.col ++
    spec.calls.map fun c => Expr.col (spec.keys.length + available.idxOf c)

theorem Grouping.callsProjection_sound (spec : Grouping) (available : List AggCall)
    (covers : ∀ c ∈ spec.calls, c ∈ available) (t : Table) :
    ({ spec with calls := available }.run t).map (project (spec.callsProjection available)) =
      spec.run t := by
  unfold Grouping.run Grouping.callsProjection
  dsimp only
  rw [List.map_flatMap]
  apply List.flatMap_congr
  intro indices _
  rw [List.map_map]
  apply List.map_congr_left
  intro k hk
  have hklen : k.length = spec.keys.length := by
    split at hk
    · simp only [List.mem_singleton] at hk
      subst hk; simp
    · have hmem : k ∈ t.map _ := SetEq.mem_eraseDups.mp hk
      rcases List.mem_map.mp hmem with ⟨r, _, rfl⟩
      simp [project]
  simp only [Function.comp_def, project, List.map_append]
  congr 1
  · apply List.ext_getElem
    · simp [hklen]
    · intro i hi _
      have hi' : i < k.length := by simpa [hklen] using hi
      simp [Expr.eval, Row.atCol, List.getElem?_append_left hi', List.getElem?_eq_getElem hi']
  · rw [List.map_map]
    apply List.map_congr_left
    intro c hc
    have hcmem : c ∈ available := covers c hc
    have hidx : available.idxOf c < available.length :=
      List.idxOf_lt_length_iff.mpr hcmem
    simp only [Function.comp_def, Expr.eval, Row.atCol, ← hklen,
      List.getElem?_append_right (Nat.le_add_right k.length _), Nat.add_sub_cancel_left]
    rw [List.getElem?_eq_getElem (by simpa using hidx)]
    simp [List.getElem_map, List.getElem_idxOf]

def Grouping.dedupCallsProj (spec : Grouping) : List Expr :=
  spec.callsProjection spec.calls.eraseDups

theorem Grouping.dedupCalls_sound (spec : Grouping) (t : Table) :
    ({ spec with calls := spec.calls.eraseDups }.run t).map (project spec.dedupCallsProj) =
      spec.run t :=
  spec.callsProjection_sound _ (fun _ hc => SetEq.mem_eraseDups.mpr hc) t

/-! ## 3. Constant grouping key elimination (`agg.const-keys`) -/

private def isLitExpr : Expr → Bool
  | .lit _ => true
  | _ => false

/-- Partition `keys` into `(keptNonLitKeys, keyReconstructionExprs)` where each original
key position maps either to its constant `.lit v` or to `.col newIdx`. -/
private def splitConstKeysAux : List Expr → Nat → List Expr × List Expr
  | [], _ => ([], [])
  | .lit v :: rest, nextIdx =>
    let (kept, proj) := splitConstKeysAux rest nextIdx
    (kept, .lit v :: proj)
  | e :: rest, nextIdx =>
    let (kept, proj) := splitConstKeysAux rest (nextIdx + 1)
    (e :: kept, .col nextIdx :: proj)

/-- Whether `spec` has `sets = none`, at least one constant literal key, and at least one
non-literal key (preserving empty-table 0-row semantics). -/
def Grouping.hasEliminableConstKey (spec : Grouping) : Bool :=
  spec.sets.isNone && spec.keys.any isLitExpr && spec.keys.any (fun e => !isLitExpr e)

def Grouping.constKeyPlan (spec : Grouping) : Grouping × List Expr :=
  let (kept, keyProj) := splitConstKeysAux spec.keys 0
  let callProj := (List.range spec.calls.length).map fun j => Expr.col (kept.length + j)
  ({ spec with keys := kept }, keyProj ++ callProj)

private theorem splitConstKeysAux_eval (ks : List Expr) (base : Nat) (r : Row) (prefixRow tailRow : Row)
    (hp : prefixRow.length = base) :
    let (kept, proj) := splitConstKeysAux ks base
    project proj (prefixRow ++ project kept r ++ tailRow) = project ks r := by
  induction ks generalizing base prefixRow with
  | nil => simp [splitConstKeysAux, project]
  | cons e rest ih =>
    cases e with
    | lit v =>
      simp only [splitConstKeysAux, project, List.map_cons, Expr.eval]
      have hrec := ih base prefixRow hp
      simpa [project] using hrec
    | abs a | col a | add a b | mul a b | call op a b =>
      simp only [splitConstKeysAux, project, List.map_cons, List.cons_append]
      congr 1
      · simp only [Expr.eval, Row.atCol]
        rw [List.append_assoc, List.getElem?_append_right (by omega), hp, Nat.sub_self]
        rfl
      · first
        | (have hrec := ih (base + 1) (prefixRow ++ [Expr.eval r (.abs a)]) (by simp [hp]); simpa [project, List.append_assoc] using hrec)
        | (have hrec := ih (base + 1) (prefixRow ++ [Expr.eval r (.col a)]) (by simp [hp]); simpa [project, List.append_assoc] using hrec)
        | (have hrec := ih (base + 1) (prefixRow ++ [Expr.eval r (.add a b)]) (by simp [hp]); simpa [project, List.append_assoc] using hrec)
        | (have hrec := ih (base + 1) (prefixRow ++ [Expr.eval r (.mul a b)]) (by simp [hp]); simpa [project, List.append_assoc] using hrec)
        | (have hrec := ih (base + 1) (prefixRow ++ [Expr.eval r (.call op a b)]) (by simp [hp]); simpa [project, List.append_assoc] using hrec)

private theorem splitConstKeysAux_reconstruct_inj (ks : List Expr) (base : Nat) :
    let (kept, proj) := splitConstKeysAux ks base
    ∀ (prefixRow a b : Row), prefixRow.length = base → a.length = kept.length → b.length = kept.length →
      project proj (prefixRow ++ a) = project proj (prefixRow ++ b) → a = b := by
  induction ks generalizing base with
  | nil =>
    intro prefixRow a b _ ha hb _
    simp only [splitConstKeysAux, List.length_nil] at ha hb
    rw [List.eq_nil_of_length_eq_zero ha, List.eq_nil_of_length_eq_zero hb]
  | cons e rest ih =>
    cases e with
    | lit v =>
      intro prefixRow a b hp ha hb heq
      simp only [splitConstKeysAux, project, List.map_cons, List.cons.injEq] at heq
      exact ih base prefixRow a b hp ha hb heq.2
    | abs _ | col _ | add _ _ | mul _ _ | call _ _ _ =>
      intro prefixRow a b hp ha hb heq
      simp only [splitConstKeysAux, List.length_cons] at ha hb
      cases a with
      | nil => simp at ha
      | cons x as =>
        cases b with
        | nil => simp at hb
        | cons y bs =>
          simp only [splitConstKeysAux, project, List.map_cons, List.cons.injEq] at heq
          have hxy : x = y := by
            have h1 := heq.1
            simp only [Expr.eval, Row.atCol, List.getElem?_append_right (by omega : prefixRow.length ≤ base),
              hp, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some] at h1
            exact h1
          subst hxy
          have hha : as.length = (splitConstKeysAux rest (base + 1)).1.length := by
            simpa using ha
          have hhb : bs.length = (splitConstKeysAux rest (base + 1)).1.length := by
            simpa using hb
          have heq2 : project (splitConstKeysAux rest (base + 1)).2 ((prefixRow ++ [x]) ++ as) =
              project (splitConstKeysAux rest (base + 1)).2 ((prefixRow ++ [x]) ++ bs) := by
            simpa only [project, List.append_assoc, List.singleton_append] using heq.2
          have hrec := ih (base + 1) (prefixRow ++ [x]) as bs (by simp [hp]) hha hhb heq2
          rw [hrec]

private theorem eraseDups_map_inj {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (f : α → β) (xs : List α)
    (hinj : ∀ a ∈ xs, ∀ b ∈ xs, f a = f b → a = b) :
    (xs.map f).eraseDups = xs.eraseDups.map f := by
  suffices h : ∀ n (l : List α), l.length ≤ n →
      (∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) →
      (l.map f).eraseDups = l.eraseDups.map f from h xs.length xs (le_refl _) hinj
  intro n
  induction n with
  | zero =>
    intro l hl _
    cases l with
    | nil => rfl
    | cons _ _ => simp at hl
  | succ n ih =>
    intro l hl hinj'
    cases l with
    | nil => rfl
    | cons a as =>
      have has : as.length ≤ n := Nat.le_of_succ_le_succ hl
      have hstep : ∀ {γ : Type} [BEq γ] [LawfulBEq γ] (x : γ) (ys : List γ),
          (x :: ys).eraseDups = x :: (ys.filter (fun y => !(y == x))).eraseDups := by
        intro γ _ _ x ys
        have h := eraseDups_append [x] ys
        have h1 : ([x] : List γ).eraseDups = [x] := eraseDups_of_nodup (List.nodup_singleton x)
        rw [List.singleton_append, h1, List.singleton_append] at h
        simpa [List.elem_cons, List.elem_nil] using h
      rw [List.map_cons, hstep (f a) (as.map f), hstep a as, List.map_cons]
      congr 1
      have hfilt : (as.map f).filter (fun y => !(y == f a)) = (as.filter (fun y => !(y == a))).map f := by
        rw [List.filter_map]
        congr 1
        apply List.filter_congr
        intro y hy
        simp only [Function.comp_def]
        congr 1
        apply Bool.eq_iff_iff.mpr
        simp only [beq_iff_eq]
        exact ⟨fun h => hinj' y (List.mem_cons_of_mem a hy) a List.mem_cons_self h, fun h => by rw [h]⟩
      rw [hfilt]
      exact ih _ ((List.length_filter_le _ _).trans has) fun x hx y hy hxy =>
        hinj' x (List.mem_cons_of_mem a (List.mem_of_mem_filter hx))
              y (List.mem_cons_of_mem a (List.mem_of_mem_filter hy)) hxy

private theorem splitConstKeysAux_nonempty (ks : List Expr) (base : Nat)
    (h : ks.any (fun e => !isLitExpr e) = true) :
    (splitConstKeysAux ks base).1 ≠ [] := by
  induction ks generalizing base with
  | nil => simp at h
  | cons e rest ih =>
    cases e with
    | lit v =>
      simp only [List.any_cons, isLitExpr, Bool.not_true, Bool.false_or] at h
      exact ih base h
    | abs _ | col _ | add _ _ | mul _ _ | call _ _ _ =>
      simp [splitConstKeysAux]

theorem Grouping.restoreKeys (spec : Grouping) (kept keyProj : List Expr) (t : Table)
    (hsets : spec.sets = none) (hspec_ne : spec.keys ≠ []) (hkept_ne : kept ≠ [])
    (heval_full : ∀ (r : Row) (tail : Row),
      project keyProj (project kept r ++ tail) = project spec.keys r)
    (hinj : ∀ a ∈ t.map (project kept), ∀ b ∈ t.map (project kept),
      project keyProj a = project keyProj b → a = b) :
    (({spec with keys := kept}).run t).map
      (project (keyProj ++ ((List.range spec.calls.length).map fun j => Expr.col (kept.length + j)))) =
      spec.run t := by
  have heval_key : ∀ r : Row, project keyProj (project kept r) = project spec.keys r :=
    fun r => by simpa using heval_full r []
  have hkept_range_ne : (List.range kept.length).isEmpty = false := by
    simp [List.isEmpty_iff, hkept_ne]
  have hspec_range_ne : (List.range spec.keys.length).isEmpty = false := by
    simp [List.isEmpty_iff, hspec_ne]
  unfold Grouping.run
  simp only [hsets, Option.getD_none, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    zipIdx_proj_range, hkept_range_ne, hspec_range_ne, Bool.false_eq_true, ↓reduceIte]
  have hmap_eq : t.map (project spec.keys) = (t.map (project kept)).map (project keyProj) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro r _
    exact (heval_key r).symm
  rw [hmap_eq, eraseDups_map_inj (project keyProj) (t.map (project kept)) hinj]
  rw [List.map_map, List.map_map]
  apply List.map_congr_left
  intro k hk
  have hmem : k ∈ t.map (project kept) := SetEq.mem_eraseDups.mp hk
  rcases List.mem_map.mp hmem with ⟨rk, hrk, rfl⟩
  have hfilt : t.filter (fun r => project spec.keys r == project keyProj (project kept rk)) =
               t.filter (fun r => project kept r == project kept rk) := by
    apply List.filter_congr
    intro r hr
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, ← heval_key r]
    exact ⟨fun heq => hinj _ (List.mem_map.mpr ⟨r, hr, rfl⟩) _ (List.mem_map.mpr ⟨rk, hrk, rfl⟩) heq,
           fun heq => by rw [heq]⟩
  simp only [Function.comp_def, hfilt]
  rw [project, List.map_append]
  congr 1
  · exact (heval_full rk _).trans (heval_key rk).symm
  · rw [List.map_map]
    apply List.ext_getElem
    · simp
    · intro i hi _
      have hi' : i < spec.calls.length := by simpa using hi
      have hlen_pk : (project kept rk).length = kept.length := by simp [project]
      simp only [List.getElem_map, List.getElem_range, Function.comp_def, Expr.eval, Row.atCol]
      rw [← hlen_pk, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
      rw [List.getElem?_eq_getElem (by simpa using hi')]
      simp only [Option.getD_some, List.getElem_map]

theorem Grouping.constKeyPlan_sound (spec : Grouping)
    (h : spec.hasEliminableConstKey = true) (t : Table) :
    let (inner, proj) := spec.constKeyPlan
    (inner.run t).map (project proj) = spec.run t := by
  simp only [Grouping.hasEliminableConstKey, Bool.and_eq_true, Option.isNone_iff_eq_none] at h
  rcases h with ⟨⟨hsets, _⟩, hnonlit⟩
  unfold Grouping.constKeyPlan
  dsimp only
  set kept := (splitConstKeysAux spec.keys 0).1 with hkept_def
  set keyProj := (splitConstKeysAux spec.keys 0).2 with hkeyProj_def
  have hkept_ne : kept ≠ [] := splitConstKeysAux_nonempty spec.keys 0 hnonlit
  have hspec_ne : spec.keys ≠ [] := by
    intro hnil; rw [hnil] at hnonlit; simp at hnonlit
  have heval_full : ∀ (r : Row) (tail : Row),
      project keyProj (project kept r ++ tail) = project spec.keys r := fun r tail => by
    have := splitConstKeysAux_eval spec.keys 0 r [] tail rfl
    simpa [hkept_def, hkeyProj_def] using this
  have hinj : ∀ a ∈ t.map (project kept), ∀ b ∈ t.map (project kept),
      project keyProj a = project keyProj b → a = b := by
    intro a ha b hb heq
    rcases List.mem_map.mp ha with ⟨ra, _, rfl⟩
    rcases List.mem_map.mp hb with ⟨rb, _, rfl⟩
    have := splitConstKeysAux_reconstruct_inj spec.keys 0 [] (project kept ra) (project kept rb)
      rfl (by simp [project, hkept_def]) (by simp [project, hkept_def])
      (by simpa [hkept_def, hkeyProj_def] using heq)
    exact this
  exact spec.restoreKeys kept keyProj t hsets hspec_ne hkept_ne heval_full hinj

namespace DAG

/-- Certified expansion simplifying `AggCall`s (`agg.function-rewrite` / `agg.reduce-functions`):
strips redundant intra-aggregate `order`, redundant `distinct` on `min`/`max`, and rewrites
`COUNT(non_null_lit)` to `COUNT(*)`. -/
def aggCallSimplifyRule : Expansion where
  apply _ n := match n with
    | .aggregate spec i =>
      let spec' := spec.simplifyCalls
      if spec' == spec then .keep n else .keep (.aggregate spec' i)
    | _ => .keep n
  sound := by
    intro db g n
    cases n with
    | aggregate spec i =>
      dsimp only
      split
      · rfl
      · exact spec.simplifyCalls_sound _
    | _ => rfl

/-- Certified expansion deduplicating repeated `AggCall`s via a projection (`agg.reuse`). -/
def aggReuseRule : Expansion where
  apply _ n := match n with
    | .aggregate spec i =>
      let unique := spec.calls.eraseDups
      if unique.length < spec.calls.length then
        { nodes := [.project spec.dedupCallsProj 0, .aggregate { spec with calls := unique } i]
          output := 0 }
      else .keep n
    | _ => .keep n
  sound := by
    intro db g n
    cases n with
    | aggregate spec i =>
      dsimp only
      split
      · exact spec.dedupCalls_sound _
      · rfl
    | _ => rfl

/-- Certified expansion removing constant literal keys from `GROUP BY` when at least one
non-literal grouping key remains, restoring the constants via a projection (`agg.const-keys`). -/
def aggConstKeyRule : Expansion where
  apply _ n := match n with
    | .aggregate spec i =>
      if spec.hasEliminableConstKey then
        let (inner, proj) := spec.constKeyPlan
        { nodes := [.project proj 0, .aggregate inner i]
          output := 0 }
      else .keep n
    | _ => .keep n
  sound := by
    intro db g n
    cases n with
    | aggregate spec i =>
      dsimp only
      split
      · next h => exact spec.constKeyPlan_sound h _
      · rfl
    | _ => rfl

end DAG
end SummonDB
