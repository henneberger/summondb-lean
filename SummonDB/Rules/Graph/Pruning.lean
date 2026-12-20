import SummonDB.Metadata.Constraints.Empty
import SummonDB.Metadata.Facts
import SummonDB.Rules.Predicate.Conditions
import SummonDB.Rules.Predicate.Remap
import SummonDB.Rewrite.Expansion

namespace SummonDB.Rules.Graph.Pruning
open SummonDB.DAG

/-! ## Edge-Column Extraction (`unshift` above seed width `w`) -/

def exprUnshiftCols (w : Nat) : Expr → Option Expr
  | .lit v => some (.lit v)
  | .col i => if w ≤ i then some (.col (i - w)) else none
  | .abs x => match exprUnshiftCols w x with
    | some x' => some (.abs x')
    | none => none
  | .add a b => match exprUnshiftCols w a, exprUnshiftCols w b with
    | some a', some b' => some (.add a' b')
    | _, _ => none
  | .mul a b => match exprUnshiftCols w a, exprUnshiftCols w b with
    | some a', some b' => some (.mul a' b')
    | _, _ => none

def predUnshiftCols (w : Nat) : Pred → Option Pred
  | .const b => some (.const b)
  | .unknown => some .unknown
  | .isNull a => match exprUnshiftCols w a with
    | some a' => some (.isNull a')
    | none => none
  | .notDistinct a b => match exprUnshiftCols w a, exprUnshiftCols w b with
    | some a', some b' => some (.notDistinct a' b')
    | _, _ => none
  | .gt a b => match exprUnshiftCols w a, exprUnshiftCols w b with
    | some a', some b' => some (.gt a' b')
    | _, _ => none
  | .eq a b => match exprUnshiftCols w a, exprUnshiftCols w b with
    | some a', some b' => some (.eq a' b')
    | _, _ => none
  | .and a b => match predUnshiftCols w a, predUnshiftCols w b with
    | some a', some b' => some (.and a' b')
    | _, _ => none
  | .or a b => match predUnshiftCols w a, predUnshiftCols w b with
    | some a', some b' => some (.or a' b')
    | _, _ => none
  | .neg p => match predUnshiftCols w p with
    | some p' => some (.neg p')
    | none => none

theorem exprUnshiftCols_eval (a b : Row) :
    ∀ {e e' : Expr}, exprUnshiftCols a.length e = some e' →
      e.eval (a ++ b) = e'.eval b
  | .lit _, _, h => by cases h; rfl
  | .col i, _, h => by
    unfold exprUnshiftCols at h
    split at h
    · next hle =>
      cases h
      simp [Expr.eval, Row.atCol, List.getElem?_append_right hle]
    · cases h
  | .abs x, _, h => by
    unfold exprUnshiftCols at h
    cases hx : exprUnshiftCols a.length x with
    | none => simp [hx] at h
    | some x' =>
      simp only [hx, Option.some.injEq] at h
      subst h
      simp [Expr.eval, exprUnshiftCols_eval a b hx]
  | .add x y, _, h => by
    unfold exprUnshiftCols at h
    cases hx : exprUnshiftCols a.length x with
    | none => simp [hx] at h
    | some x' =>
      cases hy : exprUnshiftCols a.length y with
      | none => simp [hx, hy] at h
      | some y' =>
        simp only [hx, hy, Option.some.injEq] at h
        subst h
        simp [Expr.eval, exprUnshiftCols_eval a b hx, exprUnshiftCols_eval a b hy]
  | .mul x y, _, h => by
    unfold exprUnshiftCols at h
    cases hx : exprUnshiftCols a.length x with
    | none => simp [hx] at h
    | some x' =>
      cases hy : exprUnshiftCols a.length y with
      | none => simp [hx, hy] at h
      | some y' =>
        simp only [hx, hy, Option.some.injEq] at h
        subst h
        simp [Expr.eval, exprUnshiftCols_eval a b hx, exprUnshiftCols_eval a b hy]

theorem predUnshiftCols_eval (a b : Row) :
    ∀ {p p' : Pred}, predUnshiftCols a.length p = some p' →
      p.eval (a ++ b) = p'.eval b
  | .const _, _, h => by cases h; rfl
  | .unknown, _, h => by cases h; rfl
  | .isNull x, _, h => by
    unfold predUnshiftCols at h
    cases hx : exprUnshiftCols a.length x with
    | none => simp [hx] at h
    | some x' =>
      simp only [hx, Option.some.injEq] at h
      subst h
      simp [Pred.eval, exprUnshiftCols_eval a b hx]
  | .notDistinct x y, _, h => by
    unfold predUnshiftCols at h
    cases hx : exprUnshiftCols a.length x with
    | none => simp [hx] at h
    | some x' =>
      cases hy : exprUnshiftCols a.length y with
      | none => simp [hx, hy] at h
      | some y' =>
        simp only [hx, hy, Option.some.injEq] at h
        subst h
        simp [Pred.eval, exprUnshiftCols_eval a b hx, exprUnshiftCols_eval a b hy]
  | .gt x y, _, h => by
    unfold predUnshiftCols at h
    cases hx : exprUnshiftCols a.length x with
    | none => simp [hx] at h
    | some x' =>
      cases hy : exprUnshiftCols a.length y with
      | none => simp [hx, hy] at h
      | some y' =>
        simp only [hx, hy, Option.some.injEq] at h
        subst h
        simp [Pred.eval, exprUnshiftCols_eval a b hx, exprUnshiftCols_eval a b hy]
  | .eq x y, _, h => by
    unfold predUnshiftCols at h
    cases hx : exprUnshiftCols a.length x with
    | none => simp [hx] at h
    | some x' =>
      cases hy : exprUnshiftCols a.length y with
      | none => simp [hx, hy] at h
      | some y' =>
        simp only [hx, hy, Option.some.injEq] at h
        subst h
        simp [Pred.eval, exprUnshiftCols_eval a b hx, exprUnshiftCols_eval a b hy]
  | .and x y, _, h => by
    unfold predUnshiftCols at h
    cases hx : predUnshiftCols a.length x with
    | none => simp [hx] at h
    | some x' =>
      cases hy : predUnshiftCols a.length y with
      | none => simp [hx, hy] at h
      | some y' =>
        simp only [hx, hy, Option.some.injEq] at h
        subst h
        simp [Pred.eval, predUnshiftCols_eval a b hx, predUnshiftCols_eval a b hy]
  | .or x y, _, h => by
    unfold predUnshiftCols at h
    cases hx : predUnshiftCols a.length x with
    | none => simp [hx] at h
    | some x' =>
      cases hy : predUnshiftCols a.length y with
      | none => simp [hx, hy] at h
      | some y' =>
        simp only [hx, hy, Option.some.injEq] at h
        subst h
        simp [Pred.eval, predUnshiftCols_eval a b hx, predUnshiftCols_eval a b hy]
  | .neg x, _, h => by
    unfold predUnshiftCols at h
    cases hx : predUnshiftCols a.length x with
    | none => simp [hx] at h
    | some x' =>
      simp only [hx, Option.some.injEq] at h
      subst h
      simp [Pred.eval, predUnshiftCols_eval a b hx]

theorem predUnshiftCols_test (a b : Row) {p p' : Pred}
    (h : predUnshiftCols a.length p = some p') :
    test p (a ++ b) = test p' b :=
  congrArg Truth.accept (predUnshiftCols_eval a b h)

private theorem all_conjuncts_eq_test (p : Pred) (r : Row) :
    p.conjuncts.all (fun c => test c r) = test p r := by
  induction p with
  | and a b iha ihb =>
    simp only [Pred.conjuncts, List.all_append, iha, ihb, test_and]
  | _ => simp [Pred.conjuncts]

private def andPreds : List Pred → Pred
  | [] => .const true
  | [p] => p
  | p :: ps => .and p (andPreds ps)

private theorem test_andPreds (r : Row) :
    ∀ ps : List Pred, test (andPreds ps) r = ps.all (fun p => test p r)
  | [] => rfl
  | [p] => by simp [andPreds]
  | p :: q :: ps => by
    simp only [andPreds, test_and, List.all_cons]
    exact congrArg (test p r && ·) (test_andPreds r (q :: ps))

/-- Partition conjuncts of `p` into `(edgeOnly, residual)` relative to seed width `w`.
`edgeOnly` excludes trivial `.const true` conjuncts so pushing always makes progress. -/
def splitEdgeConjuncts (w : Nat) (p : Pred) : Option Pred × Pred :=
  let cs := p.conjuncts
  let edgeCs := cs.filterMap fun c =>
    match c with
    | .const true => none
    | _ => predUnshiftCols w c
  let remCs := cs.filter fun c =>
    match c with
    | .const true => false
    | _ => (predUnshiftCols w c).isNone
  match edgeCs with
  | [] => (none, p)
  | _ => (some (andPreds edgeCs), andPreds remCs)

theorem splitEdgeConjuncts_test (a b : Row) (p pEdge rem : Pred)
    (h : splitEdgeConjuncts a.length p = (some pEdge, rem)) :
    test p (a ++ b) = (test rem (a ++ b) && test pEdge b) := by
  unfold splitEdgeConjuncts at h
  dsimp only at h
  cases hedge : p.conjuncts.filterMap (fun c =>
      match c with
      | .const true => none
      | _ => predUnshiftCols a.length c) with
  | nil => simp [hedge] at h
  | cons e es =>
    simp only [hedge, Prod.mk.injEq, Option.some.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    rw [← all_conjuncts_eq_test, test_andPreds, test_andPreds]
    have hmem_edge : ∀ q ∈ e :: es,
        ∃ c ∈ p.conjuncts, predUnshiftCols a.length c = some q := by
      intro q hq
      rw [← hedge] at hq
      rcases List.mem_filterMap.mp hq with ⟨c, hc, hsome⟩
      cases c with
      | const bv =>
        cases bv with
        | true => cases hsome
        | false => exact ⟨.const false, hc, hsome⟩
      | _ => exact ⟨_, hc, hsome⟩
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true, Bool.and_eq_true, List.mem_filter]
    constructor
    · intro hall
      refine ⟨fun c hc => hall c hc.1, fun q hq => ?_⟩
      rcases hmem_edge q hq with ⟨c, hc, hunshift⟩
      rw [← predUnshiftCols_test a b hunshift]
      exact hall c hc
    · rintro ⟨hrem, hedgeT⟩ c hc
      by_cases htrue : c = .const true
      · subst htrue; rfl
      · cases hu : predUnshiftCols a.length c with
        | none =>
          have hfilt : (fun x => match x with | .const true => false | _ => (predUnshiftCols a.length x).isNone) c = true := by
            cases c with
            | const bv =>
              cases bv with
              | true => exact absurd rfl htrue
              | false => simp [hu]
            | _ => simp [hu]
          exact hrem c ⟨hc, hfilt⟩
        | some q =>
          have hmem : q ∈ e :: es := by
            rw [← hedge]
            refine List.mem_filterMap.mpr ⟨c, hc, ?_⟩
            cases c with
            | const bv =>
              cases bv with
              | true => exact absurd rfl htrue
              | false => simpa using hu
            | _ => simpa using hu
          rw [predUnshiftCols_test a b hu]
          exact hedgeT q hmem

/-! ## Inductive `iterateRows` Preservation under Guarded Transition Pruning -/

private theorem joinRows_inner_filter_right (cond rem pEdge : Pred) (w : Nat)
    (hsplit : ∀ a b, a.length = w → test cond (a ++ b) = (test rem (a ++ b) && test pEdge b))
    (delta links : Table) (hdelta : ∀ a ∈ delta, a.length = w) :
    joinRows .inner rem delta (links.filter (test pEdge)) =
      joinRows .inner cond delta links := by
  simp only [joinRows]
  induction delta with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.flatMap_cons, List.filter_append]
    have ha : a.length = w := hdelta a (List.mem_cons_self ..)
    have hrest : ∀ x ∈ rest, x.length = w := fun x hx => hdelta x (List.mem_cons_of_mem a hx)
    rw [ih hrest]
    congr 1
    clear ih hrest
    induction links with
    | nil => rfl
    | cons b bs ihb =>
      simp only [List.filter_cons, List.map_cons]
      have hcond := hsplit a b ha
      cases hp : test pEdge b with
      | false =>
        simp only [hp, Bool.and_false] at hcond
        simp [hcond, ihb]
      | true =>
        simp only [hp, Bool.and_true] at hcond
        simp [List.map_cons, List.filter_cons, hcond, ihb]

/-- Inductive step invariance of `iterateRows.go` when two advance functions agree on all
width-`w` frontiers and preserve width `w`. Preserves exact `acc`, `delta`, `all`, and `limit`. -/
theorem iterateRows_go_congr_width (all : Bool) (w : Nat) (adv₁ adv₂ : Table → Table)
    (heq : ∀ delta, (∀ r ∈ delta, r.length = w) → adv₁ delta = adv₂ delta)
    (hpres : ∀ delta, ∀ r ∈ adv₁ delta, r.length = w) :
    ∀ (n : Nat) (acc delta : Table), (∀ r ∈ delta, r.length = w) →
      iterateRows.go all adv₁ acc delta n = iterateRows.go all adv₂ acc delta n
  | 0, _, _, _ => rfl
  | n + 1, acc, delta, hdelta => by
    unfold iterateRows.go
    dsimp only
    split
    · rfl
    · have hadv : adv₁ delta = adv₂ delta := heq delta hdelta
      rw [hadv]
      apply iterateRows_go_congr_width all w adv₁ adv₂ heq hpres n
      intro r hr
      have hr1 : r ∈ adv₁ delta := by
        rw [hadv]
        cases hall : all with
        | true => simpa [hall] using hr
        | false =>
          simp only [hall, Bool.false_eq_true, ↓reduceIte, List.mem_filter] at hr
          exact SetEq.mem_eraseDups.mp hr.1
      exact hpres delta r hr1

theorem iteration_run_transition_prune (spec : Iteration) (w : Nat) (pEdge rem : Pred)
    (hproj : spec.project.length = w)
    (hsplit : splitEdgeConjuncts w spec.condition = (some pEdge, rem))
    (seed links : Table) (hseed : ∀ r ∈ seed, r.length = w) :
    ({ spec with condition := rem } : Iteration).run seed (links.filter (test pEdge)) =
      spec.run seed links := by
  unfold Iteration.run iterateRows
  have hinit : ∀ r ∈ (if spec.all then seed else seed.eraseDups), r.length = w := by
    intro r hr
    cases hall : spec.all with
    | true => exact hseed r (by simpa [hall] using hr)
    | false =>
      simp only [hall, Bool.false_eq_true, ↓reduceIte] at hr
      exact hseed r (SetEq.mem_eraseDups.mp hr)
  apply iterateRows_go_congr_width spec.all w _ _ ?_ ?_ spec.limit _ _ hinit
  · intro delta hdelta
    congr 1
    exact joinRows_inner_filter_right spec.condition rem pEdge w
      (fun a b ha => splitEdgeConjuncts_test a b spec.condition pEdge rem (ha.symm ▸ hsplit))
      delta links hdelta
  · intro delta r hr
    rcases List.mem_map.mp hr with ⟨x, _, rfl⟩
    simp [SummonDB.project, hproj]

/-! ## Rule 1: Guarded Transition Pruning on `repeatUnion` -/

/-- Push edge-only conjuncts from `spec.condition` into a `.filter` on the edge input `j`
of `repeatUnion`, stripping the pushed conjuncts from `spec.condition`. Leaves `spec.limit = 0`
untouched for Owner 11. -/
def transitionPruneRule : Expansion where
  apply g n := match n with
    | .repeatUnion spec i j =>
      if spec.limit == 0 then .keep n
      else
        let widths := tabulate rowWidthProperty.derive g
        match DAG.read widths i with
        | none => .keep n
        | some w =>
          if spec.project.length != w then .keep n
          else
            match splitEdgeConjuncts w spec.condition with
            | (some pEdge, rem) =>
              ⟨[.repeatUnion { spec with condition := rem } (i + 1) 0,
                .filter pEdge j], 0⟩
            | (none, _) => .keep n
    | _ => .keep n
  sound := by
    intro db g n
    cases n with
    | repeatUnion spec i j =>
      dsimp only
      split
      · rfl
      · cases hw : DAG.read (tabulate rowWidthProperty.derive g) i with
        | none => rfl
        | some w =>
          dsimp only
          split
          · rfl
          · next hproj =>
            have hplen : spec.project.length = w := by
              simpa [bne_iff_ne] using hproj
            cases hsp : splitEdgeConjuncts w spec.condition with
            | mk edgeOpt rem =>
              cases edgeOpt with
              | none => rfl
              | some pEdge =>
                simp only [Replacement.result, List.cons_append, List.nil_append,
                  tables_cons, DAG.read, List.getElem?_cons_zero, List.getElem?_cons_succ,
                  Option.getD_some, Node.exec]
                exact iteration_run_transition_prune spec w pEdge rem hplen hsp
                  (DAG.read (tables db g) i) (DAG.read (tables db g) j)
                  (Property.correct rowWidthProperty db trivial g i w hw)
    | _ => rfl

def transitionPrune : Pass := transitionPruneRule.toPass "graph.transition-prune"

/-! ## Rule 2: Empty-Seed Elimination on `repeatUnion` -/

private def emptyBounds := refinedCardProperty predUnsatisfiable predUnsatisfiable_sound

/-- Eliminate a `repeatUnion` (`limit != 0`) whose seed producer is provably empty. -/
def emptySeedRule : Expansion where
  apply g n := match n with
    | .repeatUnion spec i _ =>
      if spec.limit == 0 then .keep n
      else
        let cards := tabulate emptyBounds.derive g
        if (DAG.read cards i).isEmpty then .bypass i else .keep n
    | _ => .keep n
  sound := by
    intro db g n
    cases n with
    | repeatUnion spec i j =>
      dsimp only
      split
      · rfl
      · split
        · next _ hempty =>
          have hnil := CardBound.eq_nil_of_isEmpty hempty (emptyBounds.correct db trivial g i)
          simp only [Replacement.result, Replacement.bypass, List.nil_append, Node.exec, hnil,
            Iteration.run, iterateRows_nil_seed]
        · rfl
    | _ => rfl

def emptySeed : Pass := emptySeedRule.toPass "graph.empty-seed"

/-! ## Rule 3: Guarded Seed Pruning on `filter pOut (repeatUnion spec i j)` -/

/-- Exact 3VL syntactic entailment: every conjunct of `target` appears in `premise.conjuncts`. -/
def conjunctsEntail (premise target : Pred) : Bool :=
  let pcs := premise.conjuncts
  target.conjuncts.all (fun c => pcs.contains c)

theorem conjunctsEntail_sound (premise target : Pred) (h : conjunctsEntail premise target = true)
    (r : Row) (hp : test premise r = true) : test target r = true := by
  rw [← all_conjuncts_eq_test] at hp ⊢
  rw [List.all_eq_true] at hp ⊢
  intro c hc
  unfold conjunctsEntail at h
  have hmem : c ∈ premise.conjuncts :=
    List.contains_iff_mem.mp (List.all_eq_true.mp h c hc)
  exact hp c hmem

private theorem eraseDups_loop_filter_comm {α : Type} [BEq α] [LawfulBEq α] (P : α → Bool) :
    ∀ (xs acc : List α),
      (List.eraseDups.loop xs acc).filter P =
        List.eraseDups.loop (xs.filter P) (acc.filter P)
  | [], acc => by
    simp [List.eraseDups.loop, List.filter_reverse]
  | a :: xs, acc => by
    simp only [List.eraseDups.loop, List.filter_cons]
    cases hPa : P a with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases acc.elem a with
      | true => exact eraseDups_loop_filter_comm P xs acc
      | false =>
        rw [eraseDups_loop_filter_comm P xs (a :: acc)]
        simp [List.filter_cons, hPa]
    | true =>
      have helem_eq : (acc.filter P).elem a = acc.elem a := by
        apply Bool.eq_iff_iff.mpr
        simp only [List.elem_iff, List.mem_filter, hPa, and_true]
      simp only [↓reduceIte, List.eraseDups.loop, helem_eq]
      cases acc.elem a with
      | true => exact eraseDups_loop_filter_comm P xs acc
      | false =>
        rw [eraseDups_loop_filter_comm P xs (a :: acc)]
        simp [List.filter_cons, hPa]

theorem eraseDups_filter_comm {α : Type} [BEq α] [LawfulBEq α] (P : α → Bool) (xs : List α) :
    xs.eraseDups.filter P = (xs.filter P).eraseDups :=
  eraseDups_loop_filter_comm P xs []

private theorem iterateRows_go_filter_nil_delta (all : Bool) (adv : Table → Table) (P : Row → Bool)
    (hadv : ∀ delta, adv delta = adv (delta.filter P)) (hnil : adv [] = []) :
    ∀ (n : Nat) (acc delta : Table), delta.filter P = [] →
      (iterateRows.go all adv acc delta n).filter P = acc.filter P
  | 0, _, _, _ => rfl
  | n + 1, acc, delta, hfilt => by
    unfold iterateRows.go
    dsimp only
    split
    · rfl
    · have h0 : adv delta = [] := by rw [hadv delta, hfilt, hnil]
      have hfresh : (if all then adv delta else (adv delta).eraseDups.filter (!acc.contains ·)) = [] := by
        rw [h0]; cases all <;> rfl
      rw [hfresh, List.append_nil]
      cases n with
      | zero => rfl
      | succ k => rfl

/-- Core inductive theorem for guarded seed pruning: if every row failing `P` produces no
transitions under `adv` (`adv delta = adv (delta.filter P)` and `adv [] = []`), then filtering
the seed by `P` preserves `(iterateRows.go all adv acc delta n).filter P` identically for
every `all`, `n`, `acc`, and `delta` (preserving order and multiplicities). -/
theorem iterateRows_go_filter_seed_prune (all : Bool) (adv : Table → Table) (P : Row → Bool)
    (hadv : ∀ delta, adv delta = adv (delta.filter P)) (hnil : adv [] = []) :
    ∀ (n : Nat) (acc₁ acc₂ delta₁ delta₂ : Table),
      acc₁.filter P = acc₂.filter P →
      delta₁.filter P = delta₂.filter P →
      (iterateRows.go all adv acc₁ delta₁ n).filter P =
        (iterateRows.go all adv acc₂ delta₂ n).filter P
  | 0, _, _, _, _, hacc, _ => hacc
  | n + 1, acc₁, acc₂, delta₁, delta₂, hacc, hdelta => by
    by_cases he1 : delta₁.isEmpty = true <;> by_cases he2 : delta₂.isEmpty = true
    · unfold iterateRows.go; simp only [he1, he2, ↓reduceIte]; exact hacc
    · have hd1 : delta₁ = [] := List.isEmpty_iff.mp he1
      rw [hd1] at hdelta
      have hd2f : delta₂.filter P = [] := hdelta.symm
      rw [iterateRows_go_filter_nil_delta all adv P hadv hnil (n + 1) acc₂ delta₂ hd2f]
      unfold iterateRows.go; simp only [he1, ↓reduceIte]; exact hacc
    · have hd2 : delta₂ = [] := List.isEmpty_iff.mp he2
      rw [hd2] at hdelta
      have hd1f : delta₁.filter P = [] := hdelta
      rw [iterateRows_go_filter_nil_delta all adv P hadv hnil (n + 1) acc₁ delta₁ hd1f]
      unfold iterateRows.go; simp only [he2, ↓reduceIte]; exact hacc
    · unfold iterateRows.go
      dsimp only
      simp only [he1, he2, ↓reduceIte]
      have hnext : adv delta₁ = adv delta₂ := by rw [hadv delta₁, hdelta, ← hadv delta₂]
      rw [hnext]
      set next := adv delta₂
      have hfresh_f :
          (if all then next else next.eraseDups.filter (!acc₁.contains ·)).filter P =
          (if all then next else next.eraseDups.filter (!acc₂.contains ·)).filter P := by
        cases all with
        | true => rfl
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, List.filter_filter]
          apply List.filter_congr
          intro x _
          cases hPx : P x with
          | false => simp
          | true =>
            simp only [Bool.true_and]
            congr 1
            apply Bool.eq_iff_iff.mpr
            simp only [List.contains_iff_mem]
            have hmem : ∀ acc : Table, x ∈ acc ↔ x ∈ acc.filter P := fun acc => by
              simp [List.mem_filter, hPx]
            rw [hmem acc₁, hacc, ← hmem acc₂]
      apply iterateRows_go_filter_seed_prune all adv P hadv hnil n
      · simp only [List.filter_append, hacc, hfresh_f]
      · exact hfresh_f

theorem filter_iteration_run_seed_prune (spec : Iteration) (pOut : Pred) (w : Nat)
    (hcols : predColsBelow w pOut = true)
    (hentail : conjunctsEntail spec.condition pOut = true)
    (seed links : Table) (hseed : ∀ r ∈ seed, r.length = w) (hproj : spec.project.length = w) :
    (spec.run (seed.filter (test pOut)) links).filter (test pOut) =
      (spec.run seed links).filter (test pOut) := by
  unfold Iteration.run iterateRows
  have hblock : ∀ a b, a.length = w → test pOut a = false →
      test spec.condition (a ++ b) = false := by
    intro a b ha hfa
    cases ht : test spec.condition (a ++ b) with
    | false => rfl
    | true =>
      exfalso
      have hp := conjunctsEntail_sound spec.condition pOut hentail (a ++ b) ht
      have heq : test pOut (a ++ b) = test pOut a :=
        congrArg Truth.accept (pred_eval_append_left a b pOut (ha ▸ hcols))
      rw [heq, hfa] at hp
      cases hp
  let adv (d : Table) : Table :=
    (joinRows .inner spec.condition d links).map (SummonDB.project spec.project)
  have hstep : ∀ d, (∀ a ∈ d, a.length = w) → adv d = adv (d.filter (test pOut)) := by
    intro d hd
    dsimp only [adv]
    congr 1
    simp only [joinRows]
    induction d with
    | nil => rfl
    | cons a rest ih =>
      have ha : a.length = w := hd a (List.mem_cons_self ..)
      have hrest : ∀ x ∈ rest, x.length = w := fun x hx => hd x (List.mem_cons_of_mem a hx)
      simp only [List.filter_cons]
      cases hPa : test pOut a with
      | true =>
        simp only [↓reduceIte, List.flatMap_cons, List.filter_append]
        rw [ih hrest]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, List.flatMap_cons, List.filter_append]
        have hnil : (links.map (a ++ ·)).filter (test spec.condition) = [] := by
          simp only [List.filter_eq_nil_iff, List.mem_map]
          rintro _ ⟨b, _, rfl⟩
          simp [hblock a b ha hPa]
        rw [hnil, List.nil_append, ih hrest]
  let advW (d : Table) : Table := adv (d.filter fun r => decide (r.length = w))
  have hadvW_eq : ∀ d, (∀ r ∈ d, r.length = w) → advW d = adv d := by
    intro d hd
    dsimp only [advW]
    rw [List.filter_eq_self.mpr (fun r hr => decide_eq_true (hd r hr))]
  have hadvW_pres : ∀ d, ∀ r ∈ advW d, r.length = w := by
    intro d r hr
    rcases List.mem_map.mp hr with ⟨x, _, rfl⟩
    simp [SummonDB.project, hproj]
  have hadvW_filter : ∀ d, advW d = advW (d.filter (test pOut)) := by
    intro d
    dsimp only [advW]
    have hcomm : (d.filter (test pOut)).filter (fun r => decide (r.length = w)) =
        (d.filter (fun r => decide (r.length = w))).filter (test pOut) := by
      simp only [List.filter_filter]
      apply List.filter_congr
      intro x _; exact Bool.and_comm _ _
    rw [hcomm]
    exact hstep _ (fun r hr => of_decide_eq_true (List.mem_filter.mp hr).2)
  have hinit1 : ∀ r ∈ (if spec.all then seed.filter (test pOut) else (seed.filter (test pOut)).eraseDups),
      r.length = w := by
    intro r hr
    cases hall : spec.all with
    | true => exact hseed r (List.mem_filter.mp (by simpa [hall] using hr)).1
    | false =>
      simp only [hall, Bool.false_eq_true, ↓reduceIte] at hr
      exact hseed r (List.mem_filter.mp (SetEq.mem_eraseDups.mp hr)).1
  have hinit2 : ∀ r ∈ (if spec.all then seed else seed.eraseDups), r.length = w := by
    intro r hr
    cases hall : spec.all with
    | true => exact hseed r (by simpa [hall] using hr)
    | false =>
      simp only [hall, Bool.false_eq_true, ↓reduceIte] at hr
      exact hseed r (SetEq.mem_eraseDups.mp hr)
  rw [← iterateRows_go_congr_width spec.all w advW adv hadvW_eq hadvW_pres spec.limit _ _ hinit1,
      ← iterateRows_go_congr_width spec.all w advW adv hadvW_eq hadvW_pres spec.limit _ _ hinit2]
  have hinit_f :
      (if spec.all then seed.filter (test pOut) else (seed.filter (test pOut)).eraseDups).filter (test pOut) =
      (if spec.all then seed else seed.eraseDups).filter (test pOut) := by
    cases spec.all with
    | true =>
      simp only [↓reduceIte, List.filter_filter]
      apply List.filter_congr; intro x _; simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [← eraseDups_filter_comm, List.filter_filter]
      have hff : (fun a => test pOut a && test pOut a) = test pOut := by
        funext x; exact Bool.and_self (test pOut x)
      rw [hff]
  exact iterateRows_go_filter_seed_prune spec.all advW (test pOut) hadvW_filter rfl
    spec.limit _ _ _ _ hinit_f hinit_f

theorem read_tables_at (db : DB) (g : Graph) (k : Nat) (n : Node)
    (h : g[k]? = some n) :
    DAG.read (tables db g) k = n.exec db (fun i => DAG.read (tables db g) (k + 1 + i)) := by
  induction g generalizing k with
  | nil => simp at h
  | cons hd tl ih =>
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp only [tables_cons, read_cons, Nat.zero_add]
      apply exec_congr
      intro i _
      have : 1 + i = i + 1 := by omega
      rw [this, read_cons]
    | succ k =>
      simp only [List.getElem?_cons_succ] at h
      rw [tables_cons, read_cons, ih k h]
      apply exec_congr
      intro i _
      have : k + 1 + 1 + i = (k + 1 + i) + 1 := by omega
      rw [this, read_cons]

/-- Guarded seed pruning on `filter pOut (repeatUnion spec i j)`:
when `spec.condition` entails `pOut` on the frontier columns `< w`, non-qualifying seed rows
can neither survive the outer filter nor fire any transition, so `filter pOut` is pushed into
the seed producer while leaving any shared consumer of the original `repeatUnion` intact. -/
def seedPruneRule : Expansion where
  apply g n := match n with
    | .filter pOut k =>
      match g[k]? with
      | some (.repeatUnion spec i j) =>
        let seedIdx := k + 1 + i
        let edgeIdx := k + 1 + j
        let alreadyFiltered := match g[seedIdx]? with
          | some (.filter p' _) => p' == pOut
          | _ => false
        if spec.limit == 0 || alreadyFiltered then .keep n
        else
          let widths := tabulate rowWidthProperty.derive g
          match DAG.read widths seedIdx with
          | none => .keep n
          | some w =>
            if spec.project.length == w && predColsBelow w pOut &&
                conjunctsEntail spec.condition pOut then
              ⟨[.filter pOut 0,
                .repeatUnion spec 0 (edgeIdx + 1),
                .filter pOut seedIdx], 0⟩
            else .keep n
      | _ => .keep n
    | _ => .keep n
  sound := by
    intro db g n
    cases n with
    | filter pOut k =>
      dsimp only
      cases hk : g[k]? with
      | none => rfl
      | some node =>
        cases node with
        | repeatUnion spec i j =>
          dsimp only
          by_cases hskip : (spec.limit == 0 || match g[k + 1 + i]? with
              | some (.filter p' _) => p' == pOut
              | _ => false) = true
          · rw [if_pos hskip]; rfl
          · rw [if_neg hskip]
            cases hw : DAG.read (tabulate rowWidthProperty.derive g) (k + 1 + i) with
            | none => rfl
            | some w =>
              dsimp only
              split
              · next hcond =>
                simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                rcases hcond with ⟨⟨hproj, hcols⟩, hentail⟩
                simp only [Replacement.result, List.cons_append, List.nil_append,
                  tables_cons, read_cons, Node.exec]
                rw [read_tables_at db g k (.repeatUnion spec i j) hk]
                exact filter_iteration_run_seed_prune spec pOut w hcols hentail
                  (DAG.read (tables db g) (k + 1 + i)) (DAG.read (tables db g) (k + 1 + j))
                  (Property.correct rowWidthProperty db trivial g (k + 1 + i) w hw) hproj
              · rfl
        | _ => rfl
    | _ => rfl

def seedPrune : Pass := seedPruneRule.toPass "graph.seed-prune"

/-! ## Counterexample: Unguarded Seed Pruning Drops Paths That Later Qualify -/

/-- Counterexample showing why the transition-blocking guard (`conjunctsEntail`) is required:
seed `[1]` fails `col 0 = 3`, yet reaches `[3]` via `[1, 2]` and `[2, 3]`.
Pruning the seed by `col 0 = 3` yields `[]` instead of `[[3]]`. -/
theorem unguarded_seed_prune_counterexample :
    let spec : Iteration :=
      { condition := .eq (.col 0) (.col 1), project := [.col 2], all := false, limit := 3 }
    let pOut : Pred := .eq (.col 0) (.lit 3)
    let seed : Table := [[1]]
    let edges : Table := [[1, 2], [2, 3]]
    (spec.run seed edges).filter (test pOut) = [[3]] ∧
    (spec.run (seed.filter (test pOut)) edges).filter (test pOut) = [] := by
  decide

end SummonDB.Rules.Graph.Pruning
