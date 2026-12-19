import SummonDB.Metadata.Properties
import SummonDB.Rewrite.Expansion
import SummonDB.Rules.Expression.Simplify
import SummonDB.Semantics.Predicates
import SummonDB.Semantics.Substitution

/-!
# Relational Reachability Specialization for Impossible Edges

Specializes `DAG.Node.repeatUnion` when its edge traversal step is provably
impossible for every database, while preserving exact bag/set semantics,
row ordering, NULL handling, schema validity, and shared consumers.

Zero-limit recursion (`spec.limit = 0`) is intentionally left untouched so that
it remains owned by the generic recursion rules (Owner 11).
-/

namespace SummonDB.Rules.Graph.Reachability

open SummonDB.DAG

/-! ## `List.eraseDups` and `Nodup` Lemmas -/

private theorem mem_eraseDups_loop {α : Type} [BEq α] :
    ∀ (xs acc : List α) {x : α}, x ∈ List.eraseDups.loop xs acc → x ∈ xs ∨ x ∈ acc
  | [], acc, _, hx => .inr (List.mem_reverse.mp hx)
  | a :: xs, acc, x, hx => by
    simp only [List.eraseDups.loop] at hx
    split at hx
    · rcases mem_eraseDups_loop xs acc hx with h | h
      · exact .inl (List.mem_cons_of_mem a h)
      · exact .inr h
    · rcases mem_eraseDups_loop xs (a :: acc) hx with h | h
      · exact .inl (List.mem_cons_of_mem a h)
      · rcases List.mem_cons.mp h with rfl | h'
        · exact .inl (List.mem_cons_self ..)
        · exact .inr h'

theorem mem_of_mem_eraseDups {α : Type} [BEq α] {xs : List α} {x : α}
    (hx : x ∈ xs.eraseDups) : x ∈ xs := by
  rcases mem_eraseDups_loop xs [] hx with h | h
  · exact h
  · nomatch h

private theorem eraseDups_loop_right_absorbed {α : Type} [BEq α] [LawfulBEq α] :
    ∀ (ys acc : List α), (∀ y ∈ ys, y ∈ acc) →
      List.eraseDups.loop ys acc = acc.reverse
  | [], _, _ => rfl
  | y :: ys, acc, h => by
    have hy : y ∈ acc := h y (List.mem_cons_self ..)
    have helem : acc.elem y = true := List.elem_eq_true_of_mem hy
    simp only [List.eraseDups.loop, helem]
    exact eraseDups_loop_right_absorbed ys acc (fun z hz => h z (List.mem_cons_of_mem y hz))

private theorem eraseDups_loop_append_absorbed {α : Type} [BEq α] [LawfulBEq α] :
    ∀ (xs ys acc : List α), (∀ y ∈ ys, y ∈ xs ∨ y ∈ acc) →
      List.eraseDups.loop (xs ++ ys) acc = List.eraseDups.loop xs acc
  | [], ys, acc, h => by
    simp only [List.nil_append, List.eraseDups.loop]
    exact eraseDups_loop_right_absorbed ys acc fun y hy => by
      rcases h y hy with hmem | hmem
      · nomatch hmem
      · exact hmem
  | a :: xs, ys, acc, h => by
    simp only [List.cons_append, List.eraseDups.loop]
    cases helem : acc.elem a with
    | true =>
      have ha : a ∈ acc := List.mem_of_elem_eq_true helem
      exact eraseDups_loop_append_absorbed xs ys acc fun y hy => by
        rcases h y hy with hmem | hmem
        · rcases List.mem_cons.mp hmem with rfl | hxs
          · exact .inr ha
          · exact .inl hxs
        · exact .inr hmem
    | false =>
      exact eraseDups_loop_append_absorbed xs ys (a :: acc) fun y hy => by
        rcases h y hy with hmem | hmem
        · rcases List.mem_cons.mp hmem with rfl | hxs
          · exact .inr (List.mem_cons_self ..)
          · exact .inl hxs
        · exact .inr (List.mem_cons_of_mem a hmem)

theorem eraseDups_append_self {α : Type} [BEq α] [LawfulBEq α] (xs : List α) :
    (xs ++ xs).eraseDups = xs.eraseDups :=
  eraseDups_loop_append_absorbed xs xs [] (fun _ hy => .inl hy)

private theorem eraseDups_loop_nodup_eq {α : Type} [BEq α] [LawfulBEq α] :
    ∀ (xs acc : List α), xs.Nodup → (∀ x ∈ xs, x ∉ acc) →
      List.eraseDups.loop xs acc = acc.reverse ++ xs
  | [], acc, _, _ => by simp [List.eraseDups.loop]
  | a :: xs, acc, hnd, hdisj => by
    rcases List.nodup_cons.mp hnd with ⟨ha_xs, hxs⟩
    have ha_acc : a ∉ acc := hdisj a (List.mem_cons_self ..)
    have helem : acc.elem a = false := by
      cases h : acc.elem a with
      | false => rfl
      | true => exact absurd (List.mem_of_elem_eq_true h) ha_acc
    simp only [List.eraseDups.loop, helem]
    rw [eraseDups_loop_nodup_eq xs (a :: acc) hxs (fun x hx hmem => by
      rcases List.mem_cons.mp hmem with rfl | hacc
      · exact ha_xs hx
      · exact hdisj x (List.mem_cons_of_mem a hx) hacc)]
    simp

theorem eraseDups_eq_self_of_nodup {α : Type} [BEq α] [LawfulBEq α] {xs : List α}
    (h : xs.Nodup) : xs.eraseDups = xs := by
  simpa [List.eraseDups] using
    eraseDups_loop_nodup_eq xs [] h (fun _ _ hmem => by nomatch hmem)

private theorem nodup_eraseDups_loop {α : Type} [BEq α] [LawfulBEq α] :
    ∀ (xs acc : List α), acc.Nodup → (List.eraseDups.loop xs acc).Nodup
  | [], acc, hacc => List.nodup_reverse.mpr hacc
  | a :: xs, acc, hacc => by
    simp only [List.eraseDups.loop]
    cases helem : acc.elem a with
    | true => exact nodup_eraseDups_loop xs acc hacc
    | false =>
      apply nodup_eraseDups_loop xs (a :: acc)
      refine List.nodup_cons.mpr ⟨?_, hacc⟩
      intro ha
      have : acc.elem a = true := List.elem_eq_true_of_mem ha
      rw [this] at helem
      cases helem

theorem nodup_eraseDups {α : Type} [BEq α] [LawfulBEq α] (xs : List α) :
    xs.eraseDups.Nodup :=
  nodup_eraseDups_loop xs [] List.nodup_nil

theorem nodup_of_eraseDups_eq_self {α : Type} [BEq α] [LawfulBEq α] {xs : List α}
    (h : xs.eraseDups = xs) : xs.Nodup :=
  h ▸ nodup_eraseDups xs

/-! ## Core Relational Recursion Lemmas -/

theorem iterateRows_of_advance_init_nil (all : Bool) (limit : Nat) (seed : Table)
    (advance : Table → Table)
    (h : advance (if all then seed else seed.eraseDups) = []) :
    iterateRows all limit seed advance = if all then seed else seed.eraseDups := by
  unfold iterateRows
  set init := if all then seed else seed.eraseDups
  cases limit with
  | zero => rfl
  | succ n =>
    unfold iterateRows.go
    dsimp only
    by_cases hempty : init.isEmpty = true
    · simp [hempty]
    · simp only [hempty, ↓reduceIte]
      rw [h]
      have hfresh : (if all then ([] : Table) else [].eraseDups.filter (!init.contains ·)) = [] := by
        cases all <;> rfl
      simp only [hfresh, List.append_nil]
      cases n with
      | zero => rfl
      | succ k => rfl

theorem iteration_run_of_impossible_edges (spec : Iteration) (seed links : Table)
    (h : ∀ a ∈ seed, ∀ b ∈ links, test spec.condition (a ++ b) = false) :
    spec.run seed links = if spec.all then seed else seed.eraseDups := by
  apply iterateRows_of_advance_init_nil
  have hjoin : joinRows .inner spec.condition (if spec.all then seed else seed.eraseDups) links = [] := by
    simp only [joinRows, List.filter_eq_nil_iff, List.mem_flatMap, List.mem_map]
    rintro r ⟨a, ha, b, hb, rfl⟩
    have ha' : a ∈ seed := by
      cases hall : spec.all <;> simp only [hall, ↓reduceIte, Bool.false_eq_true] at ha
      · exact mem_of_mem_eraseDups ha
      · exact ha
    simp [h a ha' b hb]
  simp [hjoin]

theorem iteration_run_empty_links (spec : Iteration) (seed : Table) :
    spec.run seed [] = if spec.all then seed else seed.eraseDups :=
  iteration_run_of_impossible_edges spec seed [] (fun _ _ _ hb => by nomatch hb)

theorem iteration_run_unsat_condition (spec : Iteration) (seed links : Table)
    (h : ∀ r, test spec.condition r = false) :
    spec.run seed links = if spec.all then seed else seed.eraseDups :=
  iteration_run_of_impossible_edges spec seed links (fun a _ b _ => h (a ++ b))

theorem iterateRows_nil_seed (all : Bool) (limit : Nat) (advance : Table → Table) :
    iterateRows all limit [] advance = [] := by
  unfold iterateRows
  have hinit : (if all then ([] : Table) else [].eraseDups) = [] := by cases all <;> rfl
  rw [hinit]
  cases limit with
  | zero => rfl
  | succ n => rfl

private theorem iterateRows_go_nodup (advance : Table → Table) :
    ∀ (n : Nat) (acc delta : Table), acc.Nodup →
      (iterateRows.go false advance acc delta n).Nodup
  | 0, _, _, hacc => hacc
  | n + 1, acc, delta, hacc => by
    unfold iterateRows.go
    dsimp only
    split
    · exact hacc
    · apply iterateRows_go_nodup advance n
      have hfresh_nd : ((advance delta).eraseDups.filter (!acc.contains ·)).Nodup :=
        (nodup_eraseDups _).filter _
      rw [List.nodup_append']
      refine ⟨hacc, hfresh_nd, ?_⟩
      intro x hx hy
      have hfilt := (List.mem_filter.mp hy).2
      have hcont : acc.contains x = true := List.contains_iff_mem.mpr hx
      simp [hcont] at hfilt

theorem iterateRows_false_nodup (limit : Nat) (seed : Table) (advance : Table → Table) :
    (iterateRows false limit seed advance).Nodup :=
  iterateRows_go_nodup advance limit seed.eraseDups seed.eraseDups (nodup_eraseDups seed)

/-! ## Column Bounds and Shifting for Cross-Relation Edge Predicates -/

def exprColsBelow (w : Nat) : Expr → Bool
  | .abs x => exprColsBelow w x
  | .lit _ => true
  | .col i => decide (i < w)
  | .add a b | .mul a b => exprColsBelow w a && exprColsBelow w b

def predColsBelow (w : Nat) : Pred → Bool
  | .const _ | .unknown => true
  | .isNull a => exprColsBelow w a
  | .notDistinct a b | .gt a b | .eq a b => exprColsBelow w a && exprColsBelow w b
  | .and a b | .or a b => predColsBelow w a && predColsBelow w b
  | .neg p => predColsBelow w p

def predKeepColsBelow (w : Nat) : Pred → Pred
  | .and a b => .and (predKeepColsBelow w a) (predKeepColsBelow w b)
  | p => if predColsBelow w p then p else .const true

def exprShiftCols (w : Nat) : Expr → Expr
  | .abs x => .abs (exprShiftCols w x)
  | .lit v => .lit v
  | .col i => .col (w + i)
  | .add a b => .add (exprShiftCols w a) (exprShiftCols w b)
  | .mul a b => .mul (exprShiftCols w a) (exprShiftCols w b)

def predShiftCols (w : Nat) (p : Pred) : Pred :=
  p.mapExpr (exprShiftCols w)

theorem expr_eval_append_left (a b : Row) :
    ∀ e : Expr, exprColsBelow a.length e = true → e.eval (a ++ b) = e.eval a
  | .abs x, h => by simp [Expr.eval, expr_eval_append_left a b x h]
  | .lit _, _ => rfl
  | .col i, h => by
    have hi : i < a.length := of_decide_eq_true h
    simp [Expr.eval, Row.atCol, List.getElem?_append_left hi]
  | .add x y, h => by
    simp only [exprColsBelow, Bool.and_eq_true] at h
    simp [Expr.eval, expr_eval_append_left a b x h.1, expr_eval_append_left a b y h.2]
  | .mul x y, h => by
    simp only [exprColsBelow, Bool.and_eq_true] at h
    simp [Expr.eval, expr_eval_append_left a b x h.1, expr_eval_append_left a b y h.2]

theorem pred_eval_append_left (a b : Row) :
    ∀ p : Pred, predColsBelow a.length p = true → p.eval (a ++ b) = p.eval a
  | .const _, _ => rfl
  | .unknown, _ => rfl
  | .isNull x, h => by simp [Pred.eval, expr_eval_append_left a b x h]
  | .notDistinct x y, h => by
    simp only [predColsBelow, Bool.and_eq_true] at h
    simp [Pred.eval, expr_eval_append_left a b x h.1, expr_eval_append_left a b y h.2]
  | .gt x y, h => by
    simp only [predColsBelow, Bool.and_eq_true] at h
    simp [Pred.eval, expr_eval_append_left a b x h.1, expr_eval_append_left a b y h.2]
  | .eq x y, h => by
    simp only [predColsBelow, Bool.and_eq_true] at h
    simp [Pred.eval, expr_eval_append_left a b x h.1, expr_eval_append_left a b y h.2]
  | .and p q, h => by
    simp only [predColsBelow, Bool.and_eq_true] at h
    simp [Pred.eval, pred_eval_append_left a b p h.1, pred_eval_append_left a b q h.2]
  | .or p q, h => by
    simp only [predColsBelow, Bool.and_eq_true] at h
    simp [Pred.eval, pred_eval_append_left a b p h.1, pred_eval_append_left a b q h.2]
  | .neg p, h => by simp [Pred.eval, pred_eval_append_left a b p h]

theorem pred_test_keepColsBelow_append (a b : Row) :
    ∀ p : Pred, test p a = true → test (predKeepColsBelow a.length p) (a ++ b) = true
  | .and p q, h => by
    simp only [test_and, Bool.and_eq_true] at h
    simp only [predKeepColsBelow, test_and, Bool.and_eq_true]
    exact ⟨pred_test_keepColsBelow_append a b p h.1, pred_test_keepColsBelow_append a b q h.2⟩
  | .const v, h => by simp [predKeepColsBelow, predColsBelow]; exact h
  | .unknown, h => by simp [test, Pred.eval, Truth.accept] at h
  | .isNull x, h => by
    unfold predKeepColsBelow
    split
    · next hc => simp only [test, pred_eval_append_left a b _ hc]; exact h
    · rfl
  | .notDistinct x y, h => by
    unfold predKeepColsBelow
    split
    · next hc => simp only [test, pred_eval_append_left a b _ hc]; exact h
    · rfl
  | .gt x y, h => by
    unfold predKeepColsBelow
    split
    · next hc => simp only [test, pred_eval_append_left a b _ hc]; exact h
    · rfl
  | .eq x y, h => by
    unfold predKeepColsBelow
    split
    · next hc => simp only [test, pred_eval_append_left a b _ hc]; exact h
    · rfl
  | .or p q, h => by
    unfold predKeepColsBelow
    split
    · next hc => simp only [test, pred_eval_append_left a b _ hc]; exact h
    · rfl
  | .neg p, h => by
    unfold predKeepColsBelow
    split
    · next hc => simp only [test, pred_eval_append_left a b _ hc]; exact h
    · rfl

theorem expr_eval_shiftCols_append (a b : Row) :
    ∀ e : Expr, (exprShiftCols a.length e).eval (a ++ b) = e.eval b
  | .abs x => by simp [exprShiftCols, Expr.eval, expr_eval_shiftCols_append a b x]
  | .lit _ => rfl
  | .col i => by
    simp [exprShiftCols, Expr.eval, Row.atCol,
      List.getElem?_append_right (Nat.le_add_right a.length i)]
  | .add x y => by
    simp [exprShiftCols, Expr.eval,
      expr_eval_shiftCols_append a b x, expr_eval_shiftCols_append a b y]
  | .mul x y => by
    simp [exprShiftCols, Expr.eval,
      expr_eval_shiftCols_append a b x, expr_eval_shiftCols_append a b y]

theorem pred_eval_shiftCols_append (a b : Row) (p : Pred) :
    (predShiftCols a.length p).eval (a ++ b) = p.eval b :=
  Pred.map_eval (exprShiftCols a.length) (a ++ b) b (expr_eval_shiftCols_append a b) p

theorem pred_test_shiftCols_append (a b : Row) (p : Pred) :
    test (predShiftCols a.length p) (a ++ b) = test p b :=
  congrArg Truth.accept (pred_eval_shiftCols_append a b p)

/-! ## Cell Order Properties -/

private theorem cell_compare?_self_ne_gt (x : Cell) : x.compare? x ≠ some .gt := by
  cases x with
  | scalar a =>
    cases a with
    | null => simp [Cell.compare?]
    | num q => simp [Cell.compare?]
    | text s =>
      simp only [Cell.compare?, ne_eq, Option.some.injEq]
      have h : compare s s = .eq := Std.ReflOrd.compare_self
      rw [h]; decide
    | bool b => cases b <;> decide
    | date d | timestamp d | interval d =>
      simp only [Cell.compare?, ne_eq, Option.some.injEq]
      have h : compare d d = .eq := Std.ReflOrd.compare_self
      rw [h]; decide
    | binary bs =>
      simp only [Cell.compare?, ne_eq, Option.some.injEq]
      have h : compare bs bs = .eq := Std.ReflOrd.compare_self
      rw [h]; decide
  | array _ | record _ | map _ => simp [Cell.compare?]

private theorem cell_compare?_gt_asym (x y : Cell) (h : x.compare? y = some .gt) :
    y.compare? x ≠ some .gt := by
  cases x with
  | scalar a =>
    cases y with
    | scalar b =>
      cases a <;> cases b <;> simp only [Cell.compare?] at h ⊢
      all_goals try exact absurd h (by decide)
      · -- num
        rename_i p q
        simp only [Option.some.injEq, ne_eq] at h ⊢
        split at h
        · cases h
        · next h1 =>
          split at h
          · cases h
          · next h2 =>
            have hqp : q < p := (lt_trichotomy p q).resolve_left h1 |>.resolve_left h2
            simp [hqp]
      · -- bool
        rename_i p q
        cases p <;> cases q <;> simp_all [compare]
      · -- text
        rename_i p q
        simp only [Option.some.injEq, ne_eq] at h ⊢
        have hswap : compare q p = (compare p q).swap := (Std.OrientedOrd.eq_swap (a := q) (b := p)).symm
        rw [hswap, h]; decide
      · -- binary
        rename_i p q
        simp only [Option.some.injEq, ne_eq] at h ⊢
        have hswap : compare q p = (compare p q).swap := (Std.OrientedOrd.eq_swap (a := q) (b := p)).symm
        rw [hswap, h]; decide
      · -- date
        rename_i p q
        simp only [Option.some.injEq, ne_eq] at h ⊢
        have hswap : compare q p = (compare p q).swap := (Std.OrientedOrd.eq_swap (a := q) (b := p)).symm
        rw [hswap, h]; decide
      · -- timestamp
        rename_i p q
        simp only [Option.some.injEq, ne_eq] at h ⊢
        have hswap : compare q p = (compare p q).swap := (Std.OrientedOrd.eq_swap (a := q) (b := p)).symm
        rw [hswap, h]; decide
      · -- interval
        rename_i p q
        simp only [Option.some.injEq, ne_eq] at h ⊢
        have hswap : compare q p = (compare p q).swap := (Std.OrientedOrd.eq_swap (a := q) (b := p)).symm
        rw [hswap, h]; decide
    | array _ | record _ | map _ => simp [Cell.compare?] at h
  | array _ | record _ | map _ => simp [Cell.compare?] at h

/-! ## Certified Unsatisfiability Analysis for Graph Edge Predicates -/

def predConjuncts : Pred → List Pred
  | .and a b => predConjuncts a ++ predConjuncts b
  | p => [p]

theorem test_of_mem_predConjuncts {p c : Pred} {r : Row}
    (hp : test p r = true) (hc : c ∈ predConjuncts p) : test c r = true := by
  induction p with
  | and a b iha ihb =>
    simp only [test_and, Bool.and_eq_true] at hp
    simp only [predConjuncts, List.mem_append] at hc
    rcases hc with h | h
    · exact iha hp.1 h
    · exact ihb hp.2 h
  | _ =>
    simp only [predConjuncts, List.mem_singleton] at hc
    exact hc ▸ hp

private def eqPairsOf (cs : List Pred) : List (Expr × Expr) :=
  cs.flatMap fun
    | .eq a b | .notDistinct a b => [(a, b), (b, a)]
    | _ => []

private def seedBindings (cs : List Pred) : List (Expr × Cell) :=
  cs.flatMap fun
    | .eq e (.lit v) | .eq (.lit v) e
    | .notDistinct e (.lit v) | .notDistinct (.lit v) e => [(e, v), (.lit v, v)]
    | .isNull e => [(e, .null)]
    | _ => []

private def stepBindings (pairs : List (Expr × Expr)) (known : List (Expr × Cell)) :
    List (Expr × Cell) :=
  let extra := pairs.flatMap fun (a, b) =>
    known.filterMap fun (e, v) =>
      if e == a && !(known.any fun (e', v') => e' == b && v' == v) then some (b, v) else none
  known ++ extra

private def propagateBindings (pairs : List (Expr × Expr)) :
    Nat → List (Expr × Cell) → List (Expr × Cell)
  | 0, known => known
  | n + 1, known =>
    let next := stepBindings pairs known
    if next.length == known.length then known else propagateBindings pairs n next

private theorem eqPairsOf_sound (cs : List Pred) (r : Row)
    (hcs : ∀ c ∈ cs, test c r = true) :
    ∀ p ∈ eqPairsOf cs, p.1.eval r = p.2.eval r := by
  intro p hp
  simp only [eqPairsOf, List.mem_flatMap] at hp
  rcases hp with ⟨c, hc, hpc⟩
  have htr := hcs c hc
  cases c with
  | eq a b =>
    have heq : a.eval r ≠ .null ∧ a.eval r = b.eval r :=
      (Pred.eq_spec r a b).mp (by
        cases he : (Pred.eq a b).eval r with
        | none => simp [test, Truth.accept, he] at htr
        | some bv => cases bv <;> simp [test, Truth.accept, he] at htr; rfl)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpc
    rcases hpc with rfl | rfl
    · exact heq.2
    · exact heq.2.symm
  | notDistinct a b =>
    have heq : a.eval r = b.eval r := by
      simp only [test, Pred.eval, Truth.accept, Option.getD_some, decide_eq_true_eq] at htr
      exact htr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpc
    rcases hpc with rfl | rfl
    · exact heq
    · exact heq.symm
  | _ => simp at hpc

private theorem seedBindings_sound (cs : List Pred) (r : Row)
    (hcs : ∀ c ∈ cs, test c r = true) :
    ∀ kv ∈ seedBindings cs, kv.1.eval r = kv.2 := by
  intro kv hkv
  simp only [seedBindings, List.mem_flatMap] at hkv
  rcases hkv with ⟨c, hc, hmem⟩
  have htr := hcs c hc
  cases c with
  | eq a b =>
    have heq : a.eval r ≠ .null ∧ a.eval r = b.eval r :=
      (Pred.eq_spec r a b).mp (by
        cases he : (Pred.eq a b).eval r with
        | none => simp [test, Truth.accept, he] at htr
        | some bv => cases bv <;> simp [test, Truth.accept, he] at htr; rfl)
    cases a <;> cases b <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    all_goals rcases hmem with rfl | rfl <;> first | exact heq.2 | exact heq.2.symm | rfl
  | notDistinct a b =>
    have heq : a.eval r = b.eval r := by
      simp only [test, Pred.eval, Truth.accept, Option.getD_some, decide_eq_true_eq] at htr
      exact htr
    cases a <;> cases b <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    all_goals rcases hmem with rfl | rfl <;> first | exact heq | exact heq.symm | rfl
  | isNull a =>
    have hnull : a.eval r = .null := by
      simp only [test, Pred.eval, Truth.accept, Option.getD_some, decide_eq_true_eq] at htr
      exact htr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl
    exact hnull
  | _ => simp at hmem

private theorem stepBindings_sound (pairs : List (Expr × Expr)) (known : List (Expr × Cell))
    (r : Row)
    (hpairs : ∀ p ∈ pairs, p.1.eval r = p.2.eval r)
    (hknown : ∀ kv ∈ known, kv.1.eval r = kv.2) :
    ∀ kv ∈ stepBindings pairs known, kv.1.eval r = kv.2 := by
  intro kv hkv
  simp only [stepBindings, List.mem_append, List.mem_flatMap, List.mem_filterMap] at hkv
  rcases hkv with h | ⟨⟨a, b⟩, hab, ⟨e, v⟩, hev, hsome⟩
  · exact hknown kv h
  · split at hsome
    · next hcond =>
      simp only [Option.some.injEq] at hsome
      subst hsome
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      have he : e.eval r = v := hknown (e, v) hev
      have hpe : a.eval r = b.eval r := hpairs (a, b) hab
      rw [← hpe, ← hcond.1, he]
    · cases hsome

private theorem propagateBindings_sound (pairs : List (Expr × Expr)) (r : Row)
    (hpairs : ∀ p ∈ pairs, p.1.eval r = p.2.eval r) :
    ∀ (n : Nat) (known : List (Expr × Cell)),
      (∀ kv ∈ known, kv.1.eval r = kv.2) →
      ∀ kv ∈ propagateBindings pairs n known, kv.1.eval r = kv.2
  | 0, _, hknown => hknown
  | n + 1, known, hknown => by
    unfold propagateBindings
    dsimp only
    split
    · exact hknown
    · exact propagateBindings_sound pairs r hpairs n _
        (stepBindings_sound pairs known r hpairs hknown)

private def isNullConstrained (e : Expr) (cs : List Pred) : Bool :=
  cs.any fun
    | .eq a b => a == e || b == e
    | .gt a b => a == e || b == e
    | _ => false

private def knownContradiction (cs : List Pred) (known : List (Expr × Cell)) : Bool :=
  known.any (fun (e1, v1) => known.any fun (e2, v2) => e1 == e2 && v1 != v2) ||
  known.any (fun (e, v) => v == .null && isNullConstrained e cs) ||
  cs.any fun c => match c with
    | .gt a b => known.any fun (ea, va) =>
        ea == a && known.any fun (eb, vb) => eb == b && va.sqlGt vb != some true
    | .neg (.eq a b) => known.any fun (ea, va) =>
        ea == a && va != .null && known.any fun (eb, vb) => eb == b && va == vb
    | .neg (.notDistinct a b) => known.any fun (ea, va) =>
        ea == a && known.any fun (eb, vb) => eb == b && va == vb
    | .neg (.isNull e) => known.any fun (e', v) => e' == e && v == .null
    | _ => false

private theorem knownContradiction_sound (cs : List Pred) (known : List (Expr × Cell)) (r : Row)
    (hcs : ∀ c ∈ cs, test c r = true)
    (hknown : ∀ kv ∈ known, kv.1.eval r = kv.2)
    (hcontra : knownContradiction cs known = true) : False := by
  unfold knownContradiction at hcontra
  simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hcontra
  rcases hcontra with (⟨⟨e1, v1⟩, h1, ⟨e2, v2⟩, h2, heq, hne⟩ | ⟨⟨e, v⟩, h1, hv, hnc⟩) | ⟨c, hc, href⟩
  · have hv1 := hknown (e1, v1) h1
    have hv2 := hknown (e2, v2) h2
    subst heq
    exact hne (hv1.symm.trans hv2)
  · subst hv
    have he : e.eval r = .null := hknown (e, .null) h1
    simp only [isNullConstrained, List.any_eq_true] at hnc
    rcases hnc with ⟨c, hc, hmatch⟩
    have htr := hcs c hc
    cases c with
    | eq a b =>
      simp only [Bool.or_eq_true, beq_iff_eq] at hmatch
      have hspec : a.eval r ≠ .null ∧ a.eval r = b.eval r :=
        (Pred.eq_spec r a b).mp (by
          cases hv' : (Pred.eq a b).eval r with
          | none => simp [test, Truth.accept, hv'] at htr
          | some bv => cases bv <;> simp [test, Truth.accept, hv'] at htr; rfl)
      rcases hmatch with rfl | rfl
      · exact hspec.1 he
      · exact hspec.1 (hspec.2.trans he)
    | gt a b =>
      simp only [Bool.or_eq_true, beq_iff_eq] at hmatch
      have hspec : (a.eval r).compare? (b.eval r) = some .gt :=
        (Pred.gt_spec r a b).mp (by
          cases hv' : (Pred.gt a b).eval r with
          | none => simp [test, Truth.accept, hv'] at htr
          | some bv => cases bv <;> simp [test, Truth.accept, hv'] at htr; rfl)
      rcases hmatch with rfl | rfl
      · rw [he] at hspec; cases b.eval r <;> simp [Cell.compare?, Cell.null] at hspec
      · rw [he] at hspec; cases a.eval r with
        | scalar s => cases s <;> simp [Cell.compare?, Cell.null] at hspec
        | array _ | record _ | map _ => simp [Cell.compare?, Cell.null] at hspec
    | _ => simp at hmatch
  · have htr := hcs c hc
    cases c with
    | gt a b =>
      simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at href
      rcases href with ⟨⟨ea, va⟩, ha, rfl, ⟨eb, vb⟩, hb, rfl, hne⟩
      have hva := hknown (ea, va) ha
      have hvb := hknown (eb, vb) hb
      have hgt : (Pred.gt ea eb).eval r = some true := by
        cases hv' : (Pred.gt ea eb).eval r with
        | none => simp [test, Truth.accept, hv'] at htr
        | some bv => cases bv <;> simp [test, Truth.accept, hv'] at htr; rfl
      simp only [Pred.eval, hva, hvb] at hgt
      exact hne hgt
    | neg p =>
      cases p with
      | eq a b =>
        simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at href
        rcases href with ⟨⟨ea, va⟩, ha, ⟨rfl, hnn⟩, ⟨eb, vb⟩, hb, rfl, rfl⟩
        have hva := hknown (ea, va) ha
        have hvb := hknown (eb, va) hb
        have hneg : (Pred.neg (.eq ea eb)).eval r = some true := by
          cases hv' : (Pred.neg (.eq ea eb)).eval r with
          | none => simp [test, Truth.accept, hv'] at htr
          | some bv => cases bv <;> simp [test, Truth.accept, hv'] at htr; rfl
        have hfalse : (Pred.eq ea eb).eval r = some false := (Pred.neg_spec r _).mp hneg
        simp [Pred.eval, Cell.sqlEq, hva, hvb, hnn] at hfalse
      | notDistinct a b =>
        simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at href
        rcases href with ⟨⟨ea, va⟩, ha, rfl, ⟨eb, vb⟩, hb, rfl, rfl⟩
        have hva := hknown (ea, va) ha
        have hvb := hknown (eb, va) hb
        simp [test, Pred.eval, Truth.neg, Truth.accept, hva, hvb] at htr
      | isNull e =>
        simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at href
        rcases href with ⟨⟨e', v⟩, he', rfl, rfl⟩
        have hv := hknown (e', .null) he'
        simp [test, Pred.eval, Truth.neg, Truth.accept, hv] at htr
      | _ => simp at href
    | _ => simp at href

private def pairwiseContradiction (cs : List Pred) : Bool :=
  cs.any fun c => match c with
    | .neg p => cs.contains p
    | .gt a b =>
      cs.contains (.gt b a) || cs.contains (.eq a b) || cs.contains (.eq b a) ||
        cs.contains (.notDistinct a b) || cs.contains (.notDistinct b a)
    | _ => false

private theorem pairwiseContradiction_sound (cs : List Pred) (r : Row)
    (hcs : ∀ c ∈ cs, test c r = true)
    (hpair : pairwiseContradiction cs = true) : False := by
  unfold pairwiseContradiction at hpair
  rcases List.any_eq_true.mp hpair with ⟨c, hc, hmatch⟩
  have htr := hcs c hc
  cases c with
  | neg p =>
    have hp : p ∈ cs := List.contains_iff_mem.mp hmatch
    have htp := hcs p hp
    have hpe : p.eval r = some true := by
      cases hv : p.eval r with
      | none => simp [test, Truth.accept, hv] at htp
      | some bv => cases bv <;> simp [test, Truth.accept, hv] at htp; rfl
    simp [test, Pred.eval, Truth.neg, Truth.accept, hpe] at htr
  | gt a b =>
    have hgt : (a.eval r).compare? (b.eval r) = some .gt :=
      (Pred.gt_spec r a b).mp (by
        cases hv : (Pred.gt a b).eval r with
        | none => simp [test, Truth.accept, hv] at htr
        | some bv => cases bv <;> simp [test, Truth.accept, hv] at htr; rfl)
    simp only [Bool.or_eq_true, List.contains_iff_mem] at hmatch
    rcases hmatch with (((h1 | h2) | h3) | h4) | h5
    · have ht := hcs _ h1
      have hgt2 : (b.eval r).compare? (a.eval r) = some .gt :=
        (Pred.gt_spec r b a).mp (by
          cases hv : (Pred.gt b a).eval r with
          | none => simp [test, Truth.accept, hv] at ht
          | some bv => cases bv <;> simp [test, Truth.accept, hv] at ht; rfl)
      exact cell_compare?_gt_asym _ _ hgt hgt2
    · have ht := hcs _ h2
      have heq : a.eval r = b.eval r := ((Pred.eq_spec r a b).mp (by
        cases hv : (Pred.eq a b).eval r with
        | none => simp [test, Truth.accept, hv] at ht
        | some bv => cases bv <;> simp [test, Truth.accept, hv] at ht; rfl)).2
      rw [heq] at hgt
      exact cell_compare?_self_ne_gt _ hgt
    · have ht := hcs _ h3
      have heq : b.eval r = a.eval r := ((Pred.eq_spec r b a).mp (by
        cases hv : (Pred.eq b a).eval r with
        | none => simp [test, Truth.accept, hv] at ht
        | some bv => cases bv <;> simp [test, Truth.accept, hv] at ht; rfl)).2
      rw [heq] at hgt
      exact cell_compare?_self_ne_gt _ hgt
    · have ht := hcs _ h4
      have heq : a.eval r = b.eval r := by
        simp only [test, Pred.eval, Truth.accept, Option.getD_some, decide_eq_true_eq] at ht
        exact ht
      rw [heq] at hgt
      exact cell_compare?_self_ne_gt _ hgt
    · have ht := hcs _ h5
      have heq : b.eval r = a.eval r := by
        simp only [test, Pred.eval, Truth.accept, Option.getD_some, decide_eq_true_eq] at ht
        exact ht
      rw [heq] at hgt
      exact cell_compare?_self_ne_gt _ hgt
  | _ => simp at hmatch

private def atomUnsat : Pred → Bool
  | .const false => true
  | .unknown => true
  | .eq a b => a == .lit .null || b == .lit .null
  | .gt a b => a == .lit .null || b == .lit .null || a == b
  | .neg (.const true) => true
  | .neg (.notDistinct a b) => a == b
  | .neg (.isNull e) => e == .lit .null
  | .or a b => atomUnsat a && atomUnsat b
  | .and a b => atomUnsat a || atomUnsat b
  | _ => false

private theorem atomUnsat_sound : ∀ (p : Pred), atomUnsat p = true → ∀ r, test p r = false
  | .const false, _, _ => rfl
  | .unknown, _, _ => rfl
  | .eq a b, h, r => by
    simp only [atomUnsat, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | rfl
    · simp [test, Pred.eval, Expr.eval, Cell.sqlEq, Truth.accept]
    · simp [test, Pred.eval, Expr.eval, Cell.sqlEq, Truth.accept]
  | .gt a b, h, r => by
    simp only [atomUnsat, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with (rfl | rfl) | rfl
    · cases b.eval r <;> simp [test, Pred.eval, Expr.eval, Cell.sqlGt, Cell.compare?, Cell.null, Truth.accept]
    · cases a.eval r with
      | scalar s => cases s <;> simp [test, Pred.eval, Expr.eval, Cell.sqlGt, Cell.compare?, Cell.null, Truth.accept]
      | array _ | record _ | map _ => simp [test, Pred.eval, Expr.eval, Cell.sqlGt, Cell.compare?, Cell.null, Truth.accept]
    · cases hv : (a.eval r).compare? (a.eval r) with
      | none => simp [test, Pred.eval, Cell.sqlGt, hv, Truth.accept]
      | some ord =>
        cases ord with
        | lt | eq => simp [test, Pred.eval, Cell.sqlGt, hv, Truth.accept]
        | gt => exact absurd hv (cell_compare?_self_ne_gt _)
  | .neg p, h, r => by
    cases p with
    | const b =>
      cases b
      · simp [atomUnsat] at h
      · rfl
    | notDistinct a b =>
      have hab : a = b := eq_of_beq h
      subst hab
      simp [test, Pred.eval, Truth.neg, Truth.accept]
    | isNull e =>
      have he : e = .lit .null := eq_of_beq h
      subst he
      rfl
    | _ => simp [atomUnsat] at h
  | .or a b, h, r => by
    simp only [atomUnsat, Bool.and_eq_true] at h
    have ha := atomUnsat_sound a h.1 r
    have hb := atomUnsat_sound b h.2 r
    cases hva : a.eval r <;> cases hvb : b.eval r
    all_goals simp_all [test, Pred.eval, Truth.or, Truth.accept]
    all_goals (rename_i ba; cases ba <;> simp_all [Truth.or, Truth.accept])
    all_goals (rename_i bb; cases bb <;> simp_all [Truth.or, Truth.accept])
  | .and a b, h, r => by
    simp only [atomUnsat, Bool.or_eq_true] at h
    simp only [test_and]
    rcases h with ha | hb
    · rw [atomUnsat_sound a ha r]; rfl
    · rw [atomUnsat_sound b hb r, Bool.and_false]
  | .const true, h, _ => by simp [atomUnsat] at h
  | .isNull _, h, _ => by simp [atomUnsat] at h
  | .notDistinct _ _, h, _ => by simp [atomUnsat] at h

/-- Sound unsatisfiability check for relational edge and label predicates. -/
def predUnsatisfiable (p : Pred) : Bool :=
  let s := p.simplify
  let cs := predConjuncts s
  let pairs := eqPairsOf cs
  let known := propagateBindings pairs pairs.length (seedBindings cs)
  cs.any atomUnsat || pairwiseContradiction cs || knownContradiction cs known

theorem predUnsatisfiable_sound (p : Pred) (h : predUnsatisfiable p = true) (r : Row) :
    test p r = false := by
  cases ht : test p r with
  | false => rfl
  | true =>
    exfalso
    have htr : test p.simplify r = true := by simpa [test, Pred.sound] using ht
    have hcs : ∀ c ∈ predConjuncts p.simplify, test c r = true :=
      fun c hc => test_of_mem_predConjuncts htr hc
    unfold predUnsatisfiable at h
    simp only [Bool.or_eq_true] at h
    rcases h with (hatom | hpair) | hknown
    · rcases List.any_eq_true.mp hatom with ⟨c, hc, hu⟩
      have := atomUnsat_sound c hu r
      rw [hcs c hc] at this
      cases this
    · exact pairwiseContradiction_sound _ r hcs hpair
    · have hpairs := eqPairsOf_sound _ r hcs
      have hseed := seedBindings_sound _ r hcs
      have hprop := propagateBindings_sound _ r hpairs _ _ hseed
      exact knownContradiction_sound _ _ r hcs hprop hknown

/-! ## Certified DAG Properties (via `Property.correct`) -/

private theorem matchBag_nil_right (ys : Table) : matchBag true ys [] = [] := by
  induction ys with
  | nil => rfl
  | cons y ys ih => simpa [matchBag] using ih

private theorem matchBag_mem_left (keep : Bool) :
    ∀ (xs ys : Table) {z : Row}, z ∈ matchBag keep xs ys → z ∈ xs
  | [], _, _, hz => by nomatch hz
  | x :: xs, ys, z, hz => by
    simp only [matchBag] at hz
    split at hz
    · rcases List.mem_cons.mp hz with rfl | hz'
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem x (matchBag_mem_left keep xs (ys.erase x) hz')
    · exact List.mem_cons_of_mem x (matchBag_mem_left keep xs (ys.erase x) hz)

private theorem matchBag_nodup_of_nodup (keep : Bool) :
    ∀ (xs ys : Table), xs.Nodup → (matchBag keep xs ys).Nodup
  | [], _, _ => List.nodup_nil
  | x :: xs, ys, hnd => by
    rcases List.nodup_cons.mp hnd with ⟨hx, hxs⟩
    simp only [matchBag]
    split
    · refine List.nodup_cons.mpr ⟨?_, matchBag_nodup_of_nodup keep xs (ys.erase x) hxs⟩
      intro hmem
      exact hx (matchBag_mem_left keep xs (ys.erase x) hmem)
    · exact matchBag_nodup_of_nodup keep xs (ys.erase x) hxs

/-- Certified emptiness property over relational DAG nodes. -/
def emptyTableProperty : Property Bool where
  derive get
    | .values _ rows => rows.isEmpty
    | .tableFunctionScan fn => fn.size == 0
    | .filter p i => get i || predUnsatisfiable p
    | .project _ i => get i
    | .calc p _ i => get i || predUnsatisfiable p
    | .join k p i j => match k with
      | .inner | .semi => get i || get j || predUnsatisfiable p
      | .anti | .left _ => get i
      | .right _ => get j
      | .full _ _ => get i && get j
    | .correlate k p fetch i j => match k with
      | .inner | .semi => get i || get j || predUnsatisfiable p || fetch == some 0
      | .anti | .left _ => get i
      | .right _ => get j
      | .full _ _ => get i && get j
    | .sort _ _ fetch i => get i || fetch == some 0
    | .window _ i => get i
    | .union _ i j => get i && get j
    | .intersect _ i j => get i || get j
    | .minus _ i _ => get i
    | .exchange _ i | .sortExchange _ _ i | .tableSpool i
    | .uncollect _ _ i | .snapshot _ _ _ i | .matchRows _ i
    | .repeatUnion _ i _ | .asofJoin _ i _ => get i
    | .aggregate spec i => get i && !spec.keys.isEmpty && spec.sets.isNone
    | .scan _ | .tableModify _ _ _ => false
  holds flag t := flag = true → t = []
  empty := by intro h; cases h
  sound := by
    intro db _ a b hab n h
    cases n with
    | scan _ => cases h
    | tableModify _ _ _ => cases h
    | values _ rows =>
      simpa [Node.exec] using List.isEmpty_iff.mp h
    | tableFunctionScan fn =>
      cases fn with
      | series start stop step =>
        have hsz : (TableFunction.series start stop step).size = 0 := eq_of_beq h
        simp [Node.exec, TableFunction.run, hsz]
    | filter p i =>
      simp only [Bool.or_eq_true] at h
      rcases h with hi | hu
      · simp [Node.exec, hab i hi]
      · simp [Node.exec, List.filter_eq_nil_iff, predUnsatisfiable_sound p hu]
    | project es i =>
      simp [Node.exec, hab i h]
    | «calc» p es i =>
      simp only [Bool.or_eq_true] at h
      rcases h with hi | hu
      · simp [Node.exec, hab i hi]
      · have hfilt : (b i).filter (test p) = [] := by
          simp [List.filter_eq_nil_iff, predUnsatisfiable_sound p hu]
        simp [Node.exec, hfilt]
    | join k p i j =>
      cases k with
      | inner =>
        simp only [Bool.or_eq_true] at h
        rcases h with (hi | hj) | hu
        · simp [Node.exec, joinRows, hab i hi]
        · simp [Node.exec, joinRows, hab j hj]
        · simp [Node.exec, joinRows, List.filter_eq_nil_iff, predUnsatisfiable_sound p hu]
      | semi =>
        simp only [Bool.or_eq_true] at h
        rcases h with (hi | hj) | hu
        · simp [Node.exec, joinRows, hab i hi]
        · simp [Node.exec, joinRows, hab j hj, limitRows]
        · simp [Node.exec, joinRows, limitRows, List.filter_eq_nil_iff, predUnsatisfiable_sound p hu]
      | anti =>
        simp [Node.exec, joinRows, hab i h]
      | left w =>
        simp [Node.exec, joinRows, hab i h]
      | right w =>
        simp [Node.exec, joinRows, hab j h, limitRows, extend]
      | full u v =>
        simp only [Bool.and_eq_true] at h
        simp [Node.exec, joinRows, hab i h.1, hab j h.2]
    | correlate k p fetch i j =>
      cases k with
      | inner =>
        simp only [Bool.or_eq_true, beq_iff_eq] at h
        rcases h with ((hi | hj) | hu) | hf
        · cases fetch <;> simp [Node.exec, joinRows, hab i hi]
        · cases fetch <;> simp [Node.exec, joinRows, hab j hj, limitRows, extend]
        · cases fetch with
          | none =>
            simp [Node.exec, joinRows, List.filter_eq_nil_iff, predUnsatisfiable_sound p hu]
          | some m =>
            have hfilt : ∀ x, (b j).filter (fun y => test p (x ++ y)) = [] := fun x => by
              simp [List.filter_eq_nil_iff, predUnsatisfiable_sound p hu]
            simp [Node.exec, joinRows, hfilt, limitRows, extend]
        · subst hf
          simp [Node.exec, joinRows, limitRows, extend]
      | semi =>
        simp only [Bool.or_eq_true, beq_iff_eq] at h
        rcases h with ((hi | hj) | hu) | hf
        · simp [Node.exec, joinRows, hab i hi]
        · cases fetch <;> simp [Node.exec, joinRows, hab j hj, limitRows]
        · have hfilt : ∀ x, (b j).filter (fun y => test p (x ++ y)) = [] := fun x => by
            simp [List.filter_eq_nil_iff, predUnsatisfiable_sound p hu]
          cases fetch <;> simp [Node.exec, joinRows, hfilt, limitRows]
        · subst hf
          simp [Node.exec, joinRows, limitRows]
      | anti =>
        simp [Node.exec, joinRows, hab i h]
      | left w =>
        simp [Node.exec, joinRows, hab i h]
      | right w =>
        cases fetch <;> simp [Node.exec, joinRows, hab j h, limitRows, extend]
      | full u v =>
        simp only [Bool.and_eq_true] at h
        simp [Node.exec, joinRows, hab i h.1, hab j h.2]
    | sort keys offset fetch i =>
      simp only [Bool.or_eq_true, beq_iff_eq] at h
      rcases h with hi | hf
      · have hord : orderRows keys (b i) = [] := by
          have hp := orderRows_perm keys (b i)
          rw [hab i hi] at hp
          exact List.Perm.nil_eq hp.symm
        cases fetch <;> simp [Node.exec, hord, limitRows]
      · subst hf
        simp [Node.exec, limitRows]
    | window spec i =>
      simp [Node.exec, Window.run, hab i h]
    | union all i j =>
      simp only [Bool.and_eq_true] at h
      cases all <;> simp [Node.exec, setRows, hab i h.1, hab j h.2]
    | intersect all i j =>
      simp only [Bool.or_eq_true] at h
      rcases h with hi | hj
      · cases all <;> simp [Node.exec, setRows, matchBag, hab i hi]
      · simp [Node.exec, hab j hj, matchBag_nil_right]
    | minus all i j =>
      cases all <;> simp [Node.exec, setRows, matchBag, hab i h]
    | exchange _ i =>
      exact hab i h
    | tableSpool i =>
      exact hab i h
    | sortExchange _ keys i =>
      have hp := orderRows_perm keys (b i)
      rw [hab i h] at hp
      exact List.Perm.nil_eq hp.symm
    | uncollect c ord i =>
      simp [Node.exec, hab i h]
    | snapshot s e t i =>
      simp [Node.exec, hab i h]
    | matchRows ps i =>
      simp [Node.exec, matchSequence, hab i h]
      rfl
    | repeatUnion spec i j =>
      simp [Node.exec, Iteration.run, hab i h, iterateRows_nil_seed]
    | asofJoin spec i j =>
      simp [Node.exec, AsOf.run, hab i h]
    | aggregate spec i =>
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
        Option.isNone_iff_eq_none] at h
      rcases h with ⟨⟨hi, hkeys⟩, hsets⟩
      have hne : (List.range spec.keys.length).isEmpty = false := by
        cases hk : spec.keys with
        | nil => exact absurd hk hkeys
        | cons _ _ => rfl
      simp [Node.exec, Grouping.run, hab i hi, hsets, hne]

private theorem iterateRows_go_width (all : Bool) (w : Nat) (advance : Table → Table)
    (hadv : ∀ d, ∀ r ∈ advance d, r.length = w) :
    ∀ (n : Nat) (acc delta : Table),
      (∀ r ∈ acc, r.length = w) →
      ∀ r ∈ iterateRows.go all advance acc delta n, r.length = w
  | 0, _, _, hacc, r, hr => hacc r hr
  | n + 1, acc, delta, hacc, r, hr => by
    unfold iterateRows.go at hr
    dsimp only at hr
    split at hr
    · exact hacc r hr
    · apply iterateRows_go_width all w advance hadv n _ _ ?_ r hr
      intro x hx
      rcases List.mem_append.mp hx with ha | hf
      · exact hacc x ha
      · cases all
        · simp only [Bool.false_eq_true, ↓reduceIte, List.mem_filter] at hf
          exact hadv delta x (mem_of_mem_eraseDups hf.1)
        · simp only [↓reduceIte] at hf
          exact hadv delta x hf

/-- Certified row-width property over relational DAG nodes. -/
def rowWidthProperty : Property (Option Nat) where
  derive get
    | .values s rows => match rows with
      | [] => some s.length
      | r :: rs => if rs.all (·.length == r.length) then some r.length else none
    | .tableFunctionScan _ => some 1
    | .project es _ => some es.length
    | .calc _ es _ => some es.length
    | .filter _ i | .sort _ _ _ i | .exchange _ i | .sortExchange _ _ i
    | .tableSpool i | .snapshot _ _ _ i | .intersect _ i _ | .minus _ i _ => get i
    | .join k _ i j | .correlate k _ _ i j => match k with
      | .semi | .anti => get i
      | .inner => match get i, get j with
        | some u, some v => some (u + v)
        | _, _ => none
      | .left w => match get i, get j with
        | some u, some v => if v == w then some (u + w) else none
        | _, _ => none
      | .right w => match get i, get j with
        | some u, some v => if u == w then some (w + v) else none
        | _, _ => none
      | .full u v => match get i, get j with
        | some l, some r => if l == u && r == v then some (u + v) else none
        | _, _ => none
    | .union _ i j => match get i, get j with
      | some u, some v => if u == v then some u else none
      | _, _ => none
    | .aggregate spec _ => some (spec.keys.length + spec.calls.length)
    | .window spec i => (get i).map (· + spec.functions.length)
    | .repeatUnion spec i _ => match get i with
      | some w => if spec.project.length == w then some w else none
      | none => none
    | .scan _ | .uncollect _ _ _ | .matchRows _ _ | .asofJoin _ _ _ | .tableModify _ _ _ => none
  holds w? t := ∀ w, w? = some w → ∀ r ∈ t, r.length = w
  empty := by intro w hw; cases hw
  sound := by
    intro db _ a b hab n w hw r hr
    cases n with
    | scan _ | uncollect _ _ _ | matchRows _ _ | asofJoin _ _ _ | tableModify _ _ _ => cases hw
    | values s rows =>
      cases rows with
      | nil => nomatch hr
      | cons hd tl =>
        simp only [Node.exec] at hr
        dsimp only at hw
        split at hw
        · next hall =>
          simp only [Option.some.injEq] at hw
          subst hw
          rcases List.mem_cons.mp hr with rfl | htl
          · rfl
          · exact eq_of_beq (List.all_eq_true.mp hall r htl)
        · cases hw
    | tableFunctionScan fn =>
      cases fn with
      | series start stop step =>
        simp only [Option.some.injEq] at hw; subst hw
        simp only [Node.exec, TableFunction.run, List.mem_map] at hr
        rcases hr with ⟨_, _, rfl⟩
        rfl
    | project es i =>
      simp only [Option.some.injEq] at hw; subst hw
      simp only [Node.exec, List.mem_map] at hr
      rcases hr with ⟨x, _, rfl⟩
      simp [SummonDB.project]
    | «calc» p es i =>
      simp only [Option.some.injEq] at hw; subst hw
      simp only [Node.exec, List.mem_map] at hr
      rcases hr with ⟨x, _, rfl⟩
      simp [SummonDB.project]
    | filter p i =>
      exact hab i w hw r (List.mem_filter.mp hr).1
    | sort keys offset fetch i =>
      have h1 : r ∈ (orderRows keys (b i)).drop offset := by
        cases fetch with
        | none => exact hr
        | some m => exact List.mem_of_mem_take hr
      have h2 : r ∈ orderRows keys (b i) := List.mem_of_mem_drop h1
      exact hab i w hw r ((orderRows_perm keys (b i)).subset h2)
    | exchange _ i => exact hab i w hw r hr
    | tableSpool i => exact hab i w hw r hr
    | sortExchange _ keys i =>
      exact hab i w hw r ((orderRows_perm keys (b i)).subset hr)
    | snapshot _ _ _ i =>
      exact hab i w hw r (List.mem_filter.mp hr).1
    | intersect all i j =>
      have hm := matchBag_mem_left true _ _ hr
      have hm' : r ∈ b i := by
        cases all
        · exact mem_of_mem_eraseDups hm
        · exact hm
      exact hab i w hw r hm'
    | minus all i j =>
      have hm := matchBag_mem_left false _ _ hr
      have hm' : r ∈ b i := by
        cases all
        · exact mem_of_mem_eraseDups hm
        · exact hm
      exact hab i w hw r hm'
    | union all i j =>
      dsimp only at hw
      cases hai : a i <;> cases haj : a j <;> simp only [hai, haj] at hw
      · cases hw
      · cases hw
      · cases hw
      · rename_i u v
        split at hw
        · next huv =>
          have heq : u = v := eq_of_beq huv
          subst heq
          simp only [Option.some.injEq] at hw
          subst hw
          have hm : r ∈ b i ++ b j := by
            cases all
            · exact mem_of_mem_eraseDups hr
            · exact hr
          rcases List.mem_append.mp hm with h1 | h2
          · exact hab i u hai r h1
          · exact hab j u haj r h2
        · cases hw
    | join k p i j =>
      dsimp only at hw
      cases k with
      | semi => exact hab i w hw r (List.mem_filter.mp hr).1
      | anti => exact hab i w hw r (List.mem_filter.mp hr).1
      | inner =>
        cases hai : a i <;> cases haj : a j <;> simp only [hai, haj] at hw
        · cases hw
        · cases hw
        · cases hw
        · rename_i u v
          simp only [Option.some.injEq] at hw; subst hw
          simp only [Node.exec, joinRows, List.mem_filter, List.mem_flatMap, List.mem_map] at hr
          rcases hr.1 with ⟨x, hx, y, hy, rfl⟩
          simp [hab i u hai x hx, hab j v haj y hy]
      | left rw =>
        cases hai : a i <;> cases haj : a j <;> simp only [hai, haj] at hw
        · cases hw
        · cases hw
        · cases hw
        · rename_i u v
          split at hw
          · next hvw =>
            have heq : v = rw := eq_of_beq hvw; subst heq
            simp only [Option.some.injEq] at hw; subst hw
            simp only [Node.exec, joinRows, List.mem_flatMap] at hr
            rcases hr with ⟨x, hx, hxt⟩
            unfold extend at hxt
            split at hxt
            · simp only [List.mem_singleton] at hxt; subst hxt
              simp [hab i u hai x hx]
            · rcases List.mem_map.mp hxt with ⟨y, hy, rfl⟩
              have hy' : y ∈ b j := (List.mem_filter.mp (by simpa [limitRows] using hy)).1
              simp [hab i u hai x hx, hab j v haj y hy']
          · cases hw
      | right lw =>
        cases hai : a i <;> cases haj : a j <;> simp only [hai, haj] at hw
        · cases hw
        · cases hw
        · cases hw
        · rename_i u v
          split at hw
          · next huw =>
            have heq : u = lw := eq_of_beq huw; subst heq
            simp only [Option.some.injEq] at hw; subst hw
            simp only [Node.exec, joinRows, List.mem_append, List.mem_flatMap, List.mem_map] at hr
            rcases hr with ⟨x, hx, hxt⟩ | ⟨y, hy, rfl⟩
            · rcases List.mem_map.mp hxt with ⟨y, hy, rfl⟩
              have hy' : y ∈ b j := (List.mem_filter.mp (by simpa [limitRows] using hy)).1
              simp [hab i u hai x hx, hab j v haj y hy']
            · simp [hab j v haj y (List.mem_filter.mp hy).1]
          · cases hw
      | full lw rw =>
        cases hai : a i <;> cases haj : a j <;> simp only [hai, haj] at hw
        · cases hw
        · cases hw
        · cases hw
        · rename_i u v
          split at hw
          · next huv =>
            simp only [Bool.and_eq_true, beq_iff_eq] at huv
            rcases huv with ⟨rfl, rfl⟩
            simp only [Option.some.injEq] at hw; subst hw
            simp only [Node.exec, joinRows, List.mem_append, List.mem_flatMap, List.mem_map] at hr
            rcases hr with ⟨x, hx, hxt⟩ | ⟨y, hy, rfl⟩
            · unfold extend at hxt
              split at hxt
              · simp only [List.mem_singleton] at hxt; subst hxt
                simp [hab i u hai x hx]
              · rcases List.mem_map.mp hxt with ⟨y, hy, rfl⟩
                have hy' : y ∈ b j := (List.mem_filter.mp (by simpa [limitRows] using hy)).1
                simp [hab i u hai x hx, hab j v haj y hy']
            · simp [hab j v haj y (List.mem_filter.mp hy).1]
          · cases hw
    | correlate k p fetch i j =>
      have hlimit_sub : ∀ (xs : Table) (y : Row), y ∈ limitRows fetch xs → y ∈ xs := by
        intro xs y hy
        cases fetch with
        | none => exact hy
        | some m => exact List.mem_of_mem_take hy
      dsimp only at hw
      cases k with
      | semi => exact hab i w hw r (List.mem_filter.mp hr).1
      | anti => exact hab i w hw r (List.mem_filter.mp hr).1
      | inner =>
        cases hai : a i <;> cases haj : a j <;> simp only [hai, haj] at hw
        · cases hw
        · cases hw
        · cases hw
        · rename_i u v
          simp only [Option.some.injEq] at hw; subst hw
          cases fetch with
          | none =>
            simp only [Node.exec, joinRows, List.mem_filter, List.mem_flatMap, List.mem_map] at hr
            rcases hr.1 with ⟨x, hx, y, hy, rfl⟩
            simp [hab i u hai x hx, hab j v haj y hy]
          | some m =>
            simp only [Node.exec, joinRows, List.mem_flatMap] at hr
            rcases hr with ⟨x, hx, hxt⟩
            rcases List.mem_map.mp hxt with ⟨y, hy, rfl⟩
            have hy' : y ∈ b j := (List.mem_filter.mp (List.mem_of_mem_take hy)).1
            simp [hab i u hai x hx, hab j v haj y hy']
      | left rw =>
        cases hai : a i <;> cases haj : a j <;> simp only [hai, haj] at hw
        · cases hw
        · cases hw
        · cases hw
        · rename_i u v
          split at hw
          · next hvw =>
            have heq : v = rw := eq_of_beq hvw; subst heq
            simp only [Option.some.injEq] at hw; subst hw
            simp only [Node.exec, joinRows, List.mem_flatMap] at hr
            rcases hr with ⟨x, hx, hxt⟩
            unfold extend at hxt
            split at hxt
            · simp only [List.mem_singleton] at hxt; subst hxt
              simp [hab i u hai x hx]
            · rcases List.mem_map.mp hxt with ⟨y, hy, rfl⟩
              have hy' : y ∈ b j := (List.mem_filter.mp (hlimit_sub _ _ hy)).1
              simp [hab i u hai x hx, hab j v haj y hy']
          · cases hw
      | right lw =>
        cases hai : a i <;> cases haj : a j <;> simp only [hai, haj] at hw
        · cases hw
        · cases hw
        · cases hw
        · rename_i u v
          split at hw
          · next huw =>
            have heq : u = lw := eq_of_beq huw; subst heq
            simp only [Option.some.injEq] at hw; subst hw
            simp only [Node.exec, joinRows, List.mem_append, List.mem_flatMap, List.mem_map] at hr
            rcases hr with ⟨x, hx, hxt⟩ | ⟨y, hy, rfl⟩
            · rcases List.mem_map.mp hxt with ⟨y, hy, rfl⟩
              have hy' : y ∈ b j := (List.mem_filter.mp (hlimit_sub _ _ hy)).1
              simp [hab i u hai x hx, hab j v haj y hy']
            · simp [hab j v haj y (List.mem_filter.mp hy).1]
          · cases hw
      | full lw rw =>
        cases hai : a i <;> cases haj : a j <;> simp only [hai, haj] at hw
        · cases hw
        · cases hw
        · cases hw
        · rename_i u v
          split at hw
          · next huv =>
            simp only [Bool.and_eq_true, beq_iff_eq] at huv
            rcases huv with ⟨rfl, rfl⟩
            simp only [Option.some.injEq] at hw; subst hw
            simp only [Node.exec, joinRows, List.mem_append, List.mem_flatMap, List.mem_map] at hr
            rcases hr with ⟨x, hx, hxt⟩ | ⟨y, hy, rfl⟩
            · unfold extend at hxt
              split at hxt
              · simp only [List.mem_singleton] at hxt; subst hxt
                simp [hab i u hai x hx]
              · rcases List.mem_map.mp hxt with ⟨y, hy, rfl⟩
                have hy' : y ∈ b j := (List.mem_filter.mp (hlimit_sub _ _ hy)).1
                simp [hab i u hai x hx, hab j v haj y hy']
            · simp [hab j v haj y (List.mem_filter.mp hy).1]
          · cases hw
    | aggregate spec i =>
      simp only [Option.some.injEq] at hw; subst hw
      simp only [Node.exec, Grouping.run, List.mem_flatMap, List.mem_map] at hr
      rcases hr with ⟨indices, _, k, hk, rfl⟩
      have hklen : k.length = spec.keys.length := by
        split at hk
        · simp only [List.mem_singleton] at hk; subst hk; simp
        · have hmem := mem_of_mem_eraseDups hk
          rcases List.mem_map.mp hmem with ⟨row, _, rfl⟩
          simp [SummonDB.project]
      simp [hklen]
    | window spec i =>
      dsimp only at hw
      cases hai : a i with
      | none => simp [hai] at hw
      | some u =>
        simp only [hai, Option.map_some, Option.some.injEq] at hw
        subst hw
        simp only [Node.exec, Window.run, List.mem_flatMap, List.mem_map] at hr
        rcases hr with ⟨k, _, ⟨row, idx⟩, hpair, rfl⟩
        have hrow_ord : row ∈ orderRows spec.order ((b i).filter fun r =>
            (spec.partitionBy.map (Row.atCol r)) == k) :=
          List.of_mem_zipIdx hpair
        have hrow : row ∈ b i :=
          (List.mem_filter.mp ((orderRows_perm _ _).subset hrow_ord)).1
        simp [hab i u hai row hrow]
    | repeatUnion spec i j =>
      dsimp only at hw
      cases hai : a i with
      | none => simp [hai] at hw
      | some u =>
        simp only [hai] at hw
        split at hw
        · next hlen =>
          have hproj : spec.project.length = u := eq_of_beq hlen
          simp only [Option.some.injEq] at hw; subst hw
          apply iterateRows_go_width spec.all u _ (fun d x hx => by
            rcases List.mem_map.mp hx with ⟨row, _, rfl⟩
            simp [SummonDB.project, hproj]) spec.limit _ _ ?_ r hr
          intro x hx
          have hx' : x ∈ b i := by
            cases hall : spec.all <;> simp only [hall, ↓reduceIte, Bool.false_eq_true] at hx
            · exact mem_of_mem_eraseDups hx
            · exact hx
          exact hab i u hai x hx'
        · cases hw

private def andOpt : Option Pred → Pred → Option Pred
  | none, p => some p
  | some q, p => some (.and q p)

private def constColPred (col : Nat) (v : Cell) : Pred :=
  if v == .null then .isNull (.col col) else .eq (.col col) (.lit v)

private def valuesPred : Table → Option Pred
  | [] => some (.const false)
  | r :: rs =>
    let preds := (List.range r.length).filterMap fun c =>
      let v := Row.atCol r c
      if rs.all (fun row => Row.atCol row c == v) then some (constColPred c v) else none
    preds.foldl (fun acc p => andOpt acc p) none

private def projectLitPred (es : List Expr) : Option Pred :=
  let preds := es.zipIdx.filterMap fun (e, c) =>
    match e with
    | .lit v => some (constColPred c v)
    | _ => none
  preds.foldl (fun acc p => andOpt acc p) none

private theorem test_constColPred {r : Row} {c : Nat} {v : Cell}
    (h : Row.atCol r c = v) : test (constColPred c v) r = true := by
  unfold constColPred
  split
  · next hnull =>
    have hv : v = .null := eq_of_beq hnull
    simp [test, Pred.eval, Expr.eval, h, hv, Truth.accept]
  · next hnn =>
    have hv : v ≠ .null := fun he => hnn (beq_iff_eq.mpr he)
    simp [test, Pred.eval, Expr.eval, Cell.sqlEq, h, hv, Truth.accept]

private theorem foldl_andOpt_sound (ps : List Pred) (r : Row)
    (hps : ∀ p ∈ ps, test p r = true) :
    ∀ (acc : Option Pred) (p : Pred),
      (∀ q, acc = some q → test q r = true) →
      ps.foldl andOpt acc = some p → test p r = true := by
  induction ps with
  | nil =>
    intro acc p hacc hfold
    exact hacc p hfold
  | cons hd tl ih =>
    intro acc p hacc hfold
    apply ih (fun q hq => hps q (List.mem_cons_of_mem hd hq)) (andOpt acc hd) p ?_ hfold
    intro q hq
    cases acc with
    | none =>
      simp only [andOpt, Option.some.injEq] at hq
      subst hq
      exact hps hd (List.mem_cons_self ..)
    | some a =>
      simp only [andOpt, Option.some.injEq] at hq
      subst hq
      simp [test_and, hacc a rfl, hps hd (List.mem_cons_self ..)]

/-- Certified guaranteed row-predicate property over relational DAG nodes. -/
def rowPredProperty : Property (Option Pred) where
  derive get
    | .values _ rows => valuesPred rows
    | .filter p i => andOpt (get i) p
    | .project es _ => projectLitPred es
    | .calc _ es _ => projectLitPred es
    | .sort _ _ _ i | .exchange _ i | .sortExchange _ _ i
    | .tableSpool i | .snapshot _ _ _ i | .intersect _ i _ | .minus _ i _ => get i
    | .join .semi _ i _ | .join .anti _ i _
    | .correlate .semi _ _ i _ | .correlate .anti _ _ i _ => get i
    | .union _ i j => match get i, get j with
      | some p, some q => some (if p == q then p else .or p q)
      | _, _ => none
    | _ => none
  holds p? t := ∀ p, p? = some p → ∀ r ∈ t, test p r = true
  empty := by intro p hp; cases hp
  sound := by
    intro db _ a b hab n p hp r hr
    cases n with
    | scan _ | tableFunctionScan _ | aggregate _ _ | window _ _
    | uncollect _ _ _ | repeatUnion _ _ _ | matchRows _ _ | asofJoin _ _ _
    | tableModify _ _ _ => cases hp
    | values _ rows =>
      cases rows with
      | nil => nomatch hr
      | cons hd tl =>
        apply foldl_andOpt_sound _ r ?_ none p (fun _ h => by cases h) hp
        intro q hq
        simp only [List.mem_filterMap] at hq
        rcases hq with ⟨c, _, hsome⟩
        split at hsome
        · next hall =>
          simp only [Option.some.injEq] at hsome
          subst hsome
          apply test_constColPred
          rcases List.mem_cons.mp hr with rfl | htl
          · rfl
          · exact eq_of_beq (List.all_eq_true.mp hall r htl)
        · cases hsome
    | filter q i =>
      rcases List.mem_filter.mp hr with ⟨hmem, hq⟩
      cases hai : a i with
      | none =>
        simp only [hai, andOpt, Option.some.injEq] at hp
        subst hp; exact hq
      | some p0 =>
        simp only [hai, andOpt, Option.some.injEq] at hp
        subst hp
        simp [test_and, hab i p0 hai r hmem, hq]
    | project es i =>
      simp only [Node.exec, List.mem_map] at hr
      rcases hr with ⟨x, _, rfl⟩
      apply foldl_andOpt_sound _ _ ?_ none p (fun _ h => by cases h) hp
      intro q hq
      simp only [List.mem_filterMap] at hq
      rcases hq with ⟨⟨e, c⟩, hmem, hsome⟩
      cases e with
      | lit v =>
        simp only [Option.some.injEq] at hsome; subst hsome
        have hget : es[c]? = some (.lit v) := by
          have := List.mem_zipIdx hmem
          simp only [Nat.zero_add] at this
          rw [List.getElem?_eq_getElem this.1, this.2]
        apply test_constColPred
        simp [Row.atCol, SummonDB.project, List.getElem?_map, hget, Expr.eval]
      | _ => cases hsome
    | «calc» _ es i =>
      simp only [Node.exec, List.mem_map] at hr
      rcases hr with ⟨x, _, rfl⟩
      apply foldl_andOpt_sound _ _ ?_ none p (fun _ h => by cases h) hp
      intro q hq
      simp only [List.mem_filterMap] at hq
      rcases hq with ⟨⟨e, c⟩, hmem, hsome⟩
      cases e with
      | lit v =>
        simp only [Option.some.injEq] at hsome; subst hsome
        have hget : es[c]? = some (.lit v) := by
          have := List.mem_zipIdx hmem
          simp only [Nat.zero_add] at this
          rw [List.getElem?_eq_getElem this.1, this.2]
        apply test_constColPred
        simp [Row.atCol, SummonDB.project, List.getElem?_map, hget, Expr.eval]
      | _ => cases hsome
    | sort keys offset fetch i =>
      have h1 : r ∈ (orderRows keys (b i)).drop offset := by
        cases fetch with
        | none => exact hr
        | some _ => exact List.mem_of_mem_take hr
      exact hab i p hp r ((orderRows_perm keys (b i)).subset (List.mem_of_mem_drop h1))
    | exchange _ i => exact hab i p hp r hr
    | tableSpool i => exact hab i p hp r hr
    | sortExchange _ keys i => exact hab i p hp r ((orderRows_perm keys (b i)).subset hr)
    | snapshot _ _ _ i => exact hab i p hp r (List.mem_filter.mp hr).1
    | intersect all i j =>
      have hm := matchBag_mem_left true _ _ hr
      have hm' : r ∈ b i := by cases all; exact mem_of_mem_eraseDups hm; exact hm
      exact hab i p hp r hm'
    | minus all i j =>
      have hm := matchBag_mem_left false _ _ hr
      have hm' : r ∈ b i := by cases all; exact mem_of_mem_eraseDups hm; exact hm
      exact hab i p hp r hm'
    | join k _ i _ =>
      cases k with
      | semi => exact hab i p hp r (List.mem_filter.mp hr).1
      | anti => exact hab i p hp r (List.mem_filter.mp hr).1
      | inner | left _ | right _ | full _ _ => cases hp
    | correlate k _ _ i _ =>
      cases k with
      | semi => exact hab i p hp r (List.mem_filter.mp hr).1
      | anti => exact hab i p hp r (List.mem_filter.mp hr).1
      | inner | left _ | right _ | full _ _ => cases hp
    | union all i j =>
      dsimp only at hp
      cases hai : a i <;> cases haj : a j <;> simp only [hai, haj] at hp
      · cases hp
      · cases hp
      · cases hp
      · rename_i p1 p2
        simp only [Option.some.injEq] at hp
        have hm : r ∈ b i ++ b j := by
          cases all
          · exact mem_of_mem_eraseDups hr
          · exact hr
        split at hp
        · next heq =>
          have he : p1 = p2 := eq_of_beq heq
          subst he; subst hp
          rcases List.mem_append.mp hm with h1 | h2
          · exact hab i p1 hai r h1
          · exact hab j p1 haj r h2
        · subst hp
          have hdisj : p1.eval r = some true ∨ p2.eval r = some true := by
            rcases List.mem_append.mp hm with h1 | h2
            · left
              have ht := hab i p1 hai r h1
              cases hv : p1.eval r with
              | none => simp [test, Truth.accept, hv] at ht
              | some bv => cases bv <;> simp [test, Truth.accept, hv] at ht; rfl
            · right
              have ht := hab j p2 haj r h2
              cases hv : p2.eval r with
              | none => simp [test, Truth.accept, hv] at ht
              | some bv => cases bv <;> simp [test, Truth.accept, hv] at ht; rfl
          have hor := (Pred.or_spec r p1 p2).mpr hdisj
          simp [test, hor, Truth.accept]

/-- Certified duplicate-free (`List.Nodup`) property over relational DAG nodes. -/
def nodupTableProperty : Property Bool where
  derive get
    | .values _ rows => rows.eraseDups == rows
    | .union false _ _ => true
    | .intersect false _ _ => true
    | .minus false _ _ => true
    | .repeatUnion spec _ _ => !spec.all
    | .filter _ i | .sort _ _ _ i | .exchange _ i | .sortExchange _ _ i
    | .tableSpool i | .snapshot _ _ _ i => get i
    | .join .semi _ i _ | .join .anti _ i _
    | .correlate .semi _ _ i _ | .correlate .anti _ _ i _ => get i
    | .intersect true i _ | .minus true i _ => get i
    | _ => false
  holds flag t := flag = true → t.Nodup
  empty := by intro h; cases h
  sound := by
    intro db _ a b hab n h
    cases n with
    | scan _ | tableFunctionScan _ | project _ _ | «calc» _ _ _
    | aggregate _ _ | window _ _ | uncollect _ _ _ | matchRows _ _
    | asofJoin _ _ _ | tableModify _ _ _ => cases h
    | values _ rows =>
      exact nodup_of_eraseDups_eq_self (eq_of_beq h)
    | union all i j =>
      cases all with
      | true => cases h
      | false => exact nodup_eraseDups _
    | intersect all i j =>
      cases all with
      | false => exact matchBag_nodup_of_nodup true _ _ (nodup_eraseDups _)
      | true => exact matchBag_nodup_of_nodup true _ _ (hab i h)
    | minus all i j =>
      cases all with
      | false => exact matchBag_nodup_of_nodup false _ _ (nodup_eraseDups _)
      | true => exact matchBag_nodup_of_nodup false _ _ (hab i h)
    | repeatUnion spec i j =>
      cases hall : spec.all with
      | true => simp [hall] at h
      | false =>
        simp only [Node.exec, Iteration.run, hall]
        exact iterateRows_false_nodup spec.limit (b i) _
    | filter p i => exact (hab i h).filter _
    | sort keys offset fetch i =>
      have h1 : (orderRows keys (b i)).Nodup := (orderRows_perm keys (b i)).nodup_iff.mpr (hab i h)
      have h2 : ((orderRows keys (b i)).drop offset).Nodup := h1.drop _
      cases fetch with
      | none => exact h2
      | some m => exact h2.take
    | exchange _ i => exact hab i h
    | tableSpool i => exact hab i h
    | sortExchange _ keys i => exact (orderRows_perm keys (b i)).nodup_iff.mpr (hab i h)
    | snapshot _ _ _ i => exact (hab i h).filter _
    | join k _ i _ =>
      cases k with
      | semi | anti => exact (hab i h).filter _
      | inner | left _ | right _ | full _ _ => cases h
    | correlate k _ _ i _ =>
      cases k with
      | semi | anti => exact (hab i h).filter _
      | inner | left _ | right _ | full _ _ => cases h

/-! ## Impossible-Edge Reachability Specialization -/

private def combineStepPred (cond : Pred) (seedPred linksPred : Option Pred) : Pred :=
  let withSeed := match seedPred with
    | none => cond
    | some ps => .and cond ps
  match linksPred with
  | none => withSeed
  | some pl => .and withSeed pl

/-- Decide whether no edge from `edgeIdx` can ever advance a frontier row from `seedIdx`
under `spec.condition`, certified using DAG properties. -/
def isImpossibleEdge (g : Graph) (spec : Iteration) (seedIdx edgeIdx : Nat) : Bool :=
  DAG.read (tabulate emptyTableProperty.derive g) edgeIdx ||
  predUnsatisfiable spec.condition ||
  match DAG.read (tabulate rowWidthProperty.derive g) seedIdx with
  | none => false
  | some w =>
    let preds := tabulate rowPredProperty.derive g
    let pSeed := (DAG.read preds seedIdx).map (predKeepColsBelow w)
    let pLinks := (DAG.read preds edgeIdx).map (predShiftCols w)
    predUnsatisfiable (combineStepPred spec.condition pSeed pLinks)

theorem isImpossibleEdge_sound (db : DB) (g : Graph) (spec : Iteration) (seedIdx edgeIdx : Nat)
    (h : isImpossibleEdge g spec seedIdx edgeIdx = true) :
    ∀ a ∈ DAG.read (tables db g) seedIdx, ∀ b ∈ DAG.read (tables db g) edgeIdx,
      test spec.condition (a ++ b) = false := by
  unfold isImpossibleEdge at h
  simp only [Bool.or_eq_true] at h
  rcases h with (hempty | hcond) | hcross
  · intro a _ b hb
    have hnil := Property.correct emptyTableProperty db trivial g edgeIdx hempty
    rw [hnil] at hb
    nomatch hb
  · intro a _ b _
    exact predUnsatisfiable_sound spec.condition hcond (a ++ b)
  · cases hw : DAG.read (tabulate rowWidthProperty.derive g) seedIdx with
    | none => simp [hw] at hcross
    | some w =>
      simp only [hw] at hcross
      intro a ha b hb
      have hlen : a.length = w :=
        Property.correct rowWidthProperty db trivial g seedIdx w hw a ha
      have hunsat := predUnsatisfiable_sound _ hcross (a ++ b)
      cases ht : test spec.condition (a ++ b) with
      | false => rfl
      | true =>
        exfalso
        have hseedT : ∀ ps, (DAG.read (tabulate rowPredProperty.derive g) seedIdx).map
            (predKeepColsBelow w) = some ps → test ps (a ++ b) = true := by
          intro ps hps
          cases hs : DAG.read (tabulate rowPredProperty.derive g) seedIdx with
          | none => simp [hs] at hps
          | some p0 =>
            simp only [hs, Option.map_some, Option.some.injEq] at hps
            subst hps
            have hp0 : test p0 a = true :=
              Property.correct rowPredProperty db trivial g seedIdx p0 hs a ha
            simpa [hlen] using pred_test_keepColsBelow_append a b p0 hp0
        have hlinksT : ∀ pl, (DAG.read (tabulate rowPredProperty.derive g) edgeIdx).map
            (predShiftCols w) = some pl → test pl (a ++ b) = true := by
          intro pl hpl
          cases hl : DAG.read (tabulate rowPredProperty.derive g) edgeIdx with
          | none => simp [hl] at hpl
          | some p1 =>
            simp only [hl, Option.map_some, Option.some.injEq] at hpl
            subst hpl
            have hp1 : test p1 b = true :=
              Property.correct rowPredProperty db trivial g edgeIdx p1 hl b hb
            simpa [hlen, pred_test_shiftCols_append] using hp1
        have hcomb : test (combineStepPred spec.condition
            ((DAG.read (tabulate rowPredProperty.derive g) seedIdx).map (predKeepColsBelow w))
            ((DAG.read (tabulate rowPredProperty.derive g) edgeIdx).map (predShiftCols w)))
            (a ++ b) = true := by
          unfold combineStepPred
          cases hps : (DAG.read (tabulate rowPredProperty.derive g) seedIdx).map (predKeepColsBelow w) <;>
            cases hpl : (DAG.read (tabulate rowPredProperty.derive g) edgeIdx).map (predShiftCols w)
          · exact ht
          · next pl => simp [test_and, ht, hlinksT pl hpl]
          · next ps => simp [test_and, ht, hseedT ps hps]
          · next ps pl => simp [test_and, ht, hseedT ps hps, hlinksT pl hpl]
        rw [hcomb] at hunsat
        cases hunsat

/-- Local DAG expansion that eliminates a `repeatUnion` whose edges are provably impossible.
Leaves `spec.limit = 0` untouched so zero-limit recursion stays owned by Owner 11. -/
def impossibleEdgeRule : Expansion where
  apply g n := match n with
    | .repeatUnion spec i j =>
      if spec.limit == 0 then .keep n
      else if isImpossibleEdge g spec i j then
        if spec.all || DAG.read (tabulate nodupTableProperty.derive g) i then
          .bypass i
        else
          .keep (.union false i i)
      else .keep n
    | _ => .keep n
  sound := by
    intro db g n
    cases n with
    | repeatUnion spec i j =>
      dsimp only
      split
      · rfl
      · split
        · next _ himp =>
          have hrun : spec.run (DAG.read (tables db g) i) (DAG.read (tables db g) j) =
              if spec.all then DAG.read (tables db g) i
              else (DAG.read (tables db g) i).eraseDups :=
            iteration_run_of_impossible_edges spec _ _
              (isImpossibleEdge_sound db g spec i j himp)
          split
          · next hfast =>
            simp only [Replacement.result, Replacement.bypass, List.nil_append, Node.exec, hrun]
            cases hall : spec.all with
            | true => rfl
            | false =>
              simp only [hall, Bool.false_or] at hfast
              have hnd := Property.correct nodupTableProperty db trivial g i hfast
              exact (eraseDups_eq_self_of_nodup hnd).symm
          · next hslow =>
            have hall : spec.all = false := by
              cases h : spec.all
              · rfl
              · simp [h] at hslow
            simp only [Replacement.result, Replacement.keep, List.cons_append, List.nil_append,
              tables_cons, DAG.read, List.getElem?_cons_zero, Option.getD_some, Node.exec, setRows,
              Bool.false_eq_true, ↓reduceIte, hrun, hall]
            exact eraseDups_append_self (DAG.read (tables db g) i)
        · rfl
    | _ => rfl

/-- Guaranteed disjointness from Owner 11's zero-limit recursion rule. -/
theorem impossibleEdges_zero_limit_noop (g : Graph) (spec : Iteration) (i j : Nat)
    (h : spec.limit = 0) :
    impossibleEdgeRule.apply g (.repeatUnion spec i j) = .keep (.repeatUnion spec i j) := by
  simp [impossibleEdgeRule, h]

/-- Optimizer pass eliminating `repeatUnion` traversals with provably impossible edges. -/
def impossibleEdges : Pass := impossibleEdgeRule.toPass "graph.impossibleEdges"

theorem impossibleEdges_sound (db : DB) (g : Graph) :
    eval db (impossibleEdges.apply g) = eval db g :=
  impossibleEdges.sound db g

end SummonDB.Rules.Graph.Reachability
