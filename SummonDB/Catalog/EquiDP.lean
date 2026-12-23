import SummonDB.Cost.Operators.Resources
import SummonDB.DAG.BagReplacement
import SummonDB.Metadata.Width
import SummonDB.Rewrite.Registry.Core
import SummonDB.Rules.JoinOrder.Algebra
import SummonDB.Rules.JoinOrder.Strategies
import SummonDB.Statistics.Cardinality

/-!
# Predicate-Aware Equi-Join Graph DP Ordering (`order.equi-dp`)

Verified `BagExpansion` that matches:
1. `.filter p i` over an inner-join tree/chain (2–8 leaves with certified widths), OR
2. `.calc p es i` over an inner-join tree/chain (2–8 leaves with certified widths), OR
3. `.join .inner p a b` over an inner-join subtree with ≥ 2 leaves (2–8 leaves with certified widths).

It extracts all leaf node IDs and conjuncts from the outer filter and internal inner joins,
pushes single-leaf conjuncts directly onto their leaves, attaches multi-leaf conjuncts onto
the lowest `.join .inner` node whose combined leaf set covers all referenced columns, runs
connected subset-DP (for ≤ 8 leaves) or a connected-first greedy fallback (for > 8 leaves)
parameterized by an `EquiCostModel` (supporting full `Stats` / `Node.planStats` reservoir-sample,
histogram, and NDV estimation), places the smaller-estimated side on the right (build side) at
every join, and wraps with a column-restoring `.project` only when the leaf order changes.
-/

namespace SummonDB.DAG
namespace EquiDP

/-! ## 1. Cross Product, Conjunct Splitting, and Predicate Helpers -/

private def cross (xs ys : Table) : Table :=
  joinRows .inner (.const true) xs ys

private theorem cross_unfold (xs ys : Table) :
    cross xs ys = xs.flatMap fun x => ys.map (x ++ ·) := by
  unfold cross joinRows
  exact List.filter_eq_self.mpr fun _ _ => rfl

private theorem cross_assoc (a b c : Table) :
    cross (cross a b) c = cross a (cross b c) := by
  simp only [cross_unfold, List.flatMap_assoc, List.flatMap_map, List.map_flatMap,
    List.map_map, Function.comp_def, List.append_assoc]

private def product (db : DB) (g : Graph) (ids : List Nat) : Table :=
  ids.foldr (fun k t => cross (read (tables db g) k) t) [[]]

private theorem product_single (db : DB) (g : Graph) (i : Nat) :
    product db g [i] = read (tables db g) i := by
  simp [product, cross_unfold]

private theorem product_append (db : DB) (g : Graph) (a b : List Nat) :
    product db g (a ++ b) = cross (product db g a) (product db g b) := by
  induction a with
  | nil => simp [product, cross_unfold]
  | cons i xs ih =>
    rw [List.cons_append]
    change cross _ (product db g (xs ++ b)) = cross (cross _ (product db g xs)) _
    rw [ih, cross_assoc]

private theorem list_all_congr {α : Type} {f g : α → Bool} {xs : List α}
    (h : ∀ x ∈ xs, f x = g x) : xs.all f = xs.all g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.all_cons, h x (List.mem_cons_self ..),
      ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

private def testAll (ps : List Pred) (r : Row) : Bool :=
  ps.all (fun p => test p r)

private theorem testAll_nil (r : Row) : testAll [] r = true := rfl

private theorem testAll_cons (p : Pred) (ps : List Pred) (r : Row) :
    testAll (p :: ps) r = (test p r && testAll ps r) := rfl

private theorem testAll_append (ps qs : List Pred) (r : Row) :
    testAll (ps ++ qs) r = (testAll ps r && testAll qs r) := by
  simp [testAll, List.all_append]

private theorem testAll_eq_of_same_set {ps qs : List Pred}
    (h1 : ∀ p ∈ ps, p ∈ qs) (h2 : ∀ q ∈ qs, q ∈ ps) (r : Row) :
    testAll ps r = testAll qs r := by
  apply Bool.eq_iff_iff.mpr
  simp only [testAll, List.all_eq_true]
  exact ⟨fun h q hq => h q (h2 q hq), fun h p hp => h p (h1 p hp)⟩

/-- Direct column-to-column equality edges `(x, y)` extracted from a predicate list. -/
private def colEqEdges (ps : List Pred) : List (Nat × Nat) :=
  ps.filterMap fun
    | .eq (.col x) (.col y) => some (x, y)
    | _ => none

/-- One undirected BFS expansion step along column-equality edges. -/
private def eqStep (edges : List (Nat × Nat)) (reached : List Nat) : List Nat :=
  edges.foldl (fun acc e =>
    if acc.contains e.1 && !acc.contains e.2 then e.2 :: acc
    else if acc.contains e.2 && !acc.contains e.1 then e.1 :: acc
    else acc) reached

/-- All columns reachable from `src` by a non-empty undirected path in `edges`. -/
private def eqNeighbors (edges : List (Nat × Nat)) (src : Nat) : List Nat :=
  let init := edges.filterMap fun (a, b) =>
    if a == src then some b else if b == src then some a else none
  let rec go : Nat → List Nat → List Nat
    | 0, acc => acc
    | fuel + 1, acc =>
      let next := eqStep edges acc
      if next.length == acc.length then acc else go fuel next
  go edges.length init

private def eqReachable (ps : List Pred) (x y : Nat) : Bool :=
  (eqNeighbors (colEqEdges ps) x).contains y

private def predImpliedBy (ps : List Pred) (q : Pred) : Bool :=
  ps.contains q ||
  match q with
  | .eq (.col x) (.col y) => eqReachable ps x y
  | _ => false

private theorem test_eq_col_iff (r : Row) (a b : Nat) :
    test (.eq (.col a) (.col b)) r = true ↔
      Row.atCol r a ≠ .null ∧ Row.atCol r a = Row.atCol r b := by
  have h : test (.eq (.col a) (.col b)) r = true ↔
      Pred.eval r (.eq (.col a) (.col b)) = some true := by
    unfold test Truth.accept
    cases Pred.eval r (.eq (.col a) (.col b)) with
    | none => simp
    | some b => cases b <;> simp
  rw [h, Pred.eq_spec]
  rfl

private theorem mem_colEqEdges_sound {ps : List Pred} {r : Row}
    (ht : testAll ps r = true) {a b : Nat} (he : (a, b) ∈ colEqEdges ps) :
    Row.atCol r a ≠ .null ∧ Row.atCol r a = Row.atCol r b := by
  simp only [colEqEdges, List.mem_filterMap] at he
  rcases he with ⟨p, hp, hmap⟩
  have htp : test p r = true := (List.all_eq_true.mp ht) p hp
  cases p with
  | eq e1 e2 =>
    cases e1 with
    | col x =>
      cases e2 with
      | col y =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hmap
        rcases hmap with ⟨rfl, rfl⟩
        exact (test_eq_col_iff r x y).mp htp
      | _ => simp at hmap
    | _ => simp at hmap
  | _ => simp at hmap

private theorem eqStep_sound {edges : List (Nat × Nat)} {r : Row} {src : Nat}
    (hedges : ∀ e ∈ edges, Row.atCol r e.1 ≠ .null ∧ Row.atCol r e.1 = Row.atCol r e.2)
    {acc : List Nat}
    (hacc : ∀ z ∈ acc, Row.atCol r src ≠ .null ∧ Row.atCol r src = Row.atCol r z) :
    ∀ z ∈ eqStep edges acc, Row.atCol r src ≠ .null ∧ Row.atCol r src = Row.atCol r z := by
  unfold eqStep
  induction edges generalizing acc with
  | nil => exact hacc
  | cons e es ih =>
    simp only [List.foldl_cons]
    have he := hedges e (List.mem_cons_self ..)
    have hes : ∀ e' ∈ es, Row.atCol r e'.1 ≠ .null ∧ Row.atCol r e'.1 = Row.atCol r e'.2 :=
      fun e' h => hedges e' (List.mem_cons_of_mem e h)
    apply ih hes
    split
    · next hcond =>
      simp only [Bool.and_eq_true, List.contains_iff_mem] at hcond
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz'
      · have h1 := hacc e.1 hcond.1
        exact ⟨h1.1, h1.2.trans he.2⟩
      · exact hacc z hz'
    · split
      · next hcond =>
        simp only [Bool.and_eq_true, List.contains_iff_mem] at hcond
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz'
        · have h2 := hacc e.2 hcond.1
          exact ⟨h2.1, h2.2.trans he.2.symm⟩
        · exact hacc z hz'
      · exact hacc

private theorem eqNeighbors_go_sound {edges : List (Nat × Nat)} {r : Row} {src : Nat}
    (hedges : ∀ e ∈ edges, Row.atCol r e.1 ≠ .null ∧ Row.atCol r e.1 = Row.atCol r e.2) :
    ∀ (fuel : Nat) (acc : List Nat),
      (∀ z ∈ acc, Row.atCol r src ≠ .null ∧ Row.atCol r src = Row.atCol r z) →
      ∀ z ∈ eqNeighbors.go edges fuel acc,
        Row.atCol r src ≠ .null ∧ Row.atCol r src = Row.atCol r z
  | 0, _, hacc => hacc
  | fuel + 1, acc, hacc => by
    unfold eqNeighbors.go
    dsimp only
    split
    · exact hacc
    · exact eqNeighbors_go_sound hedges fuel (eqStep edges acc) (eqStep_sound hedges hacc)

private theorem eqNeighbors_sound {ps : List Pred} {r : Row}
    (ht : testAll ps r = true) {src z : Nat}
    (hz : z ∈ eqNeighbors (colEqEdges ps) src) :
    Row.atCol r src ≠ .null ∧ Row.atCol r src = Row.atCol r z := by
  have hedges : ∀ e ∈ colEqEdges ps,
      Row.atCol r e.1 ≠ .null ∧ Row.atCol r e.1 = Row.atCol r e.2 :=
    fun e he => mem_colEqEdges_sound ht he
  have hinit : ∀ w ∈ (colEqEdges ps).filterMap (fun (a, b) =>
      if a == src then some b else if b == src then some a else none),
      Row.atCol r src ≠ .null ∧ Row.atCol r src = Row.atCol r w := by
    intro w hw
    simp only [List.mem_filterMap] at hw
    rcases hw with ⟨⟨a, b⟩, hab, hmap⟩
    have he := hedges (a, b) hab
    dsimp only at he
    split at hmap
    · next ha =>
      have ha' : a = src := eq_of_beq ha
      subst ha'
      simp only [Option.some.injEq] at hmap
      subst hmap
      exact he
    · split at hmap
      · next hb =>
        have hb' : b = src := eq_of_beq hb
        subst hb'
        simp only [Option.some.injEq] at hmap
        subst hmap
        exact ⟨he.2 ▸ he.1, he.2.symm⟩
      · cases hmap
  exact eqNeighbors_go_sound hedges (colEqEdges ps).length _ hinit z hz

private theorem predImpliedBy_sound {ps : List Pred} {r : Row}
    (ht : testAll ps r = true) {q : Pred} (hq : predImpliedBy ps q = true) :
    test q r = true := by
  unfold predImpliedBy at hq
  rcases Bool.or_eq_true_iff.mp hq with hmem | hreach
  · exact (List.all_eq_true.mp ht) q (List.contains_iff_mem.mp hmem)
  · cases q with
    | eq e1 e2 =>
      cases e1 with
      | col x =>
        cases e2 with
        | col y =>
          simp only [eqReachable, List.contains_iff_mem] at hreach
          exact (test_eq_col_iff r x y).mpr (eqNeighbors_sound ht hreach)
        | _ => simp at hreach
      | _ => simp at hreach
    | _ => simp at hreach

private theorem testAll_eq_of_mutual_implied {ps qs : List Pred}
    (h1 : ∀ p ∈ ps, predImpliedBy qs p = true)
    (h2 : ∀ q ∈ qs, predImpliedBy ps q = true) (r : Row) :
    testAll ps r = testAll qs r := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro hps
    exact List.all_eq_true.mpr fun q hq => predImpliedBy_sound hps (h2 q hq)
  · intro hqs
    exact List.all_eq_true.mpr fun p hp => predImpliedBy_sound hqs (h1 p hp)

private def splitConjuncts : Pred → List Pred
  | .and a b => splitConjuncts a ++ splitConjuncts b
  | .const true => []
  | p => [p]

private theorem testAll_splitConjuncts (p : Pred) (r : Row) :
    testAll (splitConjuncts p) r = test p r := by
  induction p with
  | and a b iha ihb =>
    simp only [splitConjuncts, testAll_append, iha, ihb, test_and]
  | const v =>
    cases v <;> rfl
  | _ => simp [splitConjuncts, testAll]

def conjPred : List Pred → Pred
  | [] => .const true
  | [p] => p
  | p :: q :: ps => .and p (conjPred (q :: ps))

private theorem test_conjPred (ps : List Pred) (r : Row) :
    test (conjPred ps) r = testAll ps r := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    cases ps with
    | nil => simp [conjPred, testAll]
    | cons q qs =>
      simp only [conjPred, test_and, ih, testAll_cons]

private theorem joinRows_inner_filter_filter (q : Pred) (xs ys : Table)
    (pL pR pL' pR' : Row → Bool)
    (hL : ∀ x ∈ xs, ∀ y ∈ ys, pL' (x ++ y) = pL x)
    (hR : ∀ x ∈ xs, ∀ y ∈ ys, pR' (x ++ y) = pR y) :
    joinRows .inner q (xs.filter pL) (ys.filter pR) =
      (cross xs ys).filter (fun xy => pL' xy && pR' xy && test q xy) := by
  simp only [joinRows, cross_unfold, List.filter_flatMap, List.filter_map]
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    have ih' := ih
      (fun a ha y hy => hL a (List.mem_cons_of_mem x ha) y hy)
      (fun a ha y hy => hR a (List.mem_cons_of_mem x ha) y hy)
    simp only [List.filter_cons, List.flatMap_cons]
    cases hpx : pL x with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, ih']
      have hnil : ys.filter (fun y => (pL' (x ++ y) && pR' (x ++ y)) && test q (x ++ y)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro y hy
        simp [hL x (List.mem_cons_self ..) y hy, hpx]
      simp only [Function.comp_def]
      rw [hnil, List.map_nil, List.nil_append]
    | true =>
      simp only [↓reduceIte, List.flatMap_cons, ih']
      congr 1
      rw [List.filter_filter]
      congr 1
      apply List.filter_congr
      intro y hy
      simp only [Function.comp_def, hL x (List.mem_cons_self ..) y hy,
        hR x (List.mem_cons_self ..) y hy, hpx, Bool.true_and, Bool.and_comm]

private theorem exprColsBelow_mono {w₁ w₂ : Nat} (hle : w₁ ≤ w₂) :
    ∀ e : Expr, exprColsBelow w₁ e = true → exprColsBelow w₂ e = true
  | .abs x, h => exprColsBelow_mono hle x h
  | .lit _, _ => rfl
  | .col i, h => decide_eq_true (Nat.lt_of_lt_of_le (of_decide_eq_true h) hle)
  | .add a b, h | .mul a b, h | .call _ a b, h => by
    simp only [exprColsBelow, Bool.and_eq_true] at h ⊢
    exact ⟨exprColsBelow_mono hle a h.1, exprColsBelow_mono hle b h.2⟩

private theorem predColsBelow_mono {w₁ w₂ : Nat} (hle : w₁ ≤ w₂) :
    ∀ p : Pred, predColsBelow w₁ p = true → predColsBelow w₂ p = true
  | .const _, _ | .unknown, _ => rfl
  | .isNull a, h => exprColsBelow_mono hle a h
  | .notDistinct a b, h | .gt a b, h | .eq a b, h => by
    simp only [predColsBelow, Bool.and_eq_true] at h ⊢
    exact ⟨exprColsBelow_mono hle a h.1, exprColsBelow_mono hle b h.2⟩
  | .and a b, h | .or a b, h => by
    simp only [predColsBelow, Bool.and_eq_true] at h ⊢
    exact ⟨predColsBelow_mono hle a h.1, predColsBelow_mono hle b h.2⟩
  | .neg p, h => predColsBelow_mono hle p h

private theorem exprColsBelow_shift (w₁ w₂ : Nat) :
    ∀ e : Expr, exprColsBelow w₂ e = true → exprColsBelow (w₁ + w₂) (exprShiftCols w₁ e) = true
  | .abs x, h => exprColsBelow_shift w₁ w₂ x h
  | .lit _, _ => rfl
  | .col i, h => by
    simp only [exprShiftCols, exprColsBelow, decide_eq_true_eq] at h ⊢
    omega
  | .add a b, h | .mul a b, h | .call _ a b, h => by
    simp only [exprShiftCols, exprColsBelow, Bool.and_eq_true] at h ⊢
    exact ⟨exprColsBelow_shift w₁ w₂ a h.1, exprColsBelow_shift w₁ w₂ b h.2⟩

private theorem predColsBelow_shift (w₁ w₂ : Nat) :
    ∀ p : Pred, predColsBelow w₂ p = true → predColsBelow (w₁ + w₂) (predShiftCols w₁ p) = true
  | .const _, _ | .unknown, _ => rfl
  | .isNull a, h => exprColsBelow_shift w₁ w₂ a h
  | .notDistinct a b, h | .gt a b, h | .eq a b, h => by
    simp only [predShiftCols, Pred.mapExpr, predColsBelow, Bool.and_eq_true] at h ⊢
    exact ⟨exprColsBelow_shift w₁ w₂ a h.1, exprColsBelow_shift w₁ w₂ b h.2⟩
  | .and a b, h | .or a b, h => by
    simp only [predShiftCols, Pred.mapExpr, predColsBelow, Bool.and_eq_true] at h ⊢
    exact ⟨predColsBelow_shift w₁ w₂ a h.1, predColsBelow_shift w₁ w₂ b h.2⟩
  | .neg p, h => predColsBelow_shift w₁ w₂ p h

private theorem predColsBelow_splitConjuncts (w : Nat) (p : Pred)
    (h : predColsBelow w p = true) :
    ∀ c ∈ splitConjuncts p, predColsBelow w c = true := by
  induction p with
  | and a b iha ihb =>
    simp only [predColsBelow, Bool.and_eq_true] at h
    intro c hc
    rcases List.mem_append.mp hc with ha | hb
    · exact iha h.1 c ha
    · exact ihb h.2 c hb
  | const v =>
    cases v
    · intro c hc; simp only [splitConjuncts, List.mem_singleton] at hc; subst hc; exact h
    · intro c hc; simp [splitConjuncts] at hc
  | _ =>
    intro c hc
    simp only [splitConjuncts, List.mem_singleton] at hc
    subst hc; exact h

/-! ## 2. Inner-Join Subtree & Predicate Extraction -/

private structure Collected where
  ids : List Nat
  preds : List Pred
  width : Nat

private def widthAt (widths : List (Option Nat)) (i : Nat) : Option Nat :=
  read widths i

private def collectLeaf (widths : List (Option Nat)) (rem i : Nat) : Option (Collected × Nat) :=
  match widthAt widths i with
  | some w => some (⟨[i], [], w⟩, rem)
  | none => none

private def collectInner (g : Graph) (widths : List (Option Nat)) :
    Nat → Nat → Nat → Option (Collected × Nat)
  | 0, rem, i => collectLeaf widths rem i
  | fuel + 1, rem, i =>
    match prior g i with
    | .join .inner q a b =>
      match rem with
      | 0 => collectLeaf widths 0 i
      | rem' + 1 =>
        match collectInner g widths fuel rem' a with
        | some (ca, rem1) =>
          match collectInner g widths fuel rem1 b with
          | some (cb, rem2) =>
            if predColsBelow (ca.width + cb.width) q then
              some (⟨ca.ids ++ cb.ids,
                     ca.preds ++ cb.preds.map (predShiftCols ca.width) ++ splitConjuncts q,
                     ca.width + cb.width⟩, rem2)
            else collectLeaf widths rem i
          | none => collectLeaf widths rem i
        | none => collectLeaf widths rem i
    | .filter q j =>
      match prior g j with
      | .join .inner .. | .filter .. =>
        match collectInner g widths fuel rem j with
        | some (cj, rem1) =>
          if cj.ids.length ≥ 2 && predColsBelow cj.width q then
            some (⟨cj.ids, cj.preds ++ splitConjuncts q, cj.width⟩, rem1)
          else collectLeaf widths rem i
        | none => collectLeaf widths rem i
      | _ => collectLeaf widths rem i
    | _ => collectLeaf widths rem i

private theorem collectLeaf_sound (db : DB) (g : Graph) (rem i : Nat)
    {c : Collected} {rem' : Nat}
    (h : collectLeaf (tabulate rowWidthProperty.derive g) rem i = some (c, rem')) :
    read (tables db g) i = (product db g c.ids).filter (testAll c.preds) ∧
    (∀ k ∈ c.ids, (read (tabulate rowWidthProperty.derive g) k).isSome = true) ∧
    (∀ r ∈ product db g c.ids, r.length = c.width) ∧
    (∀ p ∈ c.preds, predColsBelow c.width p = true) := by
  unfold collectLeaf widthAt at h
  cases hw : read (tabulate rowWidthProperty.derive g) i with
  | none => simp [hw] at h
  | some w =>
    simp only [hw, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, _⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [product_single]
      exact (List.filter_eq_self.mpr fun _ _ => rfl).symm
    · intro k hk
      simp only [List.mem_singleton] at hk
      subst hk; simp [hw]
    · intro r hr
      rw [product_single] at hr
      exact rowWidthProperty.correct db trivial g i w hw r hr
    · intro p hp; cases hp

private theorem collectInner_join_combine (db : DB) (g : Graph)
    (ca cb : Collected) (q : Pred) (a b : Nat)
    (ha_eq : read (tables db g) a = (product db g ca.ids).filter (testAll ca.preds))
    (ha_w : ∀ k ∈ ca.ids, (read (tabulate rowWidthProperty.derive g) k).isSome = true)
    (ha_len : ∀ r ∈ product db g ca.ids, r.length = ca.width)
    (ha_cov : ∀ p ∈ ca.preds, predColsBelow ca.width p = true)
    (hb_eq : read (tables db g) b = (product db g cb.ids).filter (testAll cb.preds))
    (hb_w : ∀ k ∈ cb.ids, (read (tabulate rowWidthProperty.derive g) k).isSome = true)
    (hb_len : ∀ r ∈ product db g cb.ids, r.length = cb.width)
    (hb_cov : ∀ p ∈ cb.preds, predColsBelow cb.width p = true)
    (hq : predColsBelow (ca.width + cb.width) q = true) :
    joinRows .inner q (read (tables db g) a) (read (tables db g) b) =
      (product db g (ca.ids ++ cb.ids)).filter
        (testAll (ca.preds ++ cb.preds.map (predShiftCols ca.width) ++ splitConjuncts q)) ∧
    (∀ k ∈ ca.ids ++ cb.ids, (read (tabulate rowWidthProperty.derive g) k).isSome = true) ∧
    (∀ r ∈ product db g (ca.ids ++ cb.ids), r.length = ca.width + cb.width) ∧
    (∀ p ∈ ca.preds ++ cb.preds.map (predShiftCols ca.width) ++ splitConjuncts q,
      predColsBelow (ca.width + cb.width) p = true) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [ha_eq, hb_eq, product_append]
    have hL : ∀ x ∈ product db g ca.ids, ∀ y ∈ product db g cb.ids,
        testAll ca.preds (x ++ y) = testAll ca.preds x := by
      intro x hx y _
      have hxlen : x.length = ca.width := ha_len x hx
      simp only [testAll]
      apply list_all_congr
      intro p hp
      exact congrArg Truth.accept (pred_eval_append_left x y p (hxlen ▸ ha_cov p hp))
    have hR : ∀ x ∈ product db g ca.ids, ∀ y ∈ product db g cb.ids,
        testAll (cb.preds.map (predShiftCols ca.width)) (x ++ y) = testAll cb.preds y := by
      intro x hx y _
      have hxlen : x.length = ca.width := ha_len x hx
      simp only [testAll, List.all_map]
      apply list_all_congr
      intro p _
      simp only [Function.comp_def, ← hxlen, pred_test_shiftCols_append]
    rw [joinRows_inner_filter_filter q _ _ (testAll ca.preds) (testAll cb.preds)
      (testAll ca.preds) (testAll (cb.preds.map (predShiftCols ca.width))) hL hR]
    apply List.filter_congr
    intro xy _
    simp only [testAll_append, testAll_splitConjuncts]
  · intro k hk
    rcases List.mem_append.mp hk with hka | hkb
    · exact ha_w k hka
    · exact hb_w k hkb
  · intro r hr
    rw [product_append, cross_unfold] at hr
    rcases List.mem_flatMap.mp hr with ⟨x, hx, hxy⟩
    rcases List.mem_map.mp hxy with ⟨y, hy, rfl⟩
    simp [ha_len x hx, hb_len y hy]
  · intro p hp
    rcases List.mem_append.mp hp with hpab | hpq
    · rcases List.mem_append.mp hpab with hpa | hpb
      · exact predColsBelow_mono (Nat.le_add_right _ _) p (ha_cov p hpa)
      · rcases List.mem_map.mp hpb with ⟨p', hp', rfl⟩
        exact predColsBelow_shift ca.width cb.width p' (hb_cov p' hp')
    · exact predColsBelow_splitConjuncts (ca.width + cb.width) q hq p hpq

private theorem collectInner_sound (db : DB) (g : Graph) :
    ∀ (fuel rem i : Nat) {c : Collected} {rem' : Nat},
      collectInner g (tabulate rowWidthProperty.derive g) fuel rem i = some (c, rem') →
        read (tables db g) i = (product db g c.ids).filter (testAll c.preds) ∧
        (∀ k ∈ c.ids, (read (tabulate rowWidthProperty.derive g) k).isSome = true) ∧
        (∀ r ∈ product db g c.ids, r.length = c.width) ∧
        (∀ p ∈ c.preds, predColsBelow c.width p = true)
  | 0, rem, i, c, rem', h => collectLeaf_sound db g rem i h
  | fuel + 1, rem, i, c, rem', h => by
    unfold collectInner at h
    have hpr := (prior_exec db g i).symm
    cases hi : prior g i with
    | join k q a b =>
      cases k with
      | inner =>
        simp only [hi] at h hpr
        cases rem with
        | zero => exact collectLeaf_sound db g 0 i h
        | succ rem0 =>
          dsimp only at h
          cases ha : collectInner g (tabulate rowWidthProperty.derive g) fuel rem0 a with
          | none =>
            simp only [ha] at h
            exact collectLeaf_sound db g (rem0 + 1) i h
          | some pa =>
            rcases pa with ⟨ca, rem1⟩
            simp only [ha] at h
            cases hb : collectInner g (tabulate rowWidthProperty.derive g) fuel rem1 b with
            | none =>
              simp only [hb] at h
              exact collectLeaf_sound db g (rem0 + 1) i h
            | some pb =>
              rcases pb with ⟨cb, rem2⟩
              simp only [hb] at h
              split at h
              · next hq =>
                simp only [Option.some.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, _⟩
                obtain ⟨ha1, ha2, ha3, ha4⟩ := collectInner_sound db g fuel rem0 a ha
                obtain ⟨hb1, hb2, hb3, hb4⟩ := collectInner_sound db g fuel rem1 b hb
                have hcomb := collectInner_join_combine db g ca cb q a b
                  ha1 ha2 ha3 ha4 hb1 hb2 hb3 hb4 hq
                rw [hpr]
                exact hcomb
              · exact collectLeaf_sound db g (rem0 + 1) i h
      | _ =>
        simp only [hi] at h
        exact collectLeaf_sound db g rem i h
    | filter q j =>
      simp only [hi] at h hpr
      cases hj : prior g j with
      | join kj _ _ _ =>
        cases kj with
        | inner =>
          simp only [hj] at h
          cases hcj : collectInner g (tabulate rowWidthProperty.derive g) fuel rem j with
          | none =>
            simp only [hcj] at h
            exact collectLeaf_sound db g rem i h
          | some pj =>
            rcases pj with ⟨cj, rem1⟩
            simp only [hcj] at h
            split at h
            · next hok =>
              simp only [Bool.and_eq_true] at hok
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, _⟩
              obtain ⟨hj1, hj2, hj3, hj4⟩ := collectInner_sound db g fuel rem j hcj
              refine ⟨?_, hj2, hj3, ?_⟩
              · rw [hpr]; simp only [Node.exec, hj1, List.filter_filter]
                apply List.filter_congr
                intro r _
                rw [testAll_append, testAll_splitConjuncts, Bool.and_comm]
              · intro p hp
                rcases List.mem_append.mp hp with hpj | hpq
                · exact hj4 p hpj
                · exact predColsBelow_splitConjuncts cj.width q hok.2 p hpq
            · exact collectLeaf_sound db g rem i h
        | _ =>
          simp only [hj] at h
          exact collectLeaf_sound db g rem i h
      | filter _ _ =>
        simp only [hj] at h
        cases hcj : collectInner g (tabulate rowWidthProperty.derive g) fuel rem j with
        | none =>
          simp only [hcj] at h
          exact collectLeaf_sound db g rem i h
        | some pj =>
          rcases pj with ⟨cj, rem1⟩
          simp only [hcj] at h
          split at h
          · next hok =>
            simp only [Bool.and_eq_true] at hok
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, _⟩
            obtain ⟨hj1, hj2, hj3, hj4⟩ := collectInner_sound db g fuel rem j hcj
            refine ⟨?_, hj2, hj3, ?_⟩
            · rw [hpr]; simp only [Node.exec, hj1, List.filter_filter]
              apply List.filter_congr
              intro r _
              rw [testAll_append, testAll_splitConjuncts, Bool.and_comm]
            · intro p hp
              rcases List.mem_append.mp hp with hpj | hpq
              · exact hj4 p hpj
              · exact predColsBelow_splitConjuncts cj.width q hok.2 p hpq
          · exact collectLeaf_sound db g rem i h
      | _ =>
        simp only [hj] at h
        exact collectLeaf_sound db g rem i h
    | _ =>
      simp only [hi] at h
      exact collectLeaf_sound db g rem i h

/-- Extract the leaf list and collected conjuncts from a matched `.filter` or `.join .inner` node. -/
private def extractJoinRoot (g : Graph) (widths : List (Option Nat)) (n : Node) :
    Option Collected :=
  match n with
  | .filter p i =>
    match collectInner g widths 16 8 i with
    | some (c, _) =>
      if c.ids.length ≥ 2 && predColsBelow c.width p then
        some ⟨c.ids, c.preds ++ splitConjuncts p, c.width⟩
      else none
    | none => none
  | .join .inner p a b =>
    match collectInner g widths 16 7 a with
    | some (ca, rem1) =>
      match collectInner g widths 16 rem1 b with
      | some (cb, _) =>
        if ca.ids.length + cb.ids.length ≥ 2 && predColsBelow (ca.width + cb.width) p then
          some ⟨ca.ids ++ cb.ids,
                ca.preds ++ cb.preds.map (predShiftCols ca.width) ++ splitConjuncts p,
                ca.width + cb.width⟩
        else none
      | none => none
    | none => none
  | _ => none

private theorem extractJoinRoot_sound (db : DB) (g : Graph) (n : Node) {c : Collected}
    (h : extractJoinRoot g (tabulate rowWidthProperty.derive g) n = some c) :
    n.exec db (read (tables db g)) = (product db g c.ids).filter (testAll c.preds) ∧
    (∀ k ∈ c.ids, (read (tabulate rowWidthProperty.derive g) k).isSome = true) := by
  cases n with
  | filter p i =>
    unfold extractJoinRoot at h
    cases hc : collectInner g (tabulate rowWidthProperty.derive g) 16 8 i with
    | none => simp [hc] at h
    | some pc =>
      rcases pc with ⟨ci, _⟩
      simp only [hc] at h
      split at h
      · next hok =>
        simp only [Option.some.injEq] at h
        subst h
        obtain ⟨hi1, hi2, _, _⟩ := collectInner_sound db g 16 8 i hc
        refine ⟨?_, hi2⟩
        simp only [Node.exec, hi1, List.filter_filter]
        apply List.filter_congr
        intro r _
        rw [testAll_append, testAll_splitConjuncts, Bool.and_comm]
      · cases h
  | join k p a b =>
    cases k with
    | inner =>
      unfold extractJoinRoot at h
      cases ha : collectInner g (tabulate rowWidthProperty.derive g) 16 7 a with
      | none => simp [ha] at h
      | some pa =>
        rcases pa with ⟨ca, rem1⟩
        simp only [ha] at h
        cases hb : collectInner g (tabulate rowWidthProperty.derive g) 16 rem1 b with
        | none => simp [hb] at h
        | some pb =>
          rcases pb with ⟨cb, _⟩
          simp only [hb] at h
          split at h
          · next hok =>
            simp only [Bool.and_eq_true] at hok
            simp only [Option.some.injEq] at h
            subst h
            obtain ⟨ha1, ha2, ha3, ha4⟩ := collectInner_sound db g 16 7 a ha
            obtain ⟨hb1, hb2, hb3, hb4⟩ := collectInner_sound db g 16 rem1 b hb
            have hcomb := collectInner_join_combine db g ca cb p a b
              ha1 ha2 ha3 ha4 hb1 hb2 hb3 hb4 hok.2
            exact ⟨hcomb.1, hcomb.2.1⟩
          · cases h
    | _ => cases h
  | _ => cases h

/-! ## 3. Column-Restoring Permutation Machinery (`BagEq`) -/

private def permCheck (xs ys : List Nat) : Bool :=
  xs.mergeSort (· ≤ ·) == ys.mergeSort (· ≤ ·)

private theorem permCheck_sound {xs ys : List Nat} (h : permCheck xs ys = true) :
    xs.Perm ys := by
  have heq : xs.mergeSort (· ≤ ·) = ys.mergeSort (· ≤ ·) := eq_of_beq h
  exact (List.mergeSort_perm xs _).symm.trans (heq ▸ List.mergeSort_perm ys _)

private def sumWidths (w : Nat → Nat) : List Nat → Nat
  | [] => 0
  | i :: is => w i + sumWidths w is

private def offsetOf (w : Nat → Nat) : List Nat → Nat → Nat
  | [], _ => 0
  | j :: js, i => if j == i then 0 else w j + offsetOf w js i

private def colSlice (off len : Nat) : List Expr :=
  (List.range len).map fun k => .col (off + k)

private def restoreFor (w : Nat → Nat) (ps target : List Nat) : List Expr :=
  target.flatMap fun i => colSlice (offsetOf w ps i) (w i)

private def prodAt (f : Nat → Table) : List Nat → Table
  | [] => [[]]
  | i :: is => cross (f i) (prodAt f is)

private theorem prodAt_singleton (f : Nat → Table) (i : Nat) :
    prodAt f [i] = f i := by
  simp [prodAt, cross_unfold]

private theorem prodAt_append (f : Nat → Table) (a b : List Nat) :
    prodAt f (a ++ b) = cross (prodAt f a) (prodAt f b) := by
  induction a with
  | nil => simp [prodAt, cross_unfold]
  | cons i xs ih =>
    simp only [List.cons_append, prodAt, ih, cross_assoc]

private theorem prodAt_eq_product (db : DB) (g : Graph) (ids ps : List Nat) :
    prodAt (fun k => read (tables db g) (ids[k]?.getD 0)) ps =
      product db g (ps.map fun k => ids[k]?.getD 0) := by
  induction ps with
  | nil => rfl
  | cons k ks ih =>
    simp only [prodAt, List.map_cons, product, List.foldr_cons]
    exact congrArg (cross _) ih

private theorem map_getD_range (ids : List Nat) :
    (List.range ids.length).map (fun k => ids[k]?.getD 0) = ids := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp only [List.length_map, List.length_range] at hi1
    simp [List.getElem?_eq_getElem hi2]

private theorem prodAt_row_length (f : Nat → Table) (w : Nat → Nat) :
    ∀ {ps : List Nat}, (∀ i ∈ ps, ∀ r ∈ f i, r.length = w i) →
      ∀ r ∈ prodAt f ps, r.length = sumWidths w ps
  | [], _, r, hr => by
    simp only [prodAt, List.mem_singleton] at hr
    subst hr; rfl
  | x :: xs, hw, r, hr => by
    simp only [prodAt, cross_unfold, List.mem_flatMap, List.mem_map] at hr
    rcases hr with ⟨rx, hrx, rt, hrt, rfl⟩
    simp [hw x (List.mem_cons_self ..) rx hrx,
      prodAt_row_length f w (fun i hi => hw i (List.mem_cons_of_mem x hi)) rt hrt, sumWidths]

private theorem offsetOf_append_left (w : Nat → Nat) (l r : List Nat) {i : Nat} (hi : i ∈ l) :
    offsetOf w (l ++ r) i = offsetOf w l i := by
  induction l with
  | nil => cases hi
  | cons j js ih =>
    simp only [List.cons_append, offsetOf]
    by_cases hji : j = i
    · subst hji; simp
    · have hbeq : (j == i) = false := beq_false_of_ne hji
      have hmem : i ∈ js := (List.mem_cons.mp hi).resolve_left (Ne.symm hji)
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, ih hmem]

private theorem offsetOf_append_right (w : Nat → Nat) (l r : List Nat) {i : Nat} (hnot : i ∉ l) :
    offsetOf w (l ++ r) i = sumWidths w l + offsetOf w r i := by
  induction l with
  | nil => simp [sumWidths]
  | cons j js ih =>
    have hji : j ≠ i := fun h => hnot (h ▸ List.mem_cons_self ..)
    have hnot_js : i ∉ js := fun h => hnot (List.mem_cons_of_mem j h)
    have hbeq : (j == i) = false := beq_false_of_ne hji
    simp only [List.cons_append, offsetOf, hbeq, Bool.false_eq_true, ↓reduceIte, sumWidths,
      ih hnot_js, Nat.add_assoc]

private theorem offsetOf_add_le_sumWidths (w : Nat → Nat) (l : List Nat) {i : Nat} (hi : i ∈ l) :
    offsetOf w l i + w i ≤ sumWidths w l := by
  induction l with
  | nil => cases hi
  | cons j js ih =>
    simp only [offsetOf, sumWidths]
    by_cases hji : j = i
    · subst hji; simp
    · have hbeq : (j == i) = false := beq_false_of_ne hji
      have hmem : i ∈ js := (List.mem_cons.mp hi).resolve_left (Ne.symm hji)
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      have h := ih hmem
      omega

private theorem project_colSlice_append_left {a b : Row} {off len : Nat}
    (h : off + len ≤ a.length) :
    SummonDB.project (colSlice off len) (a ++ b) =
      SummonDB.project (colSlice off len) a := by
  simp only [SummonDB.project, colSlice, List.map_map]
  apply List.map_congr_left
  intro k hk
  have hklt : k < len := List.mem_range.mp hk
  simp only [Function.comp_def, Expr.eval, Row.atCol]
  rw [List.getElem?_append_left (show off + k < a.length by omega)]

private theorem project_colSlice_append_right {a b : Row} {off len : Nat}
    (h : a.length ≤ off) :
    SummonDB.project (colSlice off len) (a ++ b) =
      SummonDB.project (colSlice (off - a.length) len) b := by
  simp only [SummonDB.project, colSlice, List.map_map]
  apply List.map_congr_left
  intro k _
  simp only [Function.comp_def, Expr.eval, Row.atCol]
  rw [List.getElem?_append_right (show a.length ≤ off + k by omega)]
  congr 2; omega

private theorem project_colSlice_self (a : Row) :
    SummonDB.project (colSlice 0 a.length) a = a := by
  apply List.ext_getElem
  · simp [SummonDB.project, colSlice]
  · intro i h1 h2
    simp only [SummonDB.project, colSlice, List.length_map, List.length_range] at h1
    simp [SummonDB.project, colSlice, Expr.eval, Row.atCol, List.getElem?_eq_getElem h2]

private theorem project_colSlice_length (off len : Nat) (r : Row) :
    (SummonDB.project (colSlice off len) r).length = len := by
  simp [SummonDB.project, colSlice]

private theorem project_restoreFor_skip (w : Nat → Nat) (x : Nat) (ps target : List Nat)
    (rx t : Row) (hrx : rx.length = w x) (hnot : x ∉ target) :
    SummonDB.project (restoreFor w (x :: ps) target) (rx ++ t) =
      SummonDB.project (restoreFor w ps target) t := by
  simp only [SummonDB.project, restoreFor, List.map_flatMap]
  apply List.flatMap_congr
  intro i hi
  have hxi : x ≠ i := fun h => hnot (h ▸ hi)
  have hbeq : (x == i) = false := beq_false_of_ne hxi
  simp only [offsetOf, hbeq, Bool.false_eq_true, ↓reduceIte]
  simpa only [SummonDB.project, hrx, Nat.add_sub_cancel_left] using
    project_colSlice_append_right (a := rx) (b := t) (off := w x + offsetOf w ps i) (len := w i)
      (by omega)

private theorem project_restoreFor_self (f : Nat → Table) (w : Nat → Nat) :
    ∀ {ps : List Nat}, (∀ i ∈ ps, ∀ r ∈ f i, r.length = w i) → ps.Nodup →
      ∀ r ∈ prodAt f ps, SummonDB.project (restoreFor w ps ps) r = r
  | [], _, _, r, hr => by
    simp only [prodAt, List.mem_singleton] at hr
    subst hr; rfl
  | x :: xs, hw, hnodup, r, hr => by
    obtain ⟨hx_not, hxs_nodup⟩ := List.nodup_cons.mp hnodup
    simp only [prodAt, cross_unfold, List.mem_flatMap, List.mem_map] at hr
    rcases hr with ⟨rx, hrx_mem, rt, hrt_mem, rfl⟩
    have hrx : rx.length = w x := hw x (List.mem_cons_self ..) rx hrx_mem
    have hhead : SummonDB.project (colSlice (offsetOf w (x :: xs) x) (w x)) (rx ++ rt) = rx := by
      simp only [offsetOf, beq_self_eq_true, ↓reduceIte]
      rw [project_colSlice_append_left (by omega), ← hrx, project_colSlice_self]
    have htail : SummonDB.project (restoreFor w (x :: xs) xs) (rx ++ rt) = rt := by
      rw [project_restoreFor_skip w x xs xs rx rt hrx hx_not]
      exact project_restoreFor_self f w (fun i hi => hw i (List.mem_cons_of_mem x hi)) hxs_nodup rt hrt_mem
    have hsplit : SummonDB.project (restoreFor w (x :: xs) (x :: xs)) (rx ++ rt) =
        SummonDB.project (colSlice (offsetOf w (x :: xs) x) (w x)) (rx ++ rt) ++
        SummonDB.project (restoreFor w (x :: xs) xs) (rx ++ rt) := by
      simp [SummonDB.project, restoreFor, List.flatMap_cons, List.map_append]
    rw [hsplit, hhead, htail]

private theorem project_restoreFor_swap_eq (w : Nat → Nat) (x y : Nat) (rest : List Nat)
    (rx ry rt : Row) (hrx : rx.length = w x) (hry : ry.length = w y)
    (hxy : x ≠ y) (hx : x ∉ rest) (hy : y ∉ rest)
    (hrest_self : SummonDB.project (restoreFor w rest rest) rt = rt) :
    SummonDB.project (restoreFor w (x :: y :: rest) (y :: x :: rest)) (rx ++ (ry ++ rt)) =
      ry ++ (rx ++ rt) := by
  have hyx_beq : (x == y) = false := beq_false_of_ne hxy
  have h1 : SummonDB.project (colSlice (offsetOf w (x :: y :: rest) y) (w y)) (rx ++ (ry ++ rt)) = ry := by
    simp only [offsetOf, hyx_beq, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    rw [project_colSlice_append_right (by omega)]
    have hsub : w x - rx.length = 0 := by omega
    rw [hsub, project_colSlice_append_left (by omega), ← hry, project_colSlice_self]
  have h2 : SummonDB.project (colSlice (offsetOf w (x :: y :: rest) x) (w x)) (rx ++ (ry ++ rt)) = rx := by
    simp only [offsetOf, beq_self_eq_true, ↓reduceIte]
    rw [project_colSlice_append_left (by omega), ← hrx, project_colSlice_self]
  have h3 : SummonDB.project (restoreFor w (x :: y :: rest) rest) (rx ++ (ry ++ rt)) = rt := by
    rw [project_restoreFor_skip w x (y :: rest) rest rx (ry ++ rt) hrx hx,
      project_restoreFor_skip w y rest rest ry rt hry hy, hrest_self]
  have hsplit : SummonDB.project (restoreFor w (x :: y :: rest) (y :: x :: rest)) (rx ++ (ry ++ rt)) =
      SummonDB.project (colSlice (offsetOf w (x :: y :: rest) y) (w y)) (rx ++ (ry ++ rt)) ++
      (SummonDB.project (colSlice (offsetOf w (x :: y :: rest) x) (w x)) (rx ++ (ry ++ rt)) ++
       SummonDB.project (restoreFor w (x :: y :: rest) rest) (rx ++ (ry ++ rt))) := by
    simp [SummonDB.project, restoreFor, List.flatMap_cons, List.map_append]
  rw [hsplit, h1, h2, h3]

private theorem project_colSlice_restoreFor (w : Nat → Nat) (ps ms : List Nat) (r : Row)
    {i : Nat} (hi : i ∈ ms) (hms : ms.Nodup) :
    SummonDB.project (colSlice (offsetOf w ms i) (w i))
      (SummonDB.project (restoreFor w ps ms) r) =
    SummonDB.project (colSlice (offsetOf w ps i) (w i)) r := by
  induction ms with
  | nil => cases hi
  | cons m rest ih =>
    obtain ⟨_, hrest_nodup⟩ := List.nodup_cons.mp hms
    have hsplit : SummonDB.project (restoreFor w ps (m :: rest)) r =
        SummonDB.project (colSlice (offsetOf w ps m) (w m)) r ++
        SummonDB.project (restoreFor w ps rest) r := by
      simp [SummonDB.project, restoreFor, List.flatMap_cons, List.map_append]
    rw [hsplit]
    by_cases hmi : m = i
    · subst hmi
      simp only [offsetOf, beq_self_eq_true, ↓reduceIte]
      rw [project_colSlice_append_left (by rw [project_colSlice_length]; omega)]
      have hlen : w m = (SummonDB.project (colSlice (offsetOf w ps m) (w m)) r).length :=
        (project_colSlice_length (offsetOf w ps m) (w m) r).symm
      rw [show colSlice 0 (w m) =
        colSlice 0 (SummonDB.project (colSlice (offsetOf w ps m) (w m)) r).length by rw [← hlen]]
      exact project_colSlice_self _
    · have hbeq : (m == i) = false := beq_false_of_ne hmi
      have hmem : i ∈ rest := (List.mem_cons.mp hi).resolve_left (Ne.symm hmi)
      simp only [offsetOf, hbeq, Bool.false_eq_true, ↓reduceIte]
      rw [project_colSlice_append_right (by rw [project_colSlice_length]; omega)]
      rw [project_colSlice_length, Nat.add_sub_cancel_left]
      exact ih hmem hrest_nodup

private theorem project_restoreFor_comp (w : Nat → Nat) (ps ms qs : List Nat) (r : Row)
    (hms : ms.Nodup) (hsub : ∀ i ∈ qs, i ∈ ms) :
    SummonDB.project (restoreFor w ms qs) (SummonDB.project (restoreFor w ps ms) r) =
      SummonDB.project (restoreFor w ps qs) r := by
  simp only [SummonDB.project, restoreFor, List.map_flatMap]
  apply List.flatMap_congr
  intro i hi
  have h := project_colSlice_restoreFor w ps ms r (hsub i hi) hms
  simpa only [SummonDB.project, restoreFor, List.map_flatMap] using h

private theorem cross_bag_right {a b₁ b₂ : Table} (hb : BagEq b₁ b₂) :
    BagEq (cross a b₁) (cross a b₂) := by
  simp only [cross_unfold]
  exact BagEq.flatMap_right a fun _ _ => BagEq.map _ hb

private theorem prodAt_perm_bag (f : Nat → Table) (w : Nat → Nat)
    {ps qs : List Nat} (hw : ∀ i ∈ ps, ∀ r ∈ f i, r.length = w i)
    (hnodup : ps.Nodup) (hperm : ps.Perm qs) :
    BagEq ((prodAt f ps).map (SummonDB.project (restoreFor w ps qs))) (prodAt f qs) := by
  induction hperm with
  | nil => exact BagEq.refl _
  | cons x hperm ih =>
    rename_i ps qs
    obtain ⟨hx_not, hps_nodup⟩ := List.nodup_cons.mp hnodup
    have hxq_not : x ∉ qs := fun h => hx_not (hperm.mem_iff.mpr h)
    have hmap :
        (prodAt f (x :: ps)).map (SummonDB.project (restoreFor w (x :: ps) (x :: qs))) =
        cross (f x) ((prodAt f ps).map (SummonDB.project (restoreFor w ps qs))) := by
      simp only [prodAt, cross_unfold, List.map_flatMap, List.map_map]
      apply List.flatMap_congr
      intro rx hrx_mem
      apply List.map_congr_left
      intro rt _
      have hrx : rx.length = w x := hw x (List.mem_cons_self ..) rx hrx_mem
      have hhead : SummonDB.project (colSlice (offsetOf w (x :: ps) x) (w x)) (rx ++ rt) = rx := by
        simp only [offsetOf, beq_self_eq_true, ↓reduceIte]
        rw [project_colSlice_append_left (by omega), ← hrx, project_colSlice_self]
      have htail : SummonDB.project (restoreFor w (x :: ps) qs) (rx ++ rt) =
          SummonDB.project (restoreFor w ps qs) rt :=
        project_restoreFor_skip w x ps qs rx rt hrx hxq_not
      have hsplit : SummonDB.project (restoreFor w (x :: ps) (x :: qs)) (rx ++ rt) =
          SummonDB.project (colSlice (offsetOf w (x :: ps) x) (w x)) (rx ++ rt) ++
          SummonDB.project (restoreFor w (x :: ps) qs) (rx ++ rt) := by
        simp [SummonDB.project, restoreFor, List.flatMap_cons, List.map_append]
      change SummonDB.project (restoreFor w (x :: ps) (x :: qs)) (rx ++ rt) =
        rx ++ SummonDB.project (restoreFor w ps qs) rt
      rw [hsplit, hhead, htail]
    rw [hmap]
    exact cross_bag_right (ih (fun i hi => hw i (List.mem_cons_of_mem x hi)) hps_nodup)
  | swap x y rest =>
    obtain ⟨hy_not, hxr_nodup⟩ := List.nodup_cons.mp hnodup
    obtain ⟨hx_not, hrest_nodup⟩ := List.nodup_cons.mp hxr_nodup
    have hyx : y ≠ x := fun h => hy_not (List.mem_cons.mpr (Or.inl h))
    have hy_rest : y ∉ rest := fun h => hy_not (List.mem_cons.mpr (Or.inr h))
    have hw_rest : ∀ i ∈ rest, ∀ r ∈ f i, r.length = w i :=
      fun i hi => hw i (List.mem_cons_of_mem y (List.mem_cons_of_mem x hi))
    have hmap :
        (prodAt f (y :: x :: rest)).map
          (SummonDB.project (restoreFor w (y :: x :: rest) (x :: y :: rest))) =
        (f y).flatMap fun ry => (f x).flatMap fun rx => (prodAt f rest).map fun rt =>
          rx ++ (ry ++ rt) := by
      simp only [prodAt, cross_unfold, List.map_flatMap, List.map_map]
      apply List.flatMap_congr
      intro ry hry_mem
      apply List.flatMap_congr
      intro rx hrx_mem
      apply List.map_congr_left
      intro rt hrt_mem
      exact project_restoreFor_swap_eq w y x rest ry rx rt
        (hw y (List.mem_cons_self ..) ry hry_mem)
        (hw x (List.mem_cons_of_mem y (List.mem_cons_self ..)) rx hrx_mem)
        hyx hy_rest hx_not
        (project_restoreFor_self f w hw_rest hrest_nodup rt hrt_mem)
    rw [hmap]
    have hcomm :
        BagEq ((f y).flatMap fun ry => (f x).flatMap fun rx => (prodAt f rest).map fun rt =>
                rx ++ (ry ++ rt))
              ((f x).flatMap fun rx => (f y).flatMap fun ry => (prodAt f rest).map fun rt =>
                rx ++ (ry ++ rt)) := by
      have hflat : ∀ (xs ys : Table) (k : Row → Row → Table),
          BagEq (xs.flatMap fun a => ys.flatMap fun b => k a b)
                (ys.flatMap fun b => xs.flatMap fun a => k a b) := by
        intro xs ys k
        induction xs with
        | nil => simp [BagEq]
        | cons a tl ih =>
          simp only [List.flatMap_cons]
          have hsplit : BagEq (ys.flatMap fun b => k a b ++ tl.flatMap fun a' => k a' b)
              ((ys.flatMap fun b => k a b) ++ (ys.flatMap fun b => tl.flatMap fun a' => k a' b)) := by
            clear ih
            induction ys with
            | nil => exact BagEq.refl _
            | cons b bs ihy =>
              simp only [List.flatMap_cons, List.append_assoc]
              exact BagEq.append (BagEq.refl _)
                (BagEq.trans (List.Perm.append_left _ ihy)
                  (List.perm_append_comm_assoc _ _ _))
          exact (BagEq.append (BagEq.refl _) ih).trans hsplit.symm
      exact hflat (f y) (f x) fun ry rx => (prodAt f rest).map fun rt => rx ++ (ry ++ rt)
    simpa only [prodAt, cross_unfold, List.map_flatMap, List.map_map, Function.comp_def] using hcomm
  | trans h1 h2 ih1 ih2 =>
    rename_i ps ms qs
    have hms_nodup : ms.Nodup := h1.nodup_iff.mp hnodup
    have hw_ms : ∀ i ∈ ms, ∀ r ∈ f i, r.length = w i :=
      fun i hi => hw i (h1.mem_iff.mpr hi)
    have hsub : ∀ i ∈ qs, i ∈ ms := fun i hi => h2.mem_iff.mpr hi
    have hcomp :
        (prodAt f ps).map (SummonDB.project (restoreFor w ps qs)) =
        ((prodAt f ps).map (SummonDB.project (restoreFor w ps ms))).map
          (SummonDB.project (restoreFor w ms qs)) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro r _
      exact (project_restoreFor_comp w ps ms qs r hms_nodup hsub).symm
    rw [hcomp]
    exact BagEq.trans (BagEq.map _ (ih1 hw hnodup)) (ih2 hw_ms hms_nodup)

/-! ## 4. Column Ownership, Predicate Remapping, and Plan Evaluation Soundness -/

private def colOwner (w : Nat → Nat) : List Nat → Nat → Option Nat
  | [], _ => none
  | i :: rest, c => if c < w i then some i else colOwner w rest (c - w i)

private def colCovered (w : Nat → Nat) (target subPos : List Nat) (c : Nat) : Bool :=
  match colOwner w target c with
  | some i => subPos.contains i
  | none => false

private def exprCovered (w : Nat → Nat) (target subPos : List Nat) : Expr → Bool
  | .lit _ => true
  | .col c => colCovered w target subPos c
  | .abs a => exprCovered w target subPos a
  | .add a b | .mul a b | .call _ a b =>
    exprCovered w target subPos a && exprCovered w target subPos b

private def predCovered (w : Nat → Nat) (target subPos : List Nat) : Pred → Bool
  | .const _ | .unknown => true
  | .isNull a => exprCovered w target subPos a
  | .notDistinct a b | .gt a b | .eq a b =>
    exprCovered w target subPos a && exprCovered w target subPos b
  | .and a b | .or a b =>
    predCovered w target subPos a && predCovered w target subPos b
  | .neg p => predCovered w target subPos p

private theorem colCovered_subset (w : Nat → Nat) (target sub₁ sub₂ : List Nat)
    (hsub : ∀ i ∈ sub₁, i ∈ sub₂) (c : Nat)
    (hc : colCovered w target sub₁ c = true) : colCovered w target sub₂ c = true := by
  unfold colCovered at hc ⊢
  cases ho : colOwner w target c with
  | none => simp [ho] at hc
  | some i =>
    simp only [ho, List.contains_iff_mem] at hc ⊢
    exact hsub i hc

private theorem exprCovered_subset (w : Nat → Nat) (target sub₁ sub₂ : List Nat)
    (hsub : ∀ i ∈ sub₁, i ∈ sub₂) :
    ∀ e : Expr, exprCovered w target sub₁ e = true → exprCovered w target sub₂ e = true
  | .lit _, _ => rfl
  | .col c, hc => colCovered_subset w target sub₁ sub₂ hsub c hc
  | .abs a, hc => exprCovered_subset w target sub₁ sub₂ hsub a hc
  | .add a b, hc | .mul a b, hc | .call _ a b, hc => by
    simp only [exprCovered, Bool.and_eq_true] at hc ⊢
    exact ⟨exprCovered_subset w target sub₁ sub₂ hsub a hc.1,
           exprCovered_subset w target sub₁ sub₂ hsub b hc.2⟩

private theorem predCovered_subset (w : Nat → Nat) (target sub₁ sub₂ : List Nat)
    (hsub : ∀ i ∈ sub₁, i ∈ sub₂) :
    ∀ p : Pred, predCovered w target sub₁ p = true → predCovered w target sub₂ p = true
  | .const _, _ | .unknown, _ => rfl
  | .isNull a, hc => exprCovered_subset w target sub₁ sub₂ hsub a hc
  | .notDistinct a b, hc | .gt a b, hc | .eq a b, hc => by
    simp only [predCovered, Bool.and_eq_true] at hc ⊢
    exact ⟨exprCovered_subset w target sub₁ sub₂ hsub a hc.1,
           exprCovered_subset w target sub₁ sub₂ hsub b hc.2⟩
  | .and a b, hc | .or a b, hc => by
    simp only [predCovered, Bool.and_eq_true] at hc ⊢
    exact ⟨predCovered_subset w target sub₁ sub₂ hsub a hc.1,
           predCovered_subset w target sub₁ sub₂ hsub b hc.2⟩
  | .neg p, hc => predCovered_subset w target sub₁ sub₂ hsub p hc

private def remapCols (w : Nat → Nat) (target subPos : List Nat) : List Expr :=
  target.flatMap fun i =>
    if subPos.contains i then colSlice (offsetOf w subPos i) (w i)
    else List.replicate (w i) (.lit .null)

private theorem remapCols_eq_restoreFor (w : Nat → Nat) (target subPos : List Nat)
    (hcov : ∀ i ∈ target, i ∈ subPos) :
    remapCols w target subPos = restoreFor w subPos target := by
  unfold remapCols restoreFor
  apply List.flatMap_congr
  intro i hi
  have hc : subPos.contains i = true := List.contains_iff_mem.mpr (hcov i hi)
  simp only [hc, ↓reduceIte]

private def remapPred (w : Nat → Nat) (target subPos : List Nat) (p : Pred) : Pred :=
  p.mapExpr (Expr.substCols (remapCols w target subPos))

private theorem project_remapCols_head_length (w : Nat → Nat) (subPos : List Nat) (i : Nat) (r : Row) :
    (SummonDB.project
      (if subPos.contains i then colSlice (offsetOf w subPos i) (w i)
       else List.replicate (w i) (.lit .null)) r).length = w i := by
  split <;> simp [SummonDB.project, colSlice]

private theorem remapCols_getElem?_append_left (w : Nat → Nat) (target l r : List Nat)
    (x y : Row) (hx : x.length = sumWidths w l) :
    ∀ c, colCovered w target l c = true →
      (SummonDB.project (remapCols w target (l ++ r)) (x ++ y))[c]? =
        (SummonDB.project (remapCols w target l) x)[c]? := by
  induction target with
  | nil =>
    intro c hc
    simp [colCovered, colOwner] at hc
  | cons i rest ih =>
    intro c hc
    have hsplit : ∀ (ps : List Nat) (row : Row),
        SummonDB.project (remapCols w (i :: rest) ps) row =
          SummonDB.project
            (if ps.contains i then colSlice (offsetOf w ps i) (w i)
             else List.replicate (w i) (.lit .null)) row ++
          SummonDB.project (remapCols w rest ps) row := fun ps row => by
      simp [SummonDB.project, remapCols, List.flatMap_cons, List.map_append]
    rw [hsplit (l ++ r) (x ++ y), hsplit l x]
    by_cases hlt : c < w i
    · have hl_len : (SummonDB.project
          (if (l ++ r).contains i then colSlice (offsetOf w (l ++ r) i) (w i)
           else List.replicate (w i) (.lit .null)) (x ++ y)).length = w i :=
        project_remapCols_head_length w (l ++ r) i (x ++ y)
      have hr_len : (SummonDB.project
          (if l.contains i then colSlice (offsetOf w l i) (w i)
           else List.replicate (w i) (.lit .null)) x).length = w i :=
        project_remapCols_head_length w l i x
      rw [List.getElem?_append_left (by rw [hl_len]; exact hlt),
        List.getElem?_append_left (by rw [hr_len]; exact hlt)]
      simp only [colCovered, colOwner, hlt, ↓reduceIte, List.contains_iff_mem] at hc
      have hlr : (l ++ r).contains i = true :=
        List.contains_iff_mem.mpr (List.mem_append_left r hc)
      have hl : l.contains i = true := List.contains_iff_mem.mpr hc
      simp only [hlr, hl, ↓reduceIte]
      rw [offsetOf_append_left w l r hc]
      rw [project_colSlice_append_left (by rw [hx]; exact offsetOf_add_le_sumWidths w l hc)]
    · have hge : w i ≤ c := Nat.le_of_not_lt hlt
      have hl_len : (SummonDB.project
          (if (l ++ r).contains i then colSlice (offsetOf w (l ++ r) i) (w i)
           else List.replicate (w i) (.lit .null)) (x ++ y)).length = w i :=
        project_remapCols_head_length w (l ++ r) i (x ++ y)
      have hr_len : (SummonDB.project
          (if l.contains i then colSlice (offsetOf w l i) (w i)
           else List.replicate (w i) (.lit .null)) x).length = w i :=
        project_remapCols_head_length w l i x
      rw [List.getElem?_append_right (by rw [hl_len]; exact hge),
        List.getElem?_append_right (by rw [hr_len]; exact hge),
        hl_len, hr_len]
      simp only [colCovered, colOwner, hlt, ↓reduceIte] at hc
      exact ih (c - w i) hc

private theorem remapCols_getElem?_append_right (w : Nat → Nat) (target l r : List Nat)
    (hnd : (l ++ r).Nodup) (x y : Row) (hx : x.length = sumWidths w l) :
    ∀ c, colCovered w target r c = true →
      (SummonDB.project (remapCols w target (l ++ r)) (x ++ y))[c]? =
        (SummonDB.project (remapCols w target r) y)[c]? := by
  induction target with
  | nil =>
    intro c hc
    simp [colCovered, colOwner] at hc
  | cons i rest ih =>
    intro c hc
    have hsplit : ∀ (ps : List Nat) (row : Row),
        SummonDB.project (remapCols w (i :: rest) ps) row =
          SummonDB.project
            (if ps.contains i then colSlice (offsetOf w ps i) (w i)
             else List.replicate (w i) (.lit .null)) row ++
          SummonDB.project (remapCols w rest ps) row := fun ps row => by
      simp [SummonDB.project, remapCols, List.flatMap_cons, List.map_append]
    rw [hsplit (l ++ r) (x ++ y), hsplit r y]
    by_cases hlt : c < w i
    · have hl_len : (SummonDB.project
          (if (l ++ r).contains i then colSlice (offsetOf w (l ++ r) i) (w i)
           else List.replicate (w i) (.lit .null)) (x ++ y)).length = w i :=
        project_remapCols_head_length w (l ++ r) i (x ++ y)
      have hr_len : (SummonDB.project
          (if r.contains i then colSlice (offsetOf w r i) (w i)
           else List.replicate (w i) (.lit .null)) y).length = w i :=
        project_remapCols_head_length w r i y
      rw [List.getElem?_append_left (by rw [hl_len]; exact hlt),
        List.getElem?_append_left (by rw [hr_len]; exact hlt)]
      simp only [colCovered, colOwner, hlt, ↓reduceIte, List.contains_iff_mem] at hc
      have hlr : (l ++ r).contains i = true :=
        List.contains_iff_mem.mpr (List.mem_append_right l hc)
      have hr : r.contains i = true := List.contains_iff_mem.mpr hc
      have hnotl : i ∉ l := fun hmem =>
        (List.nodup_append.mp hnd).2.2 hmem hc
      simp only [hlr, hr, ↓reduceIte]
      rw [offsetOf_append_right w l r hnotl, ← hx]
      rw [project_colSlice_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    · have hge : w i ≤ c := Nat.le_of_not_lt hlt
      have hl_len : (SummonDB.project
          (if (l ++ r).contains i then colSlice (offsetOf w (l ++ r) i) (w i)
           else List.replicate (w i) (.lit .null)) (x ++ y)).length = w i :=
        project_remapCols_head_length w (l ++ r) i (x ++ y)
      have hr_len : (SummonDB.project
          (if r.contains i then colSlice (offsetOf w r i) (w i)
           else List.replicate (w i) (.lit .null)) y).length = w i :=
        project_remapCols_head_length w r i y
      rw [List.getElem?_append_right (by rw [hl_len]; exact hge),
        List.getElem?_append_right (by rw [hr_len]; exact hge),
        hl_len, hr_len]
      simp only [colCovered, colOwner, hlt, ↓reduceIte] at hc
      exact ih (c - w i) hc

private theorem expr_eval_congr_covered (w : Nat → Nat) (target subPos : List Nat)
    (r₁ r₂ : Row) (h : ∀ c, colCovered w target subPos c = true → r₁[c]? = r₂[c]?) :
    ∀ e : Expr, exprCovered w target subPos e = true → e.eval r₁ = e.eval r₂
  | .lit _, _ => rfl
  | .col c, hc => by simp only [Expr.eval, Row.atCol, h c hc]
  | .abs a, hc => by simp only [Expr.eval, expr_eval_congr_covered w target subPos r₁ r₂ h a hc]
  | .add a b, hc | .mul a b, hc | .call _ a b, hc => by
    simp only [exprCovered, Bool.and_eq_true] at hc
    simp only [Expr.eval,
      expr_eval_congr_covered w target subPos r₁ r₂ h a hc.1,
      expr_eval_congr_covered w target subPos r₁ r₂ h b hc.2]

private theorem pred_eval_congr_covered (w : Nat → Nat) (target subPos : List Nat)
    (r₁ r₂ : Row) (h : ∀ c, colCovered w target subPos c = true → r₁[c]? = r₂[c]?) :
    ∀ p : Pred, predCovered w target subPos p = true → p.eval r₁ = p.eval r₂
  | .const _, _ | .unknown, _ => rfl
  | .isNull a, hc => by simp only [Pred.eval, expr_eval_congr_covered w target subPos r₁ r₂ h a hc]
  | .notDistinct a b, hc | .gt a b, hc | .eq a b, hc => by
    simp only [predCovered, Bool.and_eq_true] at hc
    simp only [Pred.eval,
      expr_eval_congr_covered w target subPos r₁ r₂ h a hc.1,
      expr_eval_congr_covered w target subPos r₁ r₂ h b hc.2]
  | .and a b, hc | .or a b, hc => by
    simp only [predCovered, Bool.and_eq_true] at hc
    simp only [Pred.eval,
      pred_eval_congr_covered w target subPos r₁ r₂ h a hc.1,
      pred_eval_congr_covered w target subPos r₁ r₂ h b hc.2]
  | .neg p, hc => by simp only [Pred.eval, pred_eval_congr_covered w target subPos r₁ r₂ h p hc]

private theorem remapPred_append_left (w : Nat → Nat) (target l r : List Nat)
    (p : Pred) (hp : predCovered w target l p = true)
    (x y : Row) (hx : x.length = sumWidths w l) :
    test (remapPred w target (l ++ r) p) (x ++ y) = test (remapPred w target l p) x := by
  unfold remapPred
  rw [Pred.test_substCols, Pred.test_substCols]
  exact congrArg Truth.accept
    (pred_eval_congr_covered w target l _ _
      (remapCols_getElem?_append_left w target l r x y hx) p hp)

private theorem remapPred_append_right (w : Nat → Nat) (target l r : List Nat)
    (hnd : (l ++ r).Nodup) (p : Pred) (hp : predCovered w target r p = true)
    (x y : Row) (hx : x.length = sumWidths w l) :
    test (remapPred w target (l ++ r) p) (x ++ y) = test (remapPred w target r p) y := by
  unfold remapPred
  rw [Pred.test_substCols, Pred.test_substCols]
  exact congrArg Truth.accept
    (pred_eval_congr_covered w target r _ _
      (remapCols_getElem?_append_right w target l r hnd x y hx) p hp)

/-! ## 5. Join Plan Tree, DAG Emission, and General Equivalence Theorem -/

/-- A binary inner-join tree over leaf positions with predicates (in original coordinate space)
    pushed to leaves and attached to internal join nodes. -/
private inductive JoinPlan where
  | leaf (pos : Nat) (preds : List Pred)
  | join (left right : JoinPlan) (preds : List Pred)

private def JoinPlan.positions : JoinPlan → List Nat
  | .leaf k _ => [k]
  | .join l r _ => JoinPlan.positions l ++ JoinPlan.positions r

private def JoinPlan.allApplied : JoinPlan → List Pred
  | .leaf _ ps => ps
  | .join l r ps => JoinPlan.allApplied l ++ JoinPlan.allApplied r ++ ps

private def JoinPlan.predsCovered (w : Nat → Nat) (target : List Nat) : JoinPlan → Bool
  | .leaf k ps => ps.all (predCovered w target [k])
  | .join l r ps =>
    JoinPlan.predsCovered w target l && JoinPlan.predsCovered w target r &&
      ps.all (predCovered w target (l.positions ++ r.positions))

private theorem JoinPlan.allApplied_covered (w : Nat → Nat) (target : List Nat) :
    ∀ (t : JoinPlan), t.predsCovered w target = true →
      ∀ p ∈ t.allApplied, predCovered w target t.positions p = true
  | .leaf k ps, hcov, p, hp => by
    simp only [JoinPlan.predsCovered, List.all_eq_true] at hcov
    exact hcov p hp
  | .join l r ps, hcov, p, hp => by
    simp only [JoinPlan.predsCovered, Bool.and_eq_true, List.all_eq_true] at hcov
    rcases hcov with ⟨⟨hl, hr⟩, hps⟩
    simp only [JoinPlan.allApplied] at hp
    rcases List.mem_append.mp hp with hlr | hmem
    · rcases List.mem_append.mp hlr with hpl | hpr
      · exact predCovered_subset w target l.positions (l.positions ++ r.positions)
          (fun _ hx => List.mem_append_left _ hx) p
          (JoinPlan.allApplied_covered w target l hl p hpl)
      · exact predCovered_subset w target r.positions (l.positions ++ r.positions)
          (fun _ hx => List.mem_append_right _ hx) p
          (JoinPlan.allApplied_covered w target r hr p hpr)
    · exact hps p hmem

private def evalPlan (f : Nat → Table) (w : Nat → Nat) (target : List Nat) : JoinPlan → Table
  | .leaf k ps =>
    if ps.isEmpty then f k
    else (f k).filter (test (conjPred (ps.map (remapPred w target [k]))))
  | .join l r ps =>
    joinRows .inner
      (conjPred (ps.map (remapPred w target (l.positions ++ r.positions))))
      (evalPlan f w target l) (evalPlan f w target r)

/-- Exact evaluation theorem: pushing single-leaf filters and attaching multi-leaf predicates
    at any covering join node equals filtering `prodAt f t.positions` by all remapped conjuncts. -/
private theorem evalPlan_eq (f : Nat → Table) (w : Nat → Nat) (target : List Nat) :
    ∀ (t : JoinPlan),
      t.positions.Nodup →
      (∀ k ∈ t.positions, ∀ r ∈ f k, r.length = w k) →
      t.predsCovered w target = true →
      evalPlan f w target t =
        (prodAt f t.positions).filter (testAll (t.allApplied.map (remapPred w target t.positions)))
  | .leaf k ps, _, _, _ => by
    unfold evalPlan JoinPlan.positions JoinPlan.allApplied
    rw [prodAt_singleton]
    cases ps with
    | nil =>
      simp only [List.isEmpty_nil, ↓reduceIte, List.map_nil]
      exact (List.filter_eq_self.mpr fun _ _ => rfl).symm
    | cons p ps' =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      apply List.filter_congr
      intro r _
      exact test_conjPred _ r
  | .join l r ps, hnd, hw, hcov => by
    simp only [JoinPlan.positions] at hnd hw ⊢
    simp only [JoinPlan.predsCovered, Bool.and_eq_true] at hcov
    rcases hcov with ⟨⟨hl_cov, hr_cov⟩, _⟩
    have hl_nd : l.positions.Nodup := (List.nodup_append.mp hnd).1
    have hr_nd : r.positions.Nodup := (List.nodup_append.mp hnd).2.1
    have hl_w : ∀ k ∈ l.positions, ∀ row ∈ f k, row.length = w k :=
      fun k hk => hw k (List.mem_append_left _ hk)
    have hr_w : ∀ k ∈ r.positions, ∀ row ∈ f k, row.length = w k :=
      fun k hk => hw k (List.mem_append_right _ hk)
    have ihl := evalPlan_eq f w target l hl_nd hl_w hl_cov
    have ihr := evalPlan_eq f w target r hr_nd hr_w hr_cov
    unfold evalPlan
    rw [ihl, ihr, prodAt_append]
    have hL : ∀ x ∈ prodAt f l.positions, ∀ y ∈ prodAt f r.positions,
        testAll (l.allApplied.map (remapPred w target (l.positions ++ r.positions))) (x ++ y) =
        testAll (l.allApplied.map (remapPred w target l.positions)) x := by
      intro x hx y _
      have hxlen : x.length = sumWidths w l.positions := prodAt_row_length f w hl_w x hx
      simp only [testAll, List.all_map]
      apply list_all_congr
      intro p hp
      simp only [Function.comp_def]
      exact remapPred_append_left w target l.positions r.positions p
        (JoinPlan.allApplied_covered w target l hl_cov p hp) x y hxlen
    have hR : ∀ x ∈ prodAt f l.positions, ∀ y ∈ prodAt f r.positions,
        testAll (r.allApplied.map (remapPred w target (l.positions ++ r.positions))) (x ++ y) =
        testAll (r.allApplied.map (remapPred w target r.positions)) y := by
      intro x hx y _
      have hxlen : x.length = sumWidths w l.positions := prodAt_row_length f w hl_w x hx
      simp only [testAll, List.all_map]
      apply list_all_congr
      intro p hp
      simp only [Function.comp_def]
      exact remapPred_append_right w target l.positions r.positions hnd p
        (JoinPlan.allApplied_covered w target r hr_cov p hp) x y hxlen
    rw [joinRows_inner_filter_filter _ _ _ _ _ _ _ hL hR]
    apply List.filter_congr
    intro xy _
    simp only [JoinPlan.allApplied, List.map_append, testAll_append, test_conjPred]

/-- Emit a `JoinPlan` directly into SummonDB DAG `Replacement` nodes. -/
private def emitPlan (ids : List Nat) (w : Nat → Nat) (target : List Nat) :
    JoinPlan → Graph → Replacement
  | .leaf k ps, pad =>
    let leafRef := ids[k]?.getD 0 + pad.length
    if ps.isEmpty then .bypass leafRef
    else ⟨[.filter (conjPred (ps.map (remapPred w target [k]))) leafRef], 0⟩
  | .join l r ps, pad =>
    let el := emitPlan ids w target l pad
    let er := emitPlan ids w target r (el.nodes ++ pad)
    let p := conjPred (ps.map (remapPred w target (l.positions ++ r.positions)))
    ⟨.join .inner p (el.output + er.nodes.length) er.output :: er.nodes ++ el.nodes, 0⟩

private theorem emitPlan_sound (db : DB) (g : Graph) (ids : List Nat) (w : Nat → Nat)
    (target : List Nat) :
    ∀ (t : JoinPlan) (pad : Graph),
      (emitPlan ids w target t pad).result db (pad ++ g) =
        evalPlan (fun k => read (tables db g) (ids[k]?.getD 0)) w target t
  | .leaf k ps, pad => by
    unfold emitPlan evalPlan
    dsimp only
    split
    · exact read_append db pad g (ids[k]?.getD 0)
    · simp only [Replacement.result, List.cons_append, List.nil_append, tables_cons, read_cons,
        Node.exec]
      rw [read_append db pad g (ids[k]?.getD 0)]
      rfl
  | .join l r ps, pad => by
    unfold emitPlan evalPlan
    dsimp only
    have hl := emitPlan_sound db g ids w target l pad
    have hr := emitPlan_sound db g ids w target r ((emitPlan ids w target l pad).nodes ++ pad)
    change read (tables db ((emitPlan ids w target l pad).nodes ++ (pad ++ g)))
      (emitPlan ids w target l pad).output = _ at hl
    change read (tables db ((emitPlan ids w target r ((emitPlan ids w target l pad).nodes ++ pad)).nodes ++
      (((emitPlan ids w target l pad).nodes ++ pad) ++ g)))
      (emitPlan ids w target r ((emitPlan ids w target l pad).nodes ++ pad)).output = _ at hr
    rw [List.append_assoc] at hr
    simp only [Replacement.result, List.cons_append, List.append_assoc, tables_cons, read_cons,
      Node.exec]
    rw [read_append, hl, hr]
    rfl

private theorem result_project_cons (db : DB) (g : Graph) (es : List Expr) (body : Replacement) :
    Replacement.result ⟨.project es body.output :: body.nodes, 0⟩ db g =
      (body.result db g).map (SummonDB.project es) := by
  simp only [Replacement.result, List.cons_append, tables_cons, read_cons, Node.exec]
  rfl

/-- General `BagEq` theorem for any certified `JoinPlan` over a permutation of `target`. -/
private theorem evalPlan_perm_bag (f : Nat → Table) (w : Nat → Nat)
    (target : List Nat) (allPreds : List Pred) (t : JoinPlan)
    (htarget_nd : target.Nodup)
    (hperm : t.positions.Perm target)
    (hw : ∀ k ∈ target, ∀ r ∈ f k, r.length = w k)
    (hcov : t.predsCovered w target = true)
    (h1 : ∀ p ∈ allPreds, predImpliedBy t.allApplied p = true)
    (h2 : ∀ p ∈ t.allApplied, predImpliedBy allPreds p = true) :
    BagEq
      ((evalPlan f w target t).map (SummonDB.project (restoreFor w t.positions target)))
      ((prodAt f target).filter (testAll allPreds)) := by
  have hnd : t.positions.Nodup := hperm.nodup_iff.mpr htarget_nd
  have hw_pos : ∀ k ∈ t.positions, ∀ r ∈ f k, r.length = w k :=
    fun k hk => hw k (hperm.mem_iff.mp hk)
  have hsub_target : ∀ i ∈ target, i ∈ t.positions := fun i hi => hperm.mem_iff.mpr hi
  rw [evalPlan_eq f w target t hnd hw_pos hcov]
  have hfilt_eq :
      (prodAt f t.positions).filter (testAll (t.allApplied.map (remapPred w target t.positions))) =
      (prodAt f t.positions).filter
        (fun r => testAll allPreds (SummonDB.project (restoreFor w t.positions target) r)) := by
    apply List.filter_congr
    intro r _
    have hmap : testAll (t.allApplied.map (remapPred w target t.positions)) r =
        testAll t.allApplied (SummonDB.project (restoreFor w t.positions target) r) := by
      simp only [testAll, List.all_map]
      apply list_all_congr
      intro p _
      simp only [Function.comp_def, remapPred, remapCols_eq_restoreFor w target t.positions hsub_target]
      exact Pred.test_substCols (restoreFor w t.positions target) p r
    rw [hmap]
    exact testAll_eq_of_mutual_implied h2 h1 _
  rw [hfilt_eq]
  have hcomp :
      (fun r => testAll allPreds (SummonDB.project (restoreFor w t.positions target) r)) =
      testAll allPreds ∘ SummonDB.project (restoreFor w t.positions target) := rfl
  rw [hcomp, ← List.filter_map]
  exact BagEq.filter (testAll allPreds) (prodAt_perm_bag f w hw_pos hnd hperm)

/-- Exact equality when `t.positions = target` (no column-restoring projection needed). -/
private theorem evalPlan_same_order_eq (f : Nat → Table) (w : Nat → Nat)
    (target : List Nat) (allPreds : List Pred) (t : JoinPlan)
    (htarget_nd : target.Nodup)
    (hpos : t.positions = target)
    (hw : ∀ k ∈ target, ∀ r ∈ f k, r.length = w k)
    (hcov : t.predsCovered w target = true)
    (h1 : ∀ p ∈ allPreds, predImpliedBy t.allApplied p = true)
    (h2 : ∀ p ∈ t.allApplied, predImpliedBy allPreds p = true) :
    evalPlan f w target t = (prodAt f target).filter (testAll allPreds) := by
  have hnd : t.positions.Nodup := hpos ▸ htarget_nd
  have hw_pos : ∀ k ∈ t.positions, ∀ r ∈ f k, r.length = w k :=
    fun k hk => hw k (hpos ▸ hk)
  rw [evalPlan_eq f w target t hnd hw_pos hcov, hpos]
  apply List.filter_congr
  intro r hr
  have hself : SummonDB.project (restoreFor w target target) r = r :=
    project_restoreFor_self f w hw htarget_nd r hr
  have hmap : testAll (t.allApplied.map (remapPred w target target)) r =
      testAll t.allApplied r := by
    simp only [testAll, List.all_map]
    apply list_all_congr
    intro p _
    simp only [Function.comp_def, remapPred,
      remapCols_eq_restoreFor w target target (fun _ hi => hi),
      Pred.test_substCols, hself]
  rw [hmap]
  exact testAll_eq_of_mutual_implied h2 h1 r

/-! ## 6. Predicate-Aware Connected Subset-DP and Greedy Fallback -/

private def exprMask (w : Nat → Nat) (target : List Nat) : Expr → Nat
  | .lit _ => 0
  | .col c => match colOwner w target c with
    | some i => 1 <<< i
    | none => 0
  | .abs a => exprMask w target a
  | .add a b | .mul a b | .call _ a b => exprMask w target a ||| exprMask w target b

private def predMask (w : Nat → Nat) (target : List Nat) : Pred → Nat
  | .const _ | .unknown => 0
  | .isNull a => exprMask w target a
  | .notDistinct a b | .gt a b | .eq a b => exprMask w target a ||| exprMask w target b
  | .and a b | .or a b => predMask w target a ||| predMask w target b
  | .neg p => predMask w target p

private def isEquiPred : Pred → Bool
  | .eq _ _ | .notDistinct _ _ => true
  | _ => false

private def popcount (n : Nat) : Nat :=
  let rec go : Nat → Nat → Nat → Nat
    | 0, _, acc => acc
    | fuel + 1, x, acc =>
      if x == 0 then acc else go fuel (x >>> 1) (acc + (x &&& 1))
  go 16 n 0

private def singleBitIndex (mask n : Nat) : Option Nat :=
  (List.range n).find? fun k => mask == (1 <<< k)

/-- Adjust leaf row estimate for single-leaf predicates pushed onto the leaf. -/
def estFilteredRows (base : Nat) (ps : List Pred) : Nat :=
  ps.foldl (fun r p =>
    let d := if isEquiPred p then 4 else 2
    max 1 (r / d)) base

/-- Conservative cardinality estimate for joining two subplans of estimated row counts `r1, r2`
    under `connecting` join predicates. -/
def estJoinRows (r1 r2 : Nat) (connecting : List Pred) : Nat :=
  if connecting.isEmpty then
    r1 * r2
  else
    let nEqui := (connecting.filter isEquiPred).length
    let nOther := connecting.length - nEqui
    if nEqui > 0 then
      -- Equi-join: `r1 * r2 / max 1 (max r1 r2) = min r1 r2`, reduced by extra conjuncts.
      let base := max 1 (min r1 r2)
      let extraDiv := (1 <<< (nEqui - 1)) * (1 <<< nOther)
      max 1 (base / max 1 extraDiv)
    else
      -- Non-equi (theta) join: prefer over cross product, less selective than equi-join.
      let thetaDiv := 3 * (1 <<< (nOther - 1))
      max 1 ((r1 * r2) / max 1 thetaDiv)

end EquiDP

/-- Cost model parameterizing `order.equi-dp` base leaf counts, leaf-filter cardinality
    estimation, and join output estimation. -/
structure EquiCostModel where
  /-- Per-node base row estimates on `g` (indexed by DAG node ID). -/
  baseRows : Graph → List (Option Nat)
  /-- Estimate output rows after pushing leaf-local predicates `ps` onto DAG node `leafId`
      in `g`. -/
  filterRows : Graph → Nat → List Pred → Nat
  /-- Estimate output rows of joining two subplans of estimated sizes `r1, r2` under
      `connecting` join predicates. -/
  joinRows : Nat → Nat → List Pred → Nat := EquiDP.estJoinRows
  /-- Optional `Stats` enabling single-pass `tabulate (Node.planStats s) g` for both
      sampled/histogram leaf filtering and NDV/histogram join cardinality estimation. -/
  stats : Option Stats := none

/-- Build an `EquiCostModel` from a base-row estimator with structural filter/join heuristics. -/
def EquiCostModel.ofRows (rows : Graph → List (Option Nat)) : EquiCostModel where
  baseRows := rows
  filterRows := fun g leafId ps =>
    let base := max 1 ((rows g)[leafId]?.join.getD 1)
    EquiDP.estFilteredRows base ps
  joinRows := EquiDP.estJoinRows
  stats := none

/-- Default structural cost model using `JoinOrder.structuralRows`. -/
def structuralCostModel : EquiCostModel :=
  EquiCostModel.ofRows JoinOrder.structuralRows

/-- Build a statistics- and sample-aware `EquiCostModel` driven by `Node.planStats stats`
    (invoking `stats.refine` with reservoir samples, histograms, MCVs, and column NDVs). -/
def EquiCostModel.ofStats (s : Stats) : EquiCostModel where
  baseRows := fun g => (tabulate (Node.planStats s) g).map (some ·.rows)
  filterRows := fun g leafId ps =>
    let cache := tabulate (Node.planStats s) g
    if ps.isEmpty then (read cache leafId).rows
    else (Node.planStats s (read cache) (.filter (EquiDP.conjPred ps) leafId)).rows
  joinRows := EquiDP.estJoinRows
  stats := some s

namespace EquiDP

private structure DPEntry where
  plan : JoinPlan
  mask : Nat
  rows : Nat
  crossCount : Nat
  cost : Nat
  firstPos : Nat
  planStats : Option PlanStats := none

/-- Close cross-leaf column equalities transitively across distinct leaves, tagging each
    equality edge with its canonical equivalence-class representative (when every leaf
    contributes at most one column to the class) so `combineExact` emits at most one
    spanning equality per equivalence class at each join. -/
private def expandJoinPreds (w : Nat → Nat) (target : List Nat)
    (allPreds : List Pred) (rawJoinPreds : List (Pred × Nat)) :
    List (Pred × Nat × Option Nat) := Id.run do
  let edges := (colEqEdges allPreds).filter fun (x, y) =>
    (colOwner w target x).isSome && (colOwner w target y).isSome
  if edges.isEmpty then
    return rawJoinPreds.map fun (p, m) => (p, m, none)
  let cols := (edges.flatMap fun (a, b) => [a, b]).eraseDups
  let mut colClass : List (Nat × Nat) := []
  let mut classMembers : List (Nat × List Nat) := []
  for c in cols do
    if (colClass.lookup c).isNone then
      let members := (c :: eqNeighbors edges c).eraseDups
      let owners := members.filterMap (colOwner w target)
      let distinctLeaves := owners.length == members.length &&
        owners.eraseDups.length == owners.length
      if members.length ≥ 2 && members.length ≤ 8 && distinctLeaves then
        let rep := members.foldl min c
        for m in members do
          colClass := (m, rep) :: colClass
        classMembers := (rep, members) :: classMembers
  let mut out : List (Pred × Nat × Option Nat) := rawJoinPreds.map fun (p, m) =>
    let cid? := match p with
      | .eq (.col x) (.col y) =>
        match colClass.lookup x, colClass.lookup y with
        | some cx, some cy => if cx == cy then some cx else none
        | _, _ => none
      | _ => none
    (p, m, cid?)
  let mut seenPairs : List (Nat × Nat) := rawJoinPreds.filterMap fun (p, _) =>
    match p with
    | .eq (.col x) (.col y) => some (min x y, max x y)
    | _ => none
  for (rep, members) in classMembers do
    if members.length ≥ 3 then
      for x in members do
        for y in members do
          if x < y then
            let pair := (x, y)
            if !seenPairs.contains pair then
              match colOwner w target x, colOwner w target y with
              | some lx, some ly =>
                if lx != ly then
                  seenPairs := pair :: seenPairs
                  out := out ++ [(.eq (.col x) (.col y), (1 <<< lx) ||| (1 <<< ly), some rep)]
              | _, _ => pure ()
  return out

/-- Combine two disjoint DP entries keeping `left` on the left and `right` on the right
    (preserving exact leaf order), attaching all newly covered join predicates directly onto
    the `.join .inner` node and scoring with the `EquiCostModel` / `Stats` cost model. -/
private def combineExact (model : EquiCostModel) (w : Nat → Nat) (target : List Nat)
    (joinPreds : List (Pred × Nat × Option Nat)) (left right : DPEntry) : DPEntry :=
  let combinedMask := left.mask ||| right.mask
  let rawConnecting := joinPreds.filter fun (_, m, _) =>
    (m &&& combinedMask) == m && (m &&& left.mask) != 0 && (m &&& right.mask) != 0
  let connecting := (rawConnecting.foldl (fun (acc : List Pred × List Nat) (p, _, cid?) =>
    match cid? with
    | none => (acc.1 ++ [p], acc.2)
    | some cid =>
      if acc.2.contains cid then acc
      else (acc.1 ++ [p], cid :: acc.2)) ([], [])).1
  let (outRows, outStats) :=
    if connecting.isEmpty then
      let r := max 1 (model.joinRows left.rows right.rows connecting)
      let st := match left.planStats, right.planStats with
        | some psL, some psR =>
          some { rows := r, origins := do return (← psL.origins) ++ (← psR.origins) }
        | _, _ => none
      (r, st)
    else
      let fallback := max 1 (model.joinRows left.rows right.rows connecting)
      match model.stats.bind (·.refine), left.planStats, right.planStats with
      | some step, some psL, some psR =>
        let lPos := left.plan.positions
        let rPos := right.plan.positions
        let lWidth := sumWidths w lPos
        if psL.origins.all (·.length == lWidth) then
          let combinedPos := lPos ++ rPos
          let q := conjPred (connecting.map (remapPred w target combinedPos))
          let get : Nat → PlanStats := fun | 0 => psL | _ => psR
          let joined := step get (.join .inner q 0 1) fallback
          let r := max 1 joined.rows
          (r, some { joined with rows := r })
        else
          let st := some { rows := fallback,
                           origins := do return (← psL.origins) ++ (← psR.origins) }
          (fallback, st)
      | _, psL?, psR? =>
        let st := match psL?, psR? with
          | some psL, some psR =>
            some { rows := fallback,
                   origins := do return (← psL.origins) ++ (← psR.origins) }
          | _, _ => none
        (fallback, st)
  let isCross := if connecting.isEmpty then 1 else 0
  let nEqui := (connecting.filter isEquiPred).length
  let rowCost :=
    if connecting.isEmpty then
      2 * outRows + 2 * right.rows + left.rows
    else if nEqui == 0 then
      -- Non-equi (theta) join cannot use a simple hash build/probe.
      3 * outRows + 4 * right.rows + 2 * left.rows
    else if connecting.length == 1 then
      -- Pure single-key equijoin: hash build + probe + output materialization.
      2 * outRows + 2 * right.rows + left.rows
    else
      -- Multi-key or residual equijoin: modest per-extra-predicate build overhead.
      let extraPreds := connecting.length - 1
      2 * outRows + 2 * right.rows + left.rows + (extraPreds * right.rows) / 4
  -- Charge traffic in cache lines, in addition to per-row CPU work.
  -- Use filtered leaf statistics and propagate the retained payload through
  -- synthetic DP entries even when the estimator falls back to cardinalities.
  let widths := do
    let l ← left.planStats.bind (·.rowBytes)
    let r ← right.planStats.bind (·.rowBytes)
    return (l, r)
  let stepCost := match widths with
    | none => rowCost
    | some (l, r) =>
      rowCost + (left.rows * l + 2 * right.rows * r + outRows * (l + r)) / 64
  let outStats := outStats.map fun st =>
    { st with rowBytes := st.rowBytes <|> widths.map (fun (l, r) => l + r) }
  { plan := .join left.plan right.plan connecting
    mask := combinedMask
    rows := outRows
    crossCount := left.crossCount + right.crossCount + isCross
    cost := left.cost + right.cost + stepCost
    firstPos := left.firstPos
    planStats := outStats }

/-- Combine two disjoint DP entries, placing the smaller-estimated side on the RIGHT (build side)
    and attaching all newly covered join predicates directly onto the `.join .inner` node. -/
private def combineEntries (model : EquiCostModel) (w : Nat → Nat) (target : List Nat)
    (joinPreds : List (Pred × Nat × Option Nat)) (e1 e2 : DPEntry) : DPEntry :=
  let (size1, size2) := match e1.planStats, e2.planStats with
    | some l, some r => Cost.RowSizing.buildSizes {} l r
    | _, _ => (e1.rows, e2.rows)
  let (left, right) :=
    if size1 < size2 then (e2, e1)
    else if size2 < size1 then (e1, e2)
    else if e1.firstPos ≤ e2.firstPos then (e1, e2)
    else (e2, e1)
  combineExact model w target joinPreds left right

private def betterEntry (cand cur : DPEntry) : Bool :=
  cand.crossCount < cur.crossCount ||
    (cand.crossCount == cur.crossCount && cand.cost < cur.cost)

/-- Connected subset-DP for `n ≤ 8` leaves: prefers connected joins (zero cross products)
    first and minimizes cumulative join cost, falling back to minimum cross products only
    for disconnected components or hyperedges. -/
private def subsetDP (model : EquiCostModel) (w : Nat → Nat) (target : List Nat)
    (singletons : Array DPEntry) (joinPreds : List (Pred × Nat × Option Nat)) :
    Option JoinPlan := Id.run do
  let n := singletons.size
  if n == 0 then return none
  let total := 1 <<< n
  let fullMask := total - 1
  let mut dp : Array (Option DPEntry) := Array.replicate total none
  for h : k in [0:n] do
    let e := singletons[k]
    dp := dp.set! e.mask (some e)
  for size in [2:n+1] do
    for mask in [1:total] do
      if popcount mask == size then
        let mut best : Option DPEntry := none
        let mut sub := (mask - 1) &&& mask
        while sub > 0 do
          let comp := mask ^^^ sub
          if sub < comp then
            match dp[sub]?, dp[comp]? with
            | some (some e1), some (some e2) =>
              let skip := match best with
                | some cur => cur.crossCount == 0 && e1.crossCount + e2.crossCount > 0
                | none => false
              if !skip then
                let cand := combineEntries model w target joinPreds e1 e2
                best := match best with
                  | none => some cand
                  | some cur => if betterEntry cand cur then some cand else some cur
            | _, _ => pure ()
          sub := (sub - 1) &&& mask
        dp := dp.set! mask best
  match dp[fullMask]? with
  | some (some e) => return some e.plan
  | _ => return none

/-- Connected-first greedy fallback for `n > 8` leaves. -/
private def greedyJoin (model : EquiCostModel) (w : Nat → Nat) (target : List Nat)
    (singletons : List DPEntry) (joinPreds : List (Pred × Nat × Option Nat)) :
    Option JoinPlan :=
  let rec go : Nat → List DPEntry → Option JoinPlan
    | _, [] => none
    | _, [e] => some e.plan
    | 0, e :: _ => some e.plan
    | fuel + 1, es =>
      let pairs := (List.range es.length).flatMap fun i =>
        (List.range es.length).filterMap fun j =>
          if i < j then
            match es[i]?, es[j]? with
            | some e1, some e2 => some (i, j, combineEntries model w target joinPreds e1 e2)
            | _, _ => none
          else none
      let picked := pairs.foldl (fun best cur =>
        match best with
        | none => some cur
        | some b => if betterEntry cur.2.2 b.2.2 then some cur else some b) none
      match picked with
      | none => es.head?.map DPEntry.plan
      | some (bi, bj, merged) =>
        let rest := es.zipIdx.filterMap fun (e, idx) =>
          if idx == bi || idx == bj then none else some e
        go fuel (merged :: rest)
  go singletons.length singletons

/-- Order-preserving $O(n^3)$ matrix-chain interval DP over contiguous leaf ranges `[lo, hi)`.
    Because every merge keeps `[lo..mid)` before `[mid..hi)`, the resulting `plan.positions`
    is always `List.range n = target`, enabling exact list-equality rewrites even under `LIMIT`. -/
private def intervalDP (model : EquiCostModel) (w : Nat → Nat) (target : List Nat)
    (singletons : Array DPEntry) (joinPreds : List (Pred × Nat × Option Nat)) :
    Option JoinPlan := Id.run do
  let n := singletons.size
  if n == 0 then return none
  let stride := n + 1
  let mut dp : Array (Option DPEntry) := Array.replicate (stride * stride) none
  for h : lo in [0:n] do
    dp := dp.set! (lo * stride + (lo + 1)) (some singletons[lo])
  for len in [2:n+1] do
    for lo in [0:n - len + 1] do
      let hi := lo + len
      let mut best : Option DPEntry := none
      for mid in [lo + 1:hi] do
        match dp[lo * stride + mid]?, dp[mid * stride + hi]? with
        | some (some eL), some (some eR) =>
          let skip := match best with
            | some cur => cur.crossCount == 0 && eL.crossCount + eR.crossCount > 0
            | none => false
          if !skip then
            let cand := combineExact model w target joinPreds eL eR
            best := match best with
              | none => some cand
              | some cur => if betterEntry cand cur then some cand else some cur
        | _, _ => pure ()
      dp := dp.set! (lo * stride + hi) best
  match dp[n]? with
  | some (some e) => return some e.plan
  | _ => return none

/-- Partition `allPreds` into leaf-local predicates and multi-leaf join predicates, and build
    costed singleton `DPEntry` leaves using `model` (`EquiCostModel` / `Stats`). -/
private def prepareSingletons (model : EquiCostModel) (g : Graph) (ids : List Nat)
    (w : Nat → Nat) (target : List Nat) (allPreds : List Pred) :
    Array DPEntry × List (Pred × Nat × Option Nat) :=
  let n := ids.length
  let (planCache?, estimates) := match model.stats with
    | some s =>
      let cache := tabulate (Node.planStats s) g
      (some cache, cache.map fun (st : PlanStats) => some st.rows)
    | none => (none, model.baseRows g)
  let baseRows : Array Nat := (ids.map fun id => max 1 (estimates[id]?.join.getD 1)).toArray
  -- Pick the smallest-estimated leaf as host for zero-column constant predicates.
  let constHost : Nat :=
    (List.range n).foldl (fun best k =>
      if baseRows[k]?.getD 1 < baseRows[best]?.getD 1 then k else best) 0
  -- Partition `allPreds` into single-leaf predicates and multi-leaf join predicates.
  let (leafPredsArr, rawJoinPreds) := Id.run do
    let mut lp : Array (List Pred) := Array.replicate n []
    let mut jp : List (Pred × Nat) := []
    for p in allPreds do
      let m := predMask w target p
      if m == 0 then
        lp := lp.set! constHost (lp[constHost]?.getD [] ++ [p])
      else
        match singleBitIndex m n with
        | some k => lp := lp.set! k (lp[k]?.getD [] ++ [p])
        | none => jp := jp ++ [(p, m)]
    return (lp, jp)
  let joinPreds := expandJoinPreds w target allPreds rawJoinPreds
  let singletons : Array DPEntry := (List.range n).toArray.map fun k =>
    let leafId := ids[k]?.getD 0
    let ps := leafPredsArr[k]?.getD []
    let localPreds := ps.map (remapPred w target [k])
    let (est, leafStats?) := match model.stats, planCache? with
      | some s, some cache =>
        let st :=
          if localPreds.isEmpty then read cache leafId
          else Node.planStats s (read cache) (.filter (conjPred localPreds) leafId)
        let r := max 1 st.rows
        (r, some { st with rows := r })
      | _, _ =>
        let r :=
          if localPreds.isEmpty then baseRows[k]?.getD 1
          else max 1 (model.filterRows g leafId localPreds)
        (r, none)
    { plan := .leaf k ps
      mask := 1 <<< k
      rows := est
      crossCount := 0
      cost := 0
      firstPos := k
      planStats := leafStats? }
  (singletons, joinPreds)

/-- Build the predicate-aware join plan for `ids` and `allPreds`. -/
private def planJoin (model : EquiCostModel) (g : Graph) (ids : List Nat)
    (w : Nat → Nat) (target : List Nat) (allPreds : List Pred) : Option JoinPlan :=
  let (singletons, joinPreds) := prepareSingletons model g ids w target allPreds
  if ids.length ≤ 8 then
    subsetDP model w target singletons joinPreds
  else
    greedyJoin model w target singletons.toList joinPreds

/-- Build an order-preserving predicate-aware join plan for `ids` and `allPreds` via interval DP. -/
private def planJoinExact (model : EquiCostModel) (g : Graph) (ids : List Nat)
    (w : Nat → Nat) (target : List Nat) (allPreds : List Pred) : Option JoinPlan :=
  let (singletons, joinPreds) := prepareSingletons model g ids w target allPreds
  intervalDP model w target singletons joinPreds

/-! ## 7. Verified `BagExpansion` and `Rule` Export -/

private def applyEquiDPCore (model : EquiCostModel) (g : Graph) (n : Node) :
    Option Replacement :=
  let widths := tabulate rowWidthProperty.derive g
  match extractJoinRoot g widths n with
  | none => none
  | some c =>
    let ids := c.ids
    let allPreds := c.preds
    let target := List.range ids.length
    let w : Nat → Nat := fun k => (read widths (ids[k]?.getD 0)).getD 0
    match planJoin model g ids w target allPreds with
    | none => none
    | some plan =>
      if permCheck plan.positions target &&
          plan.predsCovered w target &&
          allPreds.all (predImpliedBy plan.allApplied) &&
          plan.allApplied.all (predImpliedBy allPreds) then
        let body := emitPlan ids w target plan []
        some <|
          if plan.positions == target then
            body
          else
            ⟨.project (restoreFor w plan.positions target) body.output :: body.nodes, 0⟩
      else none

private theorem applyEquiDPCore_sound (model : EquiCostModel) (db : DB) (g : Graph)
    (n : Node) {rep : Replacement} (h : applyEquiDPCore model g n = some rep) :
    BagEq (rep.result db g) (n.exec db (read (tables db g))) := by
  unfold applyEquiDPCore at h
  dsimp only at h
  cases hex : extractJoinRoot g (tabulate rowWidthProperty.derive g) n with
  | none => simp [hex] at h
  | some c =>
    simp only [hex] at h
    obtain ⟨hroot_eq, hwidths⟩ := extractJoinRoot_sound db g n hex
    let widths := tabulate rowWidthProperty.derive g
    let target := List.range c.ids.length
    let w : Nat → Nat := fun k => (read widths (c.ids[k]?.getD 0)).getD 0
    let f : Nat → Table := fun k => read (tables db g) (c.ids[k]?.getD 0)
    cases hplan : planJoin model g c.ids w target c.preds with
    | none =>
      change (match planJoin model g c.ids w target c.preds with | none => _ | some _ => _) = some rep at h
      simp [hplan] at h
    | some plan =>
      change (match planJoin model g c.ids w target c.preds with | none => _ | some _ => _) = some rep at h
      simp only [hplan] at h
      split at h
      · next hok =>
        simp only [Option.some.injEq] at h
        subst h
        simp only [Bool.and_eq_true, List.all_eq_true] at hok
        rcases hok with ⟨⟨⟨hpermB, hcov⟩, h1⟩, h2⟩
        have hperm : plan.positions.Perm target := permCheck_sound hpermB
        have htarget_nd : target.Nodup := List.nodup_range ..
        have hw : ∀ k ∈ target, ∀ r ∈ f k, r.length = w k := by
          intro k hk_mem r hr
          have hk : k < c.ids.length := List.mem_range.mp hk_mem
          have hget : c.ids[k]?.getD 0 = c.ids[k] := by simp [List.getElem?_eq_getElem hk]
          have hsome : (read widths c.ids[k]).isSome = true := hwidths c.ids[k] (List.getElem_mem hk)
          cases hwopt : read widths c.ids[k] with
          | none => simp [hwopt] at hsome
          | some wk =>
            change r ∈ read (tables db g) (c.ids[k]?.getD 0) at hr
            change r.length = (read widths (c.ids[k]?.getD 0)).getD 0
            rw [hget] at hr ⊢
            rw [hwopt]
            exact rowWidthProperty.correct db trivial g c.ids[k] wk hwopt r hr
        have hprod_eq : (prodAt f target).filter (testAll c.preds) =
            n.exec db (read (tables db g)) := by
          rw [hroot_eq, prodAt_eq_product, map_getD_range]
        have hemit := emitPlan_sound db g c.ids w target plan []
        rw [List.nil_append] at hemit
        split
        · next hsame =>
          have hpos : plan.positions = target := eq_of_beq hsame
          rw [hemit, evalPlan_same_order_eq f w target c.preds plan htarget_nd hpos hw hcov h1 h2,
            hprod_eq]
          exact BagEq.refl _
        · rw [result_project_cons, hemit, ← hprod_eq]
          exact evalPlan_perm_bag f w target c.preds plan htarget_nd hperm hw hcov h1 h2
      · cases h

private def applyEquiDP (model : EquiCostModel) (g : Graph) (n : Node) : Replacement :=
  match n with
  | .calc p es i =>
    match applyEquiDPCore model g (.filter p i) with
    | some body => ⟨.project es body.output :: body.nodes, 0⟩
    | none => .keep n
  | _ => (applyEquiDPCore model g n).getD (.keep n)

private theorem applyEquiDP_sound (model : EquiCostModel) (db : DB) (g : Graph)
    (n : Node) :
    BagEq ((applyEquiDP model g n).result db g) (n.exec db (read (tables db g))) := by
  unfold applyEquiDP
  split
  · next p es i =>
    cases h : applyEquiDPCore model g (.filter p i) with
    | none => exact BagEq.refl _
    | some body =>
      rw [result_project_cons]
      exact BagEq.map (SummonDB.project es) (applyEquiDPCore_sound model db g (.filter p i) h)
  · cases h : applyEquiDPCore model g n with
    | none => exact BagEq.refl _
    | some body => exact applyEquiDPCore_sound model db g n h

private def applyEquiDPExactCore (model : EquiCostModel) (g : Graph) (n : Node) :
    Option Replacement :=
  let widths := tabulate rowWidthProperty.derive g
  match extractJoinRoot g widths n with
  | none => none
  | some c =>
    let ids := c.ids
    let allPreds := c.preds
    let target := List.range ids.length
    let w : Nat → Nat := fun k => (read widths (ids[k]?.getD 0)).getD 0
    match planJoinExact model g ids w target allPreds with
    | none => none
    | some plan =>
      if plan.positions == target &&
          plan.predsCovered w target &&
          allPreds.all (predImpliedBy plan.allApplied) &&
          plan.allApplied.all (predImpliedBy allPreds) then
        some (emitPlan ids w target plan [])
      else none

private theorem applyEquiDPExactCore_sound (model : EquiCostModel) (db : DB) (g : Graph)
    (n : Node) {rep : Replacement} (h : applyEquiDPExactCore model g n = some rep) :
    rep.result db g = n.exec db (read (tables db g)) := by
  unfold applyEquiDPExactCore at h
  dsimp only at h
  cases hex : extractJoinRoot g (tabulate rowWidthProperty.derive g) n with
  | none => simp [hex] at h
  | some c =>
    simp only [hex] at h
    obtain ⟨hroot_eq, hwidths⟩ := extractJoinRoot_sound db g n hex
    let widths := tabulate rowWidthProperty.derive g
    let target := List.range c.ids.length
    let w : Nat → Nat := fun k => (read widths (c.ids[k]?.getD 0)).getD 0
    let f : Nat → Table := fun k => read (tables db g) (c.ids[k]?.getD 0)
    cases hplan : planJoinExact model g c.ids w target c.preds with
    | none =>
      change (match planJoinExact model g c.ids w target c.preds with | none => _ | some _ => _) = some rep at h
      simp [hplan] at h
    | some plan =>
      change (match planJoinExact model g c.ids w target c.preds with | none => _ | some _ => _) = some rep at h
      simp only [hplan] at h
      split at h
      · next hok =>
        simp only [Option.some.injEq] at h
        subst h
        simp only [Bool.and_eq_true, List.all_eq_true] at hok
        rcases hok with ⟨⟨⟨hsame, hcov⟩, h1⟩, h2⟩
        have hpos : plan.positions = target := eq_of_beq hsame
        have htarget_nd : target.Nodup := List.nodup_range ..
        have hw : ∀ k ∈ target, ∀ r ∈ f k, r.length = w k := by
          intro k hk_mem r hr
          have hk : k < c.ids.length := List.mem_range.mp hk_mem
          have hget : c.ids[k]?.getD 0 = c.ids[k] := by simp [List.getElem?_eq_getElem hk]
          have hsome : (read widths c.ids[k]).isSome = true := hwidths c.ids[k] (List.getElem_mem hk)
          cases hwopt : read widths c.ids[k] with
          | none => simp [hwopt] at hsome
          | some wk =>
            change r ∈ read (tables db g) (c.ids[k]?.getD 0) at hr
            change r.length = (read widths (c.ids[k]?.getD 0)).getD 0
            rw [hget] at hr ⊢
            rw [hwopt]
            exact rowWidthProperty.correct db trivial g c.ids[k] wk hwopt r hr
        have hprod_eq : (prodAt f target).filter (testAll c.preds) =
            n.exec db (read (tables db g)) := by
          rw [hroot_eq, prodAt_eq_product, map_getD_range]
        have hemit := emitPlan_sound db g c.ids w target plan []
        rw [List.nil_append] at hemit
        rw [hemit, evalPlan_same_order_eq f w target c.preds plan htarget_nd hpos hw hcov h1 h2,
          hprod_eq]
      · cases h

private def applyEquiDPExact (model : EquiCostModel) (g : Graph) (n : Node) : Replacement :=
  match n with
  | .calc p es i =>
    match applyEquiDPExactCore model g (.filter p i) with
    | some body => ⟨.project es body.output :: body.nodes, 0⟩
    | none => .keep n
  | _ => (applyEquiDPExactCore model g n).getD (.keep n)

private theorem applyEquiDPExact_sound (model : EquiCostModel) (db : DB) (g : Graph)
    (n : Node) :
    (applyEquiDPExact model g n).result db g = n.exec db (read (tables db g)) := by
  unfold applyEquiDPExact
  split
  · next p es i =>
    cases h : applyEquiDPExactCore model g (.filter p i) with
    | none => rfl
    | some body =>
      rw [result_project_cons]
      exact congrArg (List.map (SummonDB.project es))
        (applyEquiDPExactCore_sound model db g (.filter p i) h)
  · cases h : applyEquiDPExactCore model g n with
    | none => rfl
    | some body => exact applyEquiDPExactCore_sound model db g n h

end EquiDP

/-- Verified exact-list-equality `Expansion` for order-preserving predicate-aware equi-join
    interval DP (`order.equi-dp-exact`) parameterized by an `EquiCostModel`. -/
def equiDpExactExpansionWith (model : EquiCostModel) : Expansion where
  apply := EquiDP.applyEquiDPExact model
  sound := EquiDP.applyEquiDPExact_sound model

/-- Verified exact-list-equality `Expansion` for order-preserving predicate-aware equi-join
    interval DP (`order.equi-dp-exact`). -/
def equiDpExactExpansion (rows : Graph → List (Option Nat)) : Expansion :=
  equiDpExactExpansionWith (EquiCostModel.ofRows rows)

/-- Exact-list-equality order-preserving predicate-aware equi-join interval DP rule
    (`order.equi-dp-exact`) parameterized by an `EquiCostModel`. -/
def equiDpExactRuleWith (model : EquiCostModel) : Rule :=
  .ofExpansion ⟨"order.equi-dp-exact", "join-order", [.explore], 30,
    fun | .filter .. | .calc .. | .join .inner .. => true | _ => false⟩ (equiDpExactExpansionWith model)

/-- Exact-list-equality order-preserving predicate-aware equi-join interval DP rule
    (`order.equi-dp-exact`). -/
def equiDpExactRule (rows : Graph → List (Option Nat)) : Rule :=
  equiDpExactRuleWith (EquiCostModel.ofRows rows)

/-- Verified `BagExpansion` for predicate-aware equi-join graph DP ordering (`order.equi-dp`)
    parameterized by an `EquiCostModel`. -/
def equiDpBagExpansionWith (model : EquiCostModel) : BagExpansion where
  apply := EquiDP.applyEquiDP model
  sound := EquiDP.applyEquiDP_sound model

/-- Verified `BagExpansion` for predicate-aware equi-join graph DP ordering (`order.equi-dp`). -/
def equiDpBagExpansion (rows : Graph → List (Option Nat)) : BagExpansion :=
  equiDpBagExpansionWith (EquiCostModel.ofRows rows)

/-- Bag-preserving predicate-aware equi-join graph DP join ordering rule (`order.equi-dp`)
    parameterized by an `EquiCostModel`. -/
def equiDpRuleWith (model : EquiCostModel) : Rule :=
  .ofBagExpansion ⟨"order.equi-dp", "join-order", [.explore], 31,
    fun | .filter .. | .calc .. | .join .inner .. => true | _ => false⟩ (equiDpBagExpansionWith model)

/-- Bag-preserving predicate-aware equi-join graph DP join ordering rule (`order.equi-dp`). -/
def equiDpRule (rows : Graph → List (Option Nat)) : Rule :=
  equiDpRuleWith (EquiCostModel.ofRows rows)

end SummonDB.DAG
