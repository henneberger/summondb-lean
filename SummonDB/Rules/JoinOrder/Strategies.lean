import SummonDB.DAG.BagReplacement
import SummonDB.Metadata.Properties.Equivalence
import SummonDB.Rewrite.Registry.Core
import SummonDB.Metadata.Cardinality
import SummonDB.Rules.JoinOrder.Algebra
import SummonDB.Rules.JoinOrder.Enumeration

namespace SummonDB.DAG
namespace JoinOrder

private def cross (xs ys : Table) := joinRows .inner (.const true) xs ys

private theorem cross_unfold (xs ys : Table) :
    cross xs ys = xs.flatMap fun x => ys.map (x ++ ·) := by
  unfold cross joinRows
  exact List.filter_eq_self.mpr fun _ _ => rfl

private theorem assoc (a b c : Table) : cross (cross a b) c = cross a (cross b c) := by
  simp only [cross_unfold, List.flatMap_assoc, List.flatMap_map, List.map_flatMap,
    List.map_map, Function.comp_def, List.append_assoc]

private def product (db : DB) (g : Graph) (ids : List Nat) :=
  ids.foldr (fun k t => cross (read (tables db g) k) t) [[]]

private theorem product_append (db : DB) (g : Graph) (a b : List Nat) :
    product db g (a ++ b) = cross (product db g a) (product db g b) := by
  induction a with
  | nil => simp [product, cross_unfold]
  | cons i xs ih =>
    rw [List.cons_append]
    change cross _ (product db g (xs ++ b)) = cross (cross _ (product db g xs)) _
    rw [ih, assoc]

private def leaves (g : Graph) : Nat → Nat → List Nat
  | 0, i => [i]
  | fuel + 1, i => match prior g i with
    | .join .inner (.const true) a b => leaves g fuel a ++ leaves g fuel b
    | _ => [i]

private theorem product_single (db : DB) (g : Graph) (i : Nat) :
    product db g [i] = read (tables db g) i := by
  simp [product, cross_unfold]

private theorem leaves_sound (db : DB) (g : Graph) (fuel i : Nat) :
    product db g (leaves g fuel i) = read (tables db g) i := by
  induction fuel generalizing i with
  | zero => exact product_single db g i
  | succ fuel ih =>
    unfold leaves
    split
    · next a b hi =>
      rw [product_append, ih, ih, ← prior_exec db g i, hi]
      rfl
    · exact product_single db g i

/-! ## Column-restoring permutation soundness (`BagEq`) -/

private def permCheck (xs ys : List Nat) : Bool :=
  xs.mergeSort (· ≤ ·) == ys.mergeSort (· ≤ ·)

private theorem permCheck_sound {xs ys : List Nat} (h : permCheck xs ys = true) :
    xs.Perm ys := by
  have heq : xs.mergeSort (· ≤ ·) = ys.mergeSort (· ≤ ·) := eq_of_beq h
  exact (List.mergeSort_perm xs _).symm.trans (heq ▸ List.mergeSort_perm ys _)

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

private theorem project_colSlice_restoreFor (w : Nat → Nat) (ps ms : List Nat) (r : Row)
    {i : Nat} (hi : i ∈ ms) (hms : ms.Nodup) :
    SummonDB.project (colSlice (offsetOf w ms i) (w i))
      (SummonDB.project (restoreFor w ps ms) r) =
    SummonDB.project (colSlice (offsetOf w ps i) (w i)) r := by
  induction ms with
  | nil => cases hi
  | cons m rest ih =>
    obtain ⟨hm_not, hrest_nodup⟩ := List.nodup_cons.mp hms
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
      rw [show colSlice 0 (w m) = colSlice 0 (SummonDB.project (colSlice (offsetOf w ps m) (w m)) r).length by rw [← hlen]]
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

private theorem cross_bag_left {a₁ a₂ b : Table} (ha : BagEq a₁ a₂) :
    BagEq (cross a₁ b) (cross a₂ b) := by
  simp only [cross_unfold]
  exact BagEq.flatMap_left _ ha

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

/-- A contiguous interval of a Cartesian component. The emitter references the
    existing DAG leaves, retaining shared producers and exact row sequence. -/
private structure Block (g : Graph) where
  ids : List Nat
  pos : List Nat
  rows : Nat
  volume : Nat
  emit : Graph → Replacement
  exact : ∀ db pad, (emit pad).result db (pad ++ g) = product db g ids

private def singleton (g : Graph) (i posIdx rows : Nat) : Block g where
  ids := [i]
  pos := [posIdx]
  rows := rows
  volume := 0
  emit pad := .bypass (i + pad.length)
  exact db pad := (read_append db pad g i).trans (product_single db g i).symm

private def combine {g : Graph} (a b : Block g) : Block g where
  ids := a.ids ++ b.ids
  pos := a.pos ++ b.pos
  rows := a.rows * b.rows
  volume := a.volume + b.volume + a.rows * b.rows
  emit pad :=
    let l := a.emit pad
    let r := b.emit (l.nodes ++ pad)
    ⟨.join .inner (.const true) (l.output + r.nodes.length) r.output :: r.nodes ++ l.nodes, 0⟩
  exact db pad := by
    let l := a.emit pad
    let r := b.emit (l.nodes ++ pad)
    have hl := a.exact db pad
    have hr := b.exact db (l.nodes ++ pad)
    change read (tables db (l.nodes ++ (pad ++ g))) l.output = _ at hl
    change read (tables db (r.nodes ++ ((l.nodes ++ pad) ++ g))) r.output = _ at hr
    rw [List.append_assoc] at hr
    rw [product_append, ← hl, ← hr]
    simp only [Replacement.result, List.cons_append, List.append_assoc, tables_cons, read_cons, Node.exec]
    rw [read_append]
    rfl

def structuralRows (g : Graph) : List (Option Nat) :=
  (cardBounds .none g).map fun b => b.upper

private def partitions (rows : Graph → List (Option Nat)) (g : Graph) (ids : List Nat) : List (Block g) :=
  let estimates := rows g
  ids.zipIdx.map fun (i, k) => singleton g i k (estimates[i]?.join.getD 1)

private theorem result_project_cons (db : DB) (g : Graph) (es : List Expr) (body : Replacement) :
    Replacement.result ⟨.project es body.output :: body.nodes, 0⟩ db g =
      (body.result db g).map (SummonDB.project es) := by
  simp only [Replacement.result, List.cons_append, tables_cons, read_cons, Node.exec]
  rfl

private def emitChecked (rows : Graph → List (Option Nat)) (g : Graph) (a b : Nat)
    (pick : List (Block g) → Option (Block g)) : Replacement :=
  let ids := leaves g 2 a ++ leaves g 2 b
  let orig := Replacement.keep (.join .inner (.const true) a b)
  if ids.length < 3 then orig else
    match pick (partitions rows g ids) with
    | some block =>
      if block.ids = ids then block.emit []
      else
        let target := List.range ids.length
        let widths := tabulate rowWidthProperty.derive g
        if permCheck block.pos target &&
            (block.pos.map fun k => ids[k]?.getD 0) == block.ids &&
            ids.all (fun i => (read widths i).isSome) then
          let w := fun k => (read widths (ids[k]?.getD 0)).getD 0
          let body := block.emit []
          ⟨.project (restoreFor w block.pos target) body.output :: body.nodes, 0⟩
        else orig
    | none => orig

private def orderRule (rows : Graph → List (Option Nat))
    (pick : ∀ g, List (Block g) → Option (Block g)) : BagExpansion where
  apply g n := match n with
    | .join .inner (.const true) a b => emitChecked rows g a b (pick g)
    | _ => .keep n
  sound db g n := by
    split
    · next a b =>
      unfold emitChecked
      dsimp only
      split
      · exact BagEq.refl _
      · split
        · next block _ =>
          split
          · next h =>
            have hb := block.exact db []
            rw [List.nil_append, h, product_append, leaves_sound, leaves_sound] at hb
            rw [hb]
            exact BagEq.refl _
          · split
            · next hok =>
              simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hok
              rcases hok with ⟨⟨hpermB, hids⟩, hwidths⟩
              have hperm : block.pos.Perm (List.range (leaves g 2 a ++ leaves g 2 b).length) :=
                permCheck_sound hpermB
              have hnodup : block.pos.Nodup :=
                hperm.nodup_iff.mpr (List.nodup_range ..)
              let ids : List Nat := leaves g 2 a ++ leaves g 2 b
              let widths := tabulate rowWidthProperty.derive g
              let f : Nat → Table := fun k => read (tables db g) (ids[k]?.getD 0)
              let w : Nat → Nat := fun k => (read widths (ids[k]?.getD 0)).getD 0
              have hw : ∀ k ∈ block.pos, ∀ r ∈ f k, r.length = w k := by
                intro k hk_mem r hr
                have hk : k < ids.length := List.mem_range.mp (hperm.mem_iff.mp hk_mem)
                have hget : ids[k]?.getD 0 = ids[k] := by simp [List.getElem?_eq_getElem hk]
                have hsome : (read widths ids[k]).isSome = true := hwidths ids[k] (List.getElem_mem hk)
                cases hwopt : read widths ids[k] with
                | none => simp [hwopt] at hsome
                | some wk =>
                  change r ∈ read (tables db g) (ids[k]?.getD 0) at hr
                  change r.length = (read widths (ids[k]?.getD 0)).getD 0
                  rw [hget] at hr ⊢
                  rw [hwopt]
                  exact rowWidthProperty.correct db trivial g ids[k] wk hwopt r hr
              rw [result_project_cons]
              have hbe := block.exact db []
              rw [List.nil_append] at hbe
              rw [hbe, ← hids, ← prodAt_eq_product]
              have hbag := prodAt_perm_bag f w hw hnodup hperm
              have htarget : prodAt f (List.range ids.length) =
                  joinRows .inner (.const true) (read (tables db g) a) (read (tables db g) b) := by
                rw [prodAt_eq_product, map_getD_range, product_append, leaves_sound, leaves_sound]
                rfl
              rw [htarget] at hbag
              exact hbag
            · exact BagEq.refl _
        · exact BagEq.refl _
    · exact BagEq.refl _

private def best {α : Type} (score : α → Nat) (xs : List α) : Option α :=
  match xs with
  | [] => none
  | a :: as => some (as.foldl (fun x y => if score y < score x then y else x) a)

/-- Exact-order interval DP (no column-restoring projection needed). -/
private def dpExact {g : Graph} (xs : List (Block g)) : Option (Block g) := Id.run do
  let mut memo : List ((Nat × Nat) × Block g) :=
    xs.zipIdx.map fun (b, i) => ((i,1), b)
  for width in [2:xs.length+1] do
    for i in [0:xs.length+1-width] do
      let alternatives := (List.range (width-1)).filterMap fun j => do
        let l ← memo.lookup (i,j+1)
        let r ← memo.lookup (i+j+1,width-j-1)
        return combine l r
      if let some b := best Block.volume alternatives then
        memo := ((i,width), b) :: memo
  return memo.lookup (0,xs.length)

/-- Combine two blocks with the smaller-estimated block on the right (build side). -/
private def combineSmallerRight {g : Graph} (a b : Block g) : Block g :=
  if a.rows < b.rows then combine b a else combine a b

/-- Sort inputs by estimated row count ascending so smaller tables join first,
    then run interval DP placing the smaller child on the right (build side).
    The emitter restores column order via `restoreFor` whenever leaf order changes. -/
private def dpPerm {g : Graph} (xs : List (Block g)) : Option (Block g) := Id.run do
  let sorted := xs.mergeSort fun a b => decide (a.rows ≤ b.rows)
  let mut memo : List ((Nat × Nat) × Block g) :=
    sorted.zipIdx.map fun (b, i) => ((i,1), b)
  for width in [2:sorted.length+1] do
    for i in [0:sorted.length+1-width] do
      let alternatives := (List.range (width-1)).filterMap fun j => do
        let l ← memo.lookup (i,j+1)
        let r ← memo.lookup (i+j+1,width-j-1)
        return combineSmallerRight l r
      if let some b := best Block.volume alternatives then
        memo := ((i,width), b) :: memo
  return memo.lookup (0,sorted.length)

private def mergeAt {g : Graph} (xs : List (Block g)) (i : Nat) : List (Block g) :=
  match xs[i]?, xs[i+1]? with
  | some a, some b => xs.take i ++ combine a b :: xs.drop (i+2)
  | _, _ => xs

private def constrain {g : Graph} (xs : List (Block g)) (limit : Nat) : List (Block g) :=
  (List.range (xs.length - limit)).foldl (fun bs _ =>
    let pairs := (bs.zip (bs.drop 1)).zipIdx
    match best (fun ((a,b),_) => a.rows*b.rows) pairs with
    | none => bs
    | some (_,i) => mergeAt bs i) xs

private def greedyExact {g : Graph} (xs : List (Block g)) : Option (Block g) :=
  (constrain xs 1).head?

/-- Greedily merge any pair of remaining blocks with minimum estimated product,
    starting from inputs sorted ascending by row count and placing the smaller block
    on the right (build side). -/
private def greedyPerm {g : Graph} (xs : List (Block g)) : Option (Block g) :=
  let sorted := xs.mergeSort fun a b => decide (a.rows ≤ b.rows)
  let rec go : Nat → List (Block g) → Option (Block g)
    | _, [] => none
    | _, [b] => some b
    | 0, b :: _ => some b
    | fuel + 1, bs =>
      let pairs := (List.range bs.length).flatMap fun i =>
        (List.range bs.length).filterMap fun j =>
          if i < j then
            match bs[i]?, bs[j]? with
            | some a, some b => some (i, j, a.rows * b.rows, combineSmallerRight a b)
            | _, _ => none
          else none
      match best (fun (_, _, prod, _) => prod) pairs with
      | none => bs.head?
      | some (bi, bj, _, merged) =>
        let rest := bs.zipIdx.filterMap fun (b, idx) =>
          if idx == bi || idx == bj then none else some b
        go fuel (merged :: rest)
  go sorted.length sorted

/-- Chromosome entries select adjacent merges, so any offspring preserves
    leaf order. Use repeatable seeds to keep the optimizer deterministic. -/
private def breed {g : Graph} (xs : List (Block g)) : Option (Block g) := Id.run do
  let signature := xs.map fun b => (b.ids, b.rows)
  let gene (generation k i : Nat) := (hash (signature, generation, k, i)).toNat
  let decode (genes : List Nat) :=
    (genes.foldl (fun bs j => mergeAt bs (j % (bs.length-1))) xs).head?
  let score (genes : List Nat) := ((decode genes).map Block.volume).getD 0
  let positions := List.range (xs.length - 1)
  let mut pool := (List.range 8).map fun k => positions.map (gene 0 k)
  for generation in [1:4] do
    let ranked := pool.mergeSort (fun a b => decide (score a ≤ score b))
    let x := ranked[0]?.getD []
    let y := ranked[1]?.getD []
    pool := [x,y] ++ (List.range 6).map fun k =>
      let cut := gene generation k 0 % positions.length
      let mutation := gene generation k 1 % positions.length
      (x.take cut ++ y.drop cut).set mutation (gene generation k 2)
  return (best score pool).bind decode

private abbrev Edge := Pred × Nat

private def collectStar (g : Graph) : Nat → Nat → Nat × List Edge
  | 0, i => (i, [])
  | fuel+1, i => match prior g i with
    | .join .semi p a b =>
      let (fact, edges) := collectStar g fuel a
      (fact, (p,b)::edges)
    | _ => (i, [])

private def semi (db : DB) (g : Graph) (edge : Edge) (t : Table) :=
  joinRows .semi edge.1 t (read (tables db g) edge.2)

private theorem collectStar_sound (db : DB) (g : Graph) (fuel i : Nat) :
    (collectStar g fuel i).2.foldr (semi db g)
      (read (tables db g) (collectStar g fuel i).1) = read (tables db g) i := by
  induction fuel generalizing i with
  | zero => rfl
  | succ fuel ih =>
    unfold collectStar
    split
    · next p a b hi =>
      dsimp only [List.foldr_cons]
      rw [ih a, ← prior_exec db g i, hi]
      rfl
    · rfl

private theorem semi_perm (db : DB) (g : Graph) (t : Table) {as bs : List Edge}
    (h : as.Perm bs) : as.foldr (semi db g) t = bs.foldr (semi db g) t := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.foldr_cons, ih]
  | swap a b _ => exact joinRows_semi_comm a.1 b.1 _ _ _
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

private def starDAG (fact : Nat) : List Edge → Replacement
  | [] => .bypass fact
  | (p,j) :: edges =>
    let tail := starDAG fact edges
    ⟨.join .semi p tail.output (j + tail.nodes.length) :: tail.nodes, 0⟩

private theorem starDAG_sound (db : DB) (g : Graph) (fact : Nat) (edges : List Edge) :
    (starDAG fact edges).result db g = edges.foldr (semi db g) (read (tables db g) fact) := by
  induction edges with
  | nil => rfl
  | cons e es ih =>
    rw [List.foldr_cons, ← ih]
    simp only [starDAG, Replacement.result, List.cons_append, tables_cons, read_cons, Node.exec]
    rw [read_append]
    rfl

private def connects (width : Nat) : Edge → Bool
  | (.eq (.col x) (.col y), _) => decide (x < width) != decide (y < width)
  | _ => false

private def orderStar (rows : Graph → List (Option Nat)) (g : Graph) (fact : Nat) (edges : List Edge) : List Edge :=
  let widths := tabulate rowWidthProperty.derive g
  let estimates := rows g
  let estimate := fun e : Edge => estimates[e.2]?.join
  if edges.length ≥ 3 && (read widths fact).any (fun w => edges.all (connects w)) &&
      edges.all (fun e => (estimate e).isSome) then
    edges.mergeSort (fun x y => decide ((estimate y).getD 0 ≤ (estimate x).getD 0))
  else edges

private def star (rows : Graph → List (Option Nat)) : Expansion where
  apply g n := match n with
    | .join .semi p i j =>
      let (fact, tail) := collectStar g 7 i
      let edges := (p,j) :: tail
      let order := orderStar rows g fact edges
      if order = edges then .keep n else starDAG fact order
    | _ => .keep n
  sound db g n := by
    split
    · next p i j =>
      dsimp only
      split
      · rfl
      · next hn =>
        rw [starDAG_sound]
        simp only [orderStar] at hn ⊢
        split at hn
        · next h =>
          rw [if_pos h, semi_perm db g _ (List.mergeSort_perm _ _), List.foldr_cons,
            collectStar_sound]
          rfl
        · contradiction
    · rfl

private theorem substituteKey (l r : Table) (x y z width : Nat)
    (hw : ∀ a ∈ l, List.length a = width)
    (hx : x < width) (hy : y < width)
    (he : ∀ a ∈ l, Row.atCol a x = Row.atCol a y) :
    joinRows .inner (.eq (.col x) (.col z)) l r = joinRows .inner (.eq (.col y) (.col z)) l r := by
  unfold joinRows
  apply List.filter_congr
  intro row h
  obtain ⟨a, ha, hb⟩ := List.mem_flatMap.mp h
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp hb
  have hk : Row.atCol (a ++ b) x = Row.atCol (a ++ b) y := by
    simpa only [Row.atCol, List.getElem?_append_left (show x < a.length by rw [hw a ha]; exact hx),
      List.getElem?_append_left (show y < a.length by rw [hw a ha]; exact hy)] using he a ha
  simp only [test, Pred.eval, Expr.eval, hk]

private def companionFacts := rowWidthProperty.prod eqClassProperty

private def companion : Expansion where
  apply g n := match n with
    | .join .inner (.eq (.col y) (.col z)) i j =>
      match prior g i, read (tabulate companionFacts.derive g) i with
      | .join .inner .., (some width, classes) =>
        if y < width ∧ width ≤ z then
          match (List.range y).find? (fun x => classes.equiv x y) with
          | some x => .keep (.join .inner (.eq (.col x) (.col z)) i j)
          | none => .keep n
        else .keep n
      | _, _ => .keep n
    | _ => .keep n
  sound db g n := by
    split
    · next y z i j =>
      split
      · next width classes _ hi =>
        split
        · next h =>
          split
          · next x hf =>
            have facts := companionFacts.correct db ⟨trivial, trivial⟩ g i
            rw [hi] at facts
            have hx : x < y := List.mem_range.mp (List.mem_of_find?_eq_some hf)
            have hxy := List.find?_some hf
            exact substituteKey _ _ x y z width (facts.1 width rfl) (hx.trans h.1) h.1
              (EqClasses.equiv_sound facts.2 hxy)
          · rfl
        · rfl
      · rfl
    · rfl

private def cartesian (rows : Graph → List (Option Nat)) (id : String) (priority : Nat)
    (pick : ∀ g, List (Block g) → Option (Block g)) : Rule :=
  .ofBagExpansion ⟨id, "join-order", [.explore], priority,
    fun | .join .inner (.const true) .. => true | _ => false⟩ (orderRule rows pick)

/-- Emit both the projection-free exact-order candidate and the row-count-permuted
    (smaller build side on the right) candidate under the same `RuleDescriptor`.
    The optimizer selects whichever has lower priced cost. -/
private def cartesianWithPerm (rows : Graph → List (Option Nat)) (id : String) (priority : Nat)
    (pickExact pickPerm : ∀ g, List (Block g) → Option (Block g)) : Rule :=
  let d : RuleDescriptor := ⟨id, "join-order", [.explore], priority,
    fun | .join .inner (.const true) .. => true | _ => false⟩
  let rExact := Rule.ofBagExpansion d (orderRule rows pickExact)
  let rPerm := Rule.ofBagExpansion d (orderRule rows pickPerm)
  { toRuleDescriptor := d
    generate p := rExact.generate p ++ rPerm.generate p }

def strategiesWith (rows : Graph → List (Option Nat)) : List Rule :=
  [cartesianWithPerm rows "order.dp" 32 (fun _ => dpExact) (fun _ => dpPerm),
   cartesianWithPerm rows "order.greedy" 33 (fun _ => greedyExact) (fun _ => greedyPerm),
   cartesian rows "order.genetic" 34 (fun _ xs => if xs.length ≥ 5 then breed xs else none),
   cartesianWithPerm rows "order.graph-simplify" 35
    (fun _ xs => if xs.length ≥ 5 then dpExact (constrain xs 4) else none)
    (fun _ xs => if xs.length ≥ 5 then dpPerm (constrain xs 4) else none),
   .ofExpansion ⟨"order.star-schema", "join-order", [.explore], 36,
     fun | .join .semi .. => true | _ => false⟩ (star rows),
   .ofExpansion ⟨"order.companion-sets", "join-order", [.explore], 29,
     fun | .join .inner (.eq (.col _) (.col _)) .. => true | _ => false⟩ companion]

def strategies := strategiesWith structuralRows

theorem strategiesWith_descriptors (rows : Graph → List (Option Nat)) :
    (strategiesWith rows).map Rule.toRuleDescriptor =
      strategies.map Rule.toRuleDescriptor := by
  simp only [strategies, strategiesWith, cartesian, cartesianWithPerm,
    Rule.ofExpansion, Rule.ofBagExpansion, List.map_cons, List.map_nil]

end JoinOrder

def orderStrategyRules : List Rule := JoinOrder.strategies

end SummonDB.DAG
