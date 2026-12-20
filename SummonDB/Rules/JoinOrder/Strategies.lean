import SummonDB.Metadata.Properties.Equivalence
import SummonDB.Rewrite.Registry.Core
import SummonDB.Metadata.Cardinality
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

/-- A contiguous interval of a Cartesian component. The emitter references the
    existing DAG leaves, retaining shared producers and exact row sequence. -/
private structure Block (g : Graph) where
  ids : List Nat
  rows : Nat
  volume : Nat
  emit : Graph → Replacement
  exact : ∀ db pad, (emit pad).result db (pad ++ g) = product db g ids

private def singleton (g : Graph) (i rows : Nat) : Block g where
  ids := [i]
  rows := rows
  volume := 0
  emit pad := .bypass (i + pad.length)
  exact db pad := (read_append db pad g i).trans (product_single db g i).symm

private def combine {g : Graph} (a b : Block g) : Block g where
  ids := a.ids ++ b.ids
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

private def partitions (g : Graph) (ids : List Nat) : List (Block g) :=
  let bounds := cardBounds .none g
  ids.map fun i => singleton g i ((read bounds i).upper.getD 1)

private def emitChecked (g : Graph) (a b : Nat) (pick : List (Block g) → Option (Block g)) :
    Replacement :=
  let ids := leaves g 2 a ++ leaves g 2 b
  let orig := Replacement.keep (.join .inner (.const true) a b)
  if ids.length < 3 then orig else
    match pick (partitions g ids) with
    | some block => if block.ids = ids then block.emit [] else orig
    | none => orig

private def orderRule (pick : ∀ g, List (Block g) → Option (Block g)) : Expansion where
  apply g n := match n with
    | .join .inner (.const true) a b => emitChecked g a b (pick g)
    | _ => .keep n
  sound db g n := by
    split
    · next a b =>
      unfold emitChecked
      dsimp only
      split
      · rfl
      · split
        · next block _ =>
          split
          · next h =>
            have hb := block.exact db []
            rw [h, product_append, leaves_sound, leaves_sound] at hb
            exact hb
          · rfl
        · rfl
    · rfl

private def best {α : Type} (score : α → Nat) (xs : List α) : Option α :=
  match xs with
  | [] => none
  | a :: as => some (as.foldl (fun x y => if score y < score x then y else x) a)

/-- Split an interval only between adjacent inputs. Each entry is reused across
    longer intervals. This proposes a candidate by intermediate cardinality,
    and the optimizer prices it with the complete resource objective. -/
private def dp {g : Graph} (xs : List (Block g)) : Option (Block g) := Id.run do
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

private def greedy {g : Graph} (xs : List (Block g)) : Option (Block g) :=
  (constrain xs 1).head?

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

private def orderStar (g : Graph) (fact : Nat) (edges : List Edge) : List Edge :=
  let facts := tabulate (rowWidthProperty.prod (cardProperty .none)).derive g
  let estimate := fun e : Edge => (read facts e.2).2.upper
  if edges.length ≥ 3 && (read facts fact).1.any (fun w => edges.all (connects w)) &&
      edges.all (fun e => (estimate e).isSome) then
    edges.mergeSort (fun x y => decide ((estimate y).getD 0 ≤ (estimate x).getD 0))
  else edges

private def star : Expansion where
  apply g n := match n with
    | .join .semi p i j =>
      let (fact, tail) := collectStar g 7 i
      let edges := (p,j) :: tail
      let order := orderStar g fact edges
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

private def cartesian (id : String) (priority : Nat)
    (pick : ∀ g, List (Block g) → Option (Block g)) : Rule :=
  .ofExpansion ⟨id, "join-order", [.explore], priority,
    fun | .join .inner (.const true) .. => true | _ => false⟩ (orderRule pick)

def strategies : List Rule :=
  [cartesian "order.dp" 32 (fun _ => dp),
   cartesian "order.greedy" 33 (fun _ => greedy),
   cartesian "order.genetic" 34 (fun _ xs => if xs.length ≥ 5 then breed xs else none),
   cartesian "order.graph-simplify" 35 (fun _ xs =>
    if xs.length ≥ 5 then dp (constrain xs 4) else none),
   .ofExpansion ⟨"order.star-schema", "join-order", [.explore], 36,
     fun | .join .semi .. => true | _ => false⟩ star,
   .ofExpansion ⟨"order.companion-sets", "join-order", [.explore], 29,
     fun | .join .inner (.eq (.col _) (.col _)) .. => true | _ => false⟩ companion]

end JoinOrder

def orderStrategyRules : List Rule := JoinOrder.strategies

end SummonDB.DAG
