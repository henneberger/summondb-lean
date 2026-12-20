import SummonDB.Rules.Graph.Frontier
import SummonDB.Rules.Recursion.Laws
import SummonDB.Rules.Join.UniqueElim
import SummonDB.Rules.Join.Existence
import SummonDB.Metadata.Properties.Keys

namespace SummonDB.Rules.Graph.Sparse
open SummonDB.DAG Snapshot Frontier

/-! Sparse products preserve edge occurrence order, so the equalities below
apply to ordered bags even when a vertex has parallel or NULL incident edges. -/

private def connect := Pred.eq (.col 1) (.col 2)
private def endpoints : List Expr := [.col 0, .col 3]
private def product (a b : Table) :=
  (joinRows .inner connect a b).map (SummonDB.project endpoints)

private theorem emit (p : Pred) (es : List Expr) (a b : Table) :
    (joinRows .inner p a b).map (SummonDB.project es) =
      a.flatMap fun x => b.flatMap fun y =>
        if test p (x ++ y) then [SummonDB.project es (x ++ y)] else [] := by
  simp only [joinRows, List.filter_flatMap, List.map_flatMap]
  apply List.flatMap_congr
  intro x _
  induction b with
  | nil => rfl
  | cons y ys ih =>
    cases h : test p (x ++ y) <;> simp [List.filter_cons, h, ih]

private theorem rowPair (x : Row) (hx : x.length = 2) : ∃ a b, x = [a,b] := by
  cases x with
  | nil => cases hx
  | cons a xs =>
    have hl : xs.length = 1 := Nat.succ.inj hx
    obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp hl
    exact ⟨a,b,rfl⟩

private theorem fuse (a b : Table) (c d : Nat) (h : ∀ x ∈ a, x.length = 2) :
    (joinRows .inner (.eq (.col 1) (.col (2+c))) a b).map
      (SummonDB.project [.col 0, .col (2+d)]) =
    product a (b.map (SummonDB.project [.col c, .col d])) := by
  rw [product, emit, emit]
  apply List.flatMap_congr
  intro x hx
  obtain ⟨u,v,rfl⟩ := rowPair x (h x hx)
  rw [List.flatMap_map]
  apply List.flatMap_congr
  intro y _
  simp [connect, endpoints, SummonDB.project, test, Pred.eval, Expr.eval,
    Row.atCol, Nat.add_comm 2, Function.comp_def]

/-- Compose the right edge binding directly into a two-hop endpoint
projection. Intermediate anonymous edge rows need never be materialized. -/
def anonymous : Expansion where
  apply g n := match n with
    | .project [.col 0, .col 3] k =>
      match prior g k with
      | .join .inner (.eq (.col 1) (.col 2)) i j =>
        match prior g j with
        | .project [.col c, .col d] b =>
          if width g i = some 2 then
            ⟨[.project [.col 0, .col (2+d)] 0,
              .join .inner (.eq (.col 1) (.col (2+c))) i b], 0⟩
          else .keep n
        | _ => .keep n
      | _ => .keep n
    | _ => .keep n
  sound := by
    intro db g n
    split
    · next k =>
      split
      · next i j hk =>
        split
        · next c d b hj =>
          split
          · next h =>
            simp only [Replacement.result, List.cons_append, List.nil_append,
              tables_cons, read_cons, Node.exec]
            rw [← prior_exec db g k, hk, Node.exec, ← prior_exec db g j, hj, Node.exec]
            exact fuse _ (read (tables db g) b) c d (rowWidthProperty.correct db trivial g i 2 h)
          · rfl
        · rfl
      · rfl
    · rfl

private def link (x y : Row) : Table :=
  if ((x.atCol 1).sqlEq (y.atCol 0)).accept then [[x.atCol 0, y.atCol 1]] else []

private theorem matrix (a b : Table) (ha : ∀ x ∈ a, x.length = 2) :
    product a b = a.flatMap fun x => b.flatMap (link x) := by
  rw [product, emit]
  apply List.flatMap_congr
  intro x hx
  obtain ⟨u,v,rfl⟩ := rowPair x (ha x hx)
  rfl

private theorem productWidth (a b : Table) : ∀ x ∈ product a b, x.length = 2 := by
  intro x hx
  obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
  rfl

private theorem productAssoc (a b c : Table)
    (ha : ∀ x ∈ a, x.length = 2) (hb : ∀ x ∈ b, x.length = 2) :
    product a (product b c) = product (product a b) c := by
  rw [matrix a _ ha, matrix b c hb, matrix _ c (productWidth _ _), matrix a b ha,
    List.flatMap_assoc]
  apply List.flatMap_congr
  intro x _
  simp only [List.flatMap_assoc]
  apply List.flatMap_congr
  intro y _
  by_cases h : ((x.atCol 1).sqlEq (y.atCol 0)).accept = true
  · have hxy : link x y = [[x.atCol 0, y.atCol 1]] := if_pos h
    rw [hxy, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    apply List.flatMap_congr
    intro z _
    change (if ((y.atCol 1).sqlEq (z.atCol 0)).accept then
      [[y.atCol 0, z.atCol 1]] else []).flatMap (link x) =
      if ((y.atCol 1).sqlEq (z.atCol 0)).accept then [[x.atCol 0, z.atCol 1]] else []
    split
    · rw [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      exact if_pos h
    · rfl
  · have hn : link x y = [] := if_neg h
    rw [hn, List.flatMap_nil]
    induction c with
    | nil => rfl
    | cons z zs ih =>
      rw [List.flatMap_cons, ih, List.append_nil]
      unfold link
      split
      · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
        exact if_neg h
      · rfl

/-- Prefer the right-associated product for a bounded end relation or
an open left scan. The estimate plays no role in the associativity law. -/
private def smaller (g : Graph) (a c : Nat) : Bool :=
  let cache := tabulate cardProperty.derive g
  match (read cache a).upper, (read cache c).upper with
  | some x, some z => z < x
  | _, none => false
  | none, some _ => true

def reassociate : Expansion where
  apply g n := match n with
    | .project [.col 0, .col 3] k =>
      match prior g k with
      | .join .inner (.eq (.col 1) (.col 2)) l c =>
        match prior g l with
        | .project [.col 0, .col 3] m =>
          match prior g m with
          | .join .inner (.eq (.col 1) (.col 2)) a b =>
            if width g a = some 2 ∧ width g b = some 2 ∧ smaller g a c then
              ⟨[.project endpoints 0, .join .inner connect (a+2) 0,
                .project endpoints 0, .join .inner connect b c], 0⟩
            else .keep n
          | _ => .keep n
        | _ => .keep n
      | _ => .keep n
    | _ => .keep n
  sound := by
    intro db g n
    split
    · next k =>
      split
      · next l c hk =>
        split
        · next m hl =>
          split
          · next a b hm =>
            split
            · next h =>
              simp only [Replacement.result, List.cons_append, List.nil_append, tables_cons,
                read_cons, Node.exec]
              rw [← prior_exec db g k, hk, Node.exec, ← prior_exec db g l, hl, Node.exec,
                ← prior_exec db g m, hm, Node.exec]
              exact productAssoc _ _ (read (tables db g) c)
                (rowWidthProperty.correct db trivial g a 2 h.1)
                (rowWidthProperty.correct db trivial g b 2 h.2.1)
            · rfl
          · rfl
        · rfl
      · rfl
    · rfl

/-- Expose the invariant base product for sharing separately from a
left-sided delta product. Appending the results preserves encounter order. -/
def deltaProduct : Expansion where
  apply g n := match n with
    | .project [.col 0, .col 3] k =>
      match prior g k with
      | .join .inner (.eq (.col 1) (.col 2)) l r =>
        match prior g l with
        | .union true a b =>
          ⟨[.union true 0 2, .project endpoints 0, .join .inner connect (a+2) (r+2),
            .project endpoints 0, .join .inner connect b r], 0⟩
        | _ => .keep n
      | _ => .keep n
    | _ => .keep n
  sound := by
    intro db g n
    split
    · next k =>
      split
      · next l r hk =>
        split
        · next a b hl =>
          simp only [Replacement.result, List.cons_append, List.nil_append, tables_cons,
            read_cons, Node.exec]
          rw [← prior_exec db g k, hk, Node.exec, ← prior_exec db g l, hl, Node.exec]
          simp [DAG.read, setRows, joinRows, List.flatMap_append, endpoints, connect]
        · rfl
      · rfl
    · rfl

/-- Only the presence of a closing edge matters for a triadic selection. A
single distinct closing relation serves all wedges, including anti-probes,
because an existence join never observes right-side multiplicity. The node
always applies to the complete wedge closure and preserves the candidate rows
produced by the two-hop path unchanged. -/
def triangle : Expansion where
  apply g n := match n with
    | .join kind p wedge close =>
      match prior g wedge with
      | .join .inner (.eq (.col 1) (.col 2)) _ _ =>
        if kind = .semi ∨ kind = .anti then
          ⟨[.join kind p (wedge+1) 0, .union false close close], 0⟩
        else .keep n
      | _ => .keep n
    | _ => .keep n
  sound := by
    intro db g n
    split
    · next kind p wedge close =>
      split
      · next hk =>
        split
        · next hkind =>
          simp only [Replacement.result, List.cons_append, List.nil_append,
            tables_cons, read_cons, Node.exec, setRows, DAG.read, List.getD_cons_zero,
            Bool.false_eq_true, ↓reduceIte]
          rw [eraseDups_append_self]
          exact (existence_drop_distinct kind hkind p _ _).symm
        · rfl
      · rfl
    · rfl

/-- Store a symmetric edge snapshot in one orientation. The reversal
certificate concerns only edge layout, independently of the traversal. -/
def undirected : Expansion where
  apply g n := match n with
    | .repeatUnion s i j =>
      match prior g j with
      | .values schema edges =>
        let base := edges.take (edges.length / 2)
        if edges.length ≥ 2 ∧ edges = base ++ base.map (SummonDB.project [.col 1, .col 0]) then
          ⟨[.repeatUnion s (i+3) 0, .union true 1 0,
            .project [.col 1, .col 0] 0, .values schema base], 0⟩
        else .keep n
      | _ => .keep n
    | _ => .keep n
  sound := by
    intro db g n
    split
    · next s i j =>
      split
      · next schema edges hj =>
        dsimp only
        split
        · next h =>
          simp only [Replacement.result, List.cons_append, List.nil_append,
            tables_cons, read_cons, Node.exec]
          rw [← prior_exec db g j, hj, Node.exec]
          exact congrArg (s.run (read (tables db g) i)) h.2.symm
        · rfl
      · rfl
    · rfl

/-- Independent typed relationship partitions can be scanned with a single
tag test each. Opposite-tag exclusion is a certified property of the source. -/
def splitTrail : Expansion where
  apply g n := match n with
    | .repeatUnion s i j =>
      match prior g j with
      | .filter (.or p q) k =>
        match prior g k with
        | .union true l r =>
          if excludes g l q ∧ excludes g r p then
            ⟨[.repeatUnion s (i+3) 0, .union true 0 1, .filter p (l+1), .filter q r], 0⟩
          else .keep n
        | _ => .keep n
      | _ => .keep n
    | _ => .keep n
  sound := by
    intro db g n
    split
    · next s i j =>
      split
      · next p q k hj =>
        split
        · next l r hk =>
          split
          · next h =>
            simp only [Replacement.result, List.cons_append, List.nil_append, tables_cons,
              read_cons, Node.exec]
            rw [← prior_exec db g j, hj, Node.exec, ← prior_exec db g k, hk, Node.exec]
            exact congrArg (s.run (read (tables db g) i)) (splitHits db g l r p q h.1 h.2)
          · rfl
        · rfl
      · rfl
    · rfl

private theorem knownValue (x : Row) (k : Nat) (v : Cell)
    (h : test (.eq (.col k) (.lit v)) x) : x.atCol k = v ∧ v ≠ .null := by
  simp only [test, Pred.eval, Expr.eval, Cell.sqlEq] at h
  split at h
  · cases h
  · next hn =>
    exact ⟨of_decide_eq_true h, fun he => hn (.inr he)⟩

private theorem disjoint (l r : Table) (p : Pred) (a b w : Nat) (v z : Cell)
    (ha : a < w) (hne : v ≠ z) (hw : ∀ x ∈ l, x.length = w)
    (hl : ∀ x ∈ l, test (.eq (.col a) (.lit v)) x)
    (hr : ∀ y ∈ r, test (.eq (.col b) (.lit z)) y) :
    joinRows .inner p l r =
      joinRows .inner (.and p (.neg (.eq (.col a) (.col (w+b))))) l r := by
  apply List.filter_congr
  intro t ht
  obtain ⟨x,hx,ht⟩ := List.mem_flatMap.mp ht
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ht
  have len := hw x hx
  obtain ⟨hv,hv'⟩ := knownValue x a v (hl x hx)
  obtain ⟨hz,hz'⟩ := knownValue y b z (hr y hy)
  have h1 : Row.atCol (x ++ y) a = v := by
    simpa [Row.atCol, List.getElem?_append_left (show a < x.length by omega)] using hv
  have h2 : Row.atCol (x ++ y) (w+b) = z := by
    simpa [Row.atCol, List.getElem?_append_right (show x.length ≤ w+b by omega), len] using hz
  rw [test_and]
  simp [test, Pred.eval, Expr.eval, h1, h2, hv', hz', hne, Cell.sqlEq, Truth.accept, Truth.neg]

/-- Input predicates pin the relationship identities to different non-NULL
constants. Eliminate the cross-pattern uniqueness check, keeping the join. -/
def uniqueRel : Expansion where
  apply g n := match n with
    | .join .inner (.and p (.neg (.eq (.col a) (.col b)))) i j =>
      match width g i, read (tabulate rowPredProperty.derive g) i,
          read (tabulate rowPredProperty.derive g) j with
      | some w, some (.eq (.col c) (.lit v)), some (.eq (.col d) (.lit z)) =>
        if a = c ∧ b = w+d ∧ a < w ∧ v ≠ z then .keep (.join .inner p i j)
        else .keep n
      | _, _, _ => .keep n
    | _ => .keep n
  sound := by
    intro db g n
    split
    · next p a b i j =>
      split
      · next w c v d z hw hi hj =>
        split
        · next h =>
          obtain ⟨rfl,rfl,ha,hn⟩ := h
          exact disjoint _ _ p _ d w v z ha hn
            (rowWidthProperty.correct db trivial g i w hw)
            (rowPredProperty.correct db trivial g i _ hi)
            (rowPredProperty.correct db trivial g j _ hj)
        · rfl
      · rfl
    · rfl

private def edgeKeys (g : Graph) (i : Nat) :=
  read (tabulate (keysProperty .none).derive g) i

/-- A key on the edge relation certifies an at-most-one match per bound
pair. Prefer existence probes when the bound-pair estimate is smaller. -/
def chooseInto : Expansion where
  apply g n := match n with
    | .project [.col 0, .col 1] k =>
      match prior g k with
      | .join .inner p i j =>
        if width g i = some 2 ∧ joinMatchBound (width g i) p (edgeKeys g j) = .atMostOne ∧
            smaller g j i then
          ⟨[.project [.col 0, .col 1] 0, .join .semi p i j], 0⟩
        else .keep n
      | _ => .keep n
    | _ => .keep n
  sound := by
    intro db g n
    split
    · next k =>
      split
      · next p i j hk =>
        split
        · next h =>
          simp only [Replacement.result, List.cons_append, List.nil_append, tables_cons,
            read_cons, Node.exec]
          rw [← prior_exec db g k, hk, Node.exec]
          have hu : UniqueKeyMatch p (read (tables db g) i) (read (tables db g) j) :=
            joinMatchBound_sound (wl? := width g i) (rightKeys := edgeKeys g j) (fetch := none)
              (p := p) (l := read (tables db g) i) (r := read (tables db g) j)
              (rowWidthProperty.correct db trivial g i)
              ((keysProperty .none).correct db (TableConstraints.holds_none db) g j) h.2.1
          exact (project_innerJoin_eq_semi_of_unique p _ _ [.col 0, .col 1] 2
            (rowWidthProperty.correct db trivial g i 2 h.1) (by decide) hu).symm
        · rfl
      · rfl
    · rfl

/-- Distinct UNWIND may deduplicate entire collections before expanding
them. The outer DISTINCT still handles overlap between different arrays. -/
def distinctCollection : Expansion where
  apply g n := match n with
    | .union false i j =>
      match prior g i with
      | .filter (.neg (.isNull (.col 0))) k =>
        match prior g k with
        | .uncollect c false a =>
          if i = j then
            ⟨[.union false 0 0, .filter (.neg (.isNull (.col 0))) 0,
              .uncollect c false 0, .union false a a], 0⟩
          else .keep n
        | _ => .keep n
      | _ => .keep n
    | _ => .keep n
  sound := by
    intro db g n
    split
    · next i j =>
      split
      · next k hi =>
        split
        · next c a hk =>
          split
          · next h =>
            subst j
            simp only [Replacement.result, List.cons_append, List.nil_append, tables_cons,
              read_cons, Node.exec]
            rw [← prior_exec db g i, hi, Node.exec, ← prior_exec db g k, hk, Node.exec]
            simp only [DAG.read, List.getElem?_cons_zero, Option.getD_some, setRows,
              Bool.false_eq_true, ↓reduceIte, eraseDups_append_self, List.filter_flatMap,
              SummonDB.Rules.Recursion.eraseDups_flatMap_eraseDups]
          · rfl
        · rfl
      · rfl
    · rfl

private theorem depthOrder (t : Table) (h : t.Pairwise (depthBefore 1)) :
    orderRows [{col := 1}] t = t := by
  change t.mergeSort (fun a b => compareRows a b [{col := 1}] != .gt) = t
  apply List.mergeSort_of_sorted
  apply h.imp
  intro a b hab
  obtain ⟨u,v,hu,hv,hl⟩ := hab
  rcases lt_or_eq_of_le hl with hlt | rfl
  · simp [compareRows, SortKey.compareRows, hu, hv, Cell.num, Cell.null,
      Cell.compare?, hlt, ne_of_lt hlt]
  · simp [compareRows, SortKey.compareRows, hu, hv]

/-- Remove a sort on the breadth-first depth while preserving LIMIT,
offsets and the original order within each layer. -/
def ordered : Expansion where
  apply g n := match n with
    | .sort keys off fetch k =>
      match prior g k with
      | .repeatUnion s i j =>
        if keys = [{col := 1}] ∧ s.project = depthStep ∧ zeroDepth g i then
          .keep (.sort [] off fetch k)
        else .keep n
      | _ => .keep n
    | _ => .keep n
  sound := by
    intro db g n
    split
    · next keys off fetch k =>
      split
      · next s i j hk =>
        split
        · next h =>
          obtain ⟨rfl,hp,hz⟩ := h
          simp only [Replacement.result, Replacement.keep, List.cons_append, List.nil_append,
            tables_cons, Node.exec]
          rw [← prior_exec db g k, hk, Node.exec, depthOrder _ (layers s _ _ hp
            (zeroDepth_sound db g i hz))]
          rfl
        · rfl
      · rfl
    · rfl

/-- On a fixed-length path, cap the path producer before projecting its
length. The remaining scalar MIN handles the empty path relation. -/
def shortestFixed : Expansion where
  apply g n := match n with
    | .aggregate spec i =>
      match prior g i with
      | .project [.lit (.scalar (.num q))] k =>
        match prior g k with
        | .join .inner .. =>
          if spec = minCol 0 then
            ⟨[.aggregate spec 0, .project [.lit (.scalar (.num q))] 0,
              .sort [] 0 (some 1) k], 0⟩
          else .keep n
        | _ => .keep n
      | _ => .keep n
    | _ => .keep n
  sound := by
    intro db g n
    split
    · next spec i =>
      split
      · next q k hi =>
        split
        · split
          · next h =>
            subst spec
            simp only [Replacement.result, List.cons_append, List.nil_append, tables_cons,
              read_cons, Node.exec]
            rw [← prior_exec db g i, hi, Node.exec]
            let f := SummonDB.project [.lit (Cell.num q)]
            change (minCol 0).run (((read (tables db g) k).take 1).map f) =
              (minCol 0).run ((read (tables db g) k).map f)
            rw [List.map_take]
            apply firstMinimum
            apply List.pairwise_map.mpr
            exact List.pairwise_of_forall (fun _ _ => ⟨q,q,rfl,rfl,le_rfl⟩)
          · rfl
        · rfl
      · rfl
    · rfl

end SummonDB.Rules.Graph.Sparse
