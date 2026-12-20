import SummonDB.Metadata.Constraints.Catalog
import SummonDB.Metadata.Width

namespace SummonDB.DAG

/-!
# Certified Non-Null Column Property

Derives column indices guaranteed to be non-null (`Row.atCol r c ≠ .null`) for every row
of a relational DAG node, supporting both unconditional derivations (`TableConstraints.none`)
and supplied constraints (`TableConstraints`).
-/

/-- A list of column indices certified non-null on every row of a table. -/
abbrev NonNullCols := List Nat

def NonNullCols.holds (cols : NonNullCols) (t : Table) : Prop :=
  ∀ c ∈ cols, NonNullOn t c

private def colOf : Expr → List Nat
  | .col c => [c]
  | _ => []

/-- Columns guaranteed non-null whenever predicate `p` evaluates to `true`. -/
def predNonNull : Pred → List Nat
  | .neg (.isNull (.col c)) => [c]
  | .eq a b | .gt a b => (colOf a ++ colOf b).eraseDups
  | .and p q => (predNonNull p ++ predNonNull q).eraseDups
  | _ => []

/-- Whether expression `e` is guaranteed to evaluate to a non-null cell given non-null input columns. -/
def exprNonNull (nn : NonNullCols) : Expr → Bool
  | .lit v => v != .null
  | .col c => nn.contains c
  | _ => false

/-- Project non-null columns through a projection list `es`. -/
def projectNonNull (nn : NonNullCols) (es : List Expr) : NonNullCols :=
  es.zipIdx.filterMap fun (e, i) => if exprNonNull nn e then some i else none

private def valuesNonNull (s : Schema) : Table → NonNullCols
  | [] => List.range s.length
  | r :: rs =>
    (List.range r.length).filter fun c =>
      Row.atCol r c != .null && rs.all fun row => Row.atCol row c != .null

private def aggCallNonNull (call : AggCall) : Bool :=
  match call.fn with
  | .count | .countExpr _ => true
  | _ => false

private def windowFnNonNull : WindowFn → Bool
  | .rowNumber | .rank | .denseRank => true
  | .aggregate call _ => aggCallNonNull call
  | _ => false

/-- Single-node non-null transfer, optionally consuming certified input row widths. -/
def nonNullStep (cs : TableConstraints) (getW : Nat → Option Nat) (getN : Nat → NonNullCols) :
    Node → NonNullCols
  | .scan name => cs.nonNull name
  | .values s rows => valuesNonNull s rows
  | .tableFunctionScan _ => [0]
  | .filter p i => (getN i ++ predNonNull p).eraseDups
  | .project es i => projectNonNull (getN i) es
  | .calc p es i => projectNonNull ((getN i ++ predNonNull p).eraseDups) es
  | .sort _ _ _ i | .exchange _ i | .sortExchange _ _ i
  | .tableSpool i | .snapshot _ _ _ i | .intersect _ i _ | .minus _ i _ => getN i
  | .union _ i j => (getN i).filter (fun c => (getN j).contains c)
  | .join k p i j | .correlate k p _ i j => match k with
    | .semi | .anti => getN i
    | .left _ => getN i
    | .inner =>
      let rightShifted := match getW i with
        | some wl => (getN j).map (· + wl)
        | none => []
      (getN i ++ rightShifted ++ predNonNull p).eraseDups
    | .right lw => match getW i with
      | some wl => if wl == lw then (getN j).map (· + lw) else []
      | none => []
    | .full _ _ => []
  | .aggregate spec i =>
    let keyNN := match spec.sets with
      | none => projectNonNull (getN i) spec.keys
      | some _ => []
    let callNN := spec.calls.zipIdx.filterMap fun (call, idx) =>
      if aggCallNonNull call then some (spec.keys.length + idx) else none
    (keyNN ++ callNN).eraseDups
  | .window spec i =>
    let fnNN := match getW i with
      | some w => spec.functions.zipIdx.filterMap fun (fn, idx) =>
          if windowFnNonNull fn then some (w + idx) else none
      | none => []
    (getN i ++ fnNN).eraseDups
  | _ => []

/-! ## Soundness Proofs -/

private theorem cell_compare?_ne_null_left {x y : Cell} {o : Ordering}
    (h : x.compare? y = some o) : x ≠ .null := by
  intro hx; subst hx; cases y <;> simp [Cell.compare?, Cell.null] at h

private theorem cell_compare?_ne_null_right {x y : Cell} {o : Ordering}
    (h : x.compare? y = some o) : y ≠ .null := by
  intro hy; subst hy; cases x with
  | scalar a => cases a <;> simp [Cell.compare?, Cell.null] at h
  | _ => simp [Cell.compare?, Cell.null] at h

private theorem eval_eq_some_true_of_test {p : Pred} {r : Row} (h : test p r = true) :
    p.eval r = some true := by
  cases hp : p.eval r with
  | none => simp [test, Truth.accept, hp] at h
  | some b => cases b <;> simp [test, Truth.accept, hp] at h; rfl

theorem predNonNull_sound (p : Pred) {r : Row} (hp : test p r = true) :
    ∀ c ∈ predNonNull p, Row.atCol r c ≠ .null := by
  induction p with
  | const _ | unknown | isNull _ | notDistinct _ _ | or _ _ =>
    intro c hc; simp [predNonNull] at hc
  | neg q =>
    cases q with
    | isNull e =>
      cases e with
      | col c =>
        intro d hd
        simp only [predNonNull, List.mem_singleton] at hd; subst hd
        have he := (Pred.neg_spec r _).mp (eval_eq_some_true_of_test hp)
        simp only [Pred.eval, Expr.eval, Option.some.injEq, decide_eq_false_iff_not] at he
        exact he
      | _ => intro c hc; simp [predNonNull] at hc
    | _ => intro c hc; simp [predNonNull] at hc
  | eq a b =>
    have ⟨hne, heq⟩ := (Pred.eq_spec r a b).mp (eval_eq_some_true_of_test hp)
    intro c hc
    rcases List.mem_append.mp (SetEq.mem_eraseDups.mp hc) with ha | hb
    · cases a <;> simp [colOf] at ha; subst ha; exact hne
    · cases b <;> simp [colOf] at hb; subst hb; change Expr.eval r (.col c) ≠ .null; rw [← heq]; exact hne
  | gt a b =>
    have hgt := (Pred.gt_spec r a b).mp (eval_eq_some_true_of_test hp)
    intro c hc
    rcases List.mem_append.mp (SetEq.mem_eraseDups.mp hc) with ha | hb
    · cases a <;> simp [colOf] at ha; subst ha; exact cell_compare?_ne_null_left hgt
    · cases b <;> simp [colOf] at hb; subst hb; exact cell_compare?_ne_null_right hgt
  | and a b iha ihb =>
    simp only [test_and, Bool.and_eq_true] at hp
    intro c hc
    have hmem := SetEq.mem_eraseDups.mp hc
    rcases List.mem_append.mp hmem with ha | hb
    · exact iha hp.1 c ha
    · exact ihb hp.2 c hb

theorem exprNonNull_sound {nn : NonNullCols} {r : Row}
    (hnn : ∀ c ∈ nn, Row.atCol r c ≠ .null) {e : Expr} (he : exprNonNull nn e = true) :
    e.eval r ≠ .null := by
  cases e with
  | lit v => simpa [exprNonNull, Expr.eval, bne_iff_ne] using he
  | col c =>
    simp only [exprNonNull, List.contains_iff_mem] at he
    exact hnn c he
  | _ => simp [exprNonNull] at he

theorem projectNonNull_sound {nn : NonNullCols} {es : List Expr} {r : Row}
    (hnn : ∀ c ∈ nn, Row.atCol r c ≠ .null) :
    ∀ c ∈ projectNonNull nn es, Row.atCol (SummonDB.project es r) c ≠ .null := by
  intro c hc
  simp only [projectNonNull, List.mem_filterMap] at hc
  rcases hc with ⟨⟨e, idx⟩, hmem, hsome⟩
  split at hsome
  · rename_i he
    simp only [Option.some.injEq] at hsome; subst hsome
    have hget : es[idx]? = some e := by simpa using (mem_zipIdx_getElem es 0 hmem).2
    have hat : Row.atCol (SummonDB.project es r) idx = e.eval r := by
      simp [Row.atCol, SummonDB.project, List.getElem?_map, hget]
    rw [hat]
    exact exprNonNull_sound hnn he
  · cases hsome

private theorem atCol_append_left {x y : Row} {c : Nat} (h : c < x.length) :
    Row.atCol (x ++ y) c = Row.atCol x c := by
  simp [Row.atCol, List.getElem?_append_left h]

private theorem atCol_append_right {x y : Row} {c : Nat} :
    Row.atCol (x ++ y) (x.length + c) = Row.atCol y c := by
  have hge : x.length ≤ x.length + c := Nat.le_add_right _ _
  simp [Row.atCol, List.getElem?_append_right hge, Nat.add_sub_cancel_left]

private theorem aggCallNonNull_sound {call : AggCall} (h : aggCallNonNull call = true) (t : Table) :
    call.run t ≠ .null := by
  cases hfn : call.fn <;> simp [aggCallNonNull, hfn] at h
  all_goals simp [AggCall.run, Aggregate.eval, hfn, Cell.num, Cell.null]

private theorem windowFnNonNull_sound {fn : WindowFn} (h : windowFnNonNull fn = true)
    (keys : List SortKey) (rows : Table) (r : Row) (i : Nat) :
    fn.run keys rows r i ≠ .null := by
  cases fn with
  | rowNumber | rank | denseRank => simp [WindowFn.run, Cell.num, Cell.null]
  | aggregate call frame =>
    simp only [windowFnNonNull] at h
    exact aggCallNonNull_sound h _
  | _ => simp [windowFnNonNull] at h

theorem nonNullStep_sound (cs : TableConstraints) (db : DB) (hcs : cs.holds db)
    (getW : Nat → Option Nat) (getN : Nat → NonNullCols) (getT : Nat → Table)
    (hW : ∀ i w, getW i = some w → ∀ r ∈ getT i, r.length = w)
    (hN : ∀ i, (getN i).holds (getT i))
    (n : Node) :
    (nonNullStep cs getW getN n).holds (n.exec db getT) := by
  have hlimit_sub : ∀ (fetch : Option Nat) (xs : Table) (y : Row),
      y ∈ limitRows fetch xs → y ∈ xs := by
    intro fetch xs y hy
    cases fetch with
    | none => exact hy
    | some _ => exact List.mem_of_mem_take hy
  cases n with
  | scan name =>
    intro c hc
    exact hcs.2.1 name c hc
  | values s rows =>
    cases rows with
    | nil => intro c _ r hr; nomatch hr
    | cons hd tl =>
      intro c hc r hr
      simp only [nonNullStep, valuesNonNull, List.mem_filter, Bool.and_eq_true, bne_iff_ne] at hc
      rcases List.mem_cons.mp hr with rfl | htl
      · exact hc.2.1
      · exact bne_iff_ne.mp (List.all_eq_true.mp hc.2.2 r htl)
  | tableFunctionScan fn =>
    cases fn with
    | search q t =>
      intro c hc r hr
      simp only [nonNullStep, List.mem_singleton] at hc; subst hc
      simp only [Node.exec, TableFunction.run, SearchQuery.asRows, TableFunction.size, List.mem_map] at hr
      rcases hr with ⟨_, _, rfl⟩
      simp [Row.atCol, Cell.num, Cell.null]
    | series start stop step =>
      intro c hc r hr
      simp only [nonNullStep, List.mem_singleton] at hc; subst hc
      simp only [Node.exec, TableFunction.run, List.mem_map] at hr
      rcases hr with ⟨_, _, rfl⟩
      simp [Row.atCol, Cell.num, Cell.null]
  | filter p i =>
    intro c hc r hr
    rcases List.mem_filter.mp hr with ⟨hmem, hp⟩
    have hmem' := SetEq.mem_eraseDups.mp hc
    rcases List.mem_append.mp hmem' with hn | hp'
    · exact hN i c hn r hmem
    · exact predNonNull_sound p hp c hp'
  | project es i =>
    intro c hc r hr
    rcases List.mem_map.mp hr with ⟨x, hx, rfl⟩
    exact projectNonNull_sound (fun d hd => hN i d hd x hx) c hc
  | «calc» p es i =>
    intro c hc r hr
    rcases List.mem_map.mp hr with ⟨x, hx, rfl⟩
    rcases List.mem_filter.mp hx with ⟨hmem, hp⟩
    refine projectNonNull_sound (fun d hd => ?_) c hc
    rcases List.mem_append.mp (SetEq.mem_eraseDups.mp hd) with hn | hp'
    · exact hN i d hn x hmem
    · exact predNonNull_sound p hp d hp'
  | sort keys offset fetch i =>
    intro c hc r hr
    have h1 : r ∈ (orderRows keys (getT i)).drop offset := hlimit_sub fetch _ r hr
    exact hN i c hc r ((orderRows_perm keys (getT i)).subset (List.mem_of_mem_drop h1))
  | exchange _ i | tableSpool i => exact hN i
  | sortExchange _ keys i =>
    intro c hc r hr
    exact hN i c hc r ((orderRows_perm keys (getT i)).subset hr)
  | snapshot _ _ _ i =>
    intro c hc r hr
    exact hN i c hc r (List.mem_filter.mp hr).1
  | intersect all i _ | minus all i _ =>
    intro c hc r hr
    have hm := matchBag_mem_left _ _ _ hr
    have hm' : r ∈ getT i := by cases all; exact SetEq.mem_eraseDups.mp hm; exact hm
    exact hN i c hc r hm'
  | union all i j =>
    intro c hc r hr
    simp only [nonNullStep, List.mem_filter, List.contains_iff_mem] at hc
    have hm : r ∈ getT i ++ getT j := by cases all; exact SetEq.mem_eraseDups.mp hr; exact hr
    rcases List.mem_append.mp hm with hi | hj
    · exact hN i c hc.1 r hi
    · exact hN j c hc.2 r hj
  | join k p i j | correlate k p _ i j =>
    all_goals
    cases k with
    | semi | anti =>
      intro c hc r hr
      exact hN i c hc r (List.mem_filter.mp hr).1
    | left rw =>
      intro c hc r hr
      simp only [Node.exec, joinRows, List.mem_flatMap] at hr
      rcases hr with ⟨x, hx, hxt⟩
      have hlt : c < x.length := (hN i c hc).lt_length hx
      unfold extend at hxt
      split at hxt
      · simp only [List.mem_singleton] at hxt; subst hxt
        rw [atCol_append_left hlt]; exact hN i c hc x hx
      · rcases List.mem_map.mp hxt with ⟨y, _, rfl⟩
        rw [atCol_append_left hlt]; exact hN i c hc x hx
    | inner =>
      intro c hc r hr
      have hxy : ∃ x ∈ getT i, ∃ y ∈ getT j, r = x ++ y ∧ test p (x ++ y) = true := by
        simp only [Node.exec, joinRows] at hr
        first
        | (simp only [List.mem_filter, List.mem_flatMap, List.mem_map] at hr
           rcases hr with ⟨⟨x, hx, y, hy, rfl⟩, hp⟩
           exact ⟨x, hx, y, hy, rfl, hp⟩)
        | (rename_i fetch
           cases fetch with
           | none =>
             simp only [List.mem_filter, List.mem_flatMap, List.mem_map] at hr
             rcases hr with ⟨⟨x, hx, y, hy, rfl⟩, hp⟩
             exact ⟨x, hx, y, hy, rfl, hp⟩
           | some _ =>
             simp only [List.mem_flatMap] at hr
             rcases hr with ⟨x, hx, hxt⟩
             rcases List.mem_map.mp hxt with ⟨y, hy, rfl⟩
             have hy' := List.mem_filter.mp (List.mem_of_mem_take hy)
             exact ⟨x, hx, y, hy'.1, rfl, hy'.2⟩)
      rcases hxy with ⟨x, hx, y, hy, rfl, hp⟩
      have hmem := SetEq.mem_eraseDups.mp hc
      rcases List.mem_append.mp hmem with hlr | hpred
      · rcases List.mem_append.mp hlr with hl | hr'
        · have hlt : c < x.length := (hN i c hl).lt_length hx
          rw [atCol_append_left hlt]
          exact hN i c hl x hx
        · cases hwi : getW i with
          | none => simp [hwi] at hr'
          | some wl =>
            simp only [hwi, List.mem_map] at hr'
            rcases hr' with ⟨d, hd, rfl⟩
            have hxlen : x.length = wl := hW i wl hwi x hx
            rw [Nat.add_comm, ← hxlen, atCol_append_right]
            exact hN j d hd y hy
      · exact predNonNull_sound p hp c hpred
    | right lw =>
      intro c hc r hr
      simp only [nonNullStep] at hc
      cases hwi : getW i with
      | none => simp [hwi] at hc
      | some wl =>
        simp only [hwi] at hc
        split at hc
        · rename_i heqw
          have hwl : wl = lw := eq_of_beq heqw; subst hwl
          rcases List.mem_map.mp hc with ⟨d, hd, rfl⟩
          simp only [Node.exec, joinRows, List.mem_append, List.mem_flatMap] at hr
          rcases hr with ⟨x, hx, hxt⟩ | hright
          · rcases List.mem_map.mp hxt with ⟨y, hy, rfl⟩
            have hy' : y ∈ getT j := (List.mem_filter.mp (hlimit_sub _ _ y hy)).1
            have hxlen : x.length = wl := hW i wl hwi x hx
            rw [Nat.add_comm, ← hxlen, atCol_append_right]
            exact hN j d hd y hy'
          · rcases List.mem_map.mp hright with ⟨y, hy, rfl⟩
            have hy' : y ∈ getT j := (List.mem_filter.mp hy).1
            have hrepl := atCol_append_right (x := List.replicate wl Cell.null) (y := y) (c := d)
            simp only [List.length_replicate] at hrepl
            rw [Nat.add_comm, hrepl]
            exact hN j d hd y hy'
        · nomatch hc
    | full _ _ => intro c hc; nomatch hc
  | aggregate spec i =>
    intro c hc r hr
    simp only [Node.exec, Grouping.run, List.mem_flatMap, List.mem_map] at hr
    rcases hr with ⟨indices, hind, k, hk, rfl⟩
    have hmem := SetEq.mem_eraseDups.mp hc
    rcases List.mem_append.mp hmem with hkNN | hcallNN
    · cases hsets : spec.sets with
      | some _ => simp [hsets] at hkNN
      | none =>
        simp only [hsets, Option.getD_none, List.mem_singleton] at hind; subst hind
        simp only [hsets] at hkNN
        split at hk
        · rename_i hemp
          have hlen0 : spec.keys.length = 0 := by
            have := List.isEmpty_iff.mp hemp
            exact List.range_eq_nil.mp this
          have hnil : spec.keys = [] := List.eq_nil_of_length_eq_zero hlen0
          simp [hnil, projectNonNull] at hkNN
        · rcases List.mem_map.mp (SetEq.mem_eraseDups.mp hk) with ⟨x, hx, rfl⟩
          have hkey_eq : ((SummonDB.project spec.keys x).zipIdx.map fun (v, idx) =>
              if (List.range spec.keys.length).contains idx then v else Cell.null) =
              SummonDB.project spec.keys x := by
            apply List.ext_getElem
            · simp [SummonDB.project]
            · intro j hj1 hj2
              have hlt : j < spec.keys.length := by simpa [SummonDB.project] using hj2
              have hcont : (List.range spec.keys.length).contains j = true :=
                List.contains_iff_mem.mpr (List.mem_range.mpr hlt)
              simp [hcont, Nat.not_le_of_lt hlt]
          rw [hkey_eq]
          have hne := projectNonNull_sound (fun d hd => hN i d hd x hx) c hkNN
          have hlt : c < (SummonDB.project spec.keys x).length :=
            Nat.lt_of_not_ge fun hge =>
              hne (by simp [Row.atCol, List.getElem?_eq_none hge])
          rw [atCol_append_left hlt]
          exact hne
    · simp only [List.mem_filterMap] at hcallNN
      rcases hcallNN with ⟨⟨call, idx⟩, hcmem, hsome⟩
      split at hsome
      · rename_i hcall
        simp only [Option.some.injEq] at hsome; subst hsome
        have hklen : k.length = spec.keys.length := by
          split at hk
          · simp only [List.mem_singleton] at hk; subst hk; simp
          · rcases List.mem_map.mp (SetEq.mem_eraseDups.mp hk) with ⟨row, _, rfl⟩
            simp [SummonDB.project]
        have hget : spec.calls[idx]? = some call := by
          simpa using (mem_zipIdx_getElem spec.calls 0 hcmem).2
        rw [← hklen, atCol_append_right]
        simp only [Row.atCol, List.getElem?_map, hget, Option.map_some, Option.getD_some]
        exact aggCallNonNull_sound hcall _
      · cases hsome
  | window spec i =>
    intro c hc r hr
    simp only [Node.exec, Window.run, List.mem_flatMap, List.mem_map] at hr
    rcases hr with ⟨k, _, ⟨row, idx⟩, hpair, rfl⟩
    have hrow_ord : row ∈ orderRows spec.order ((getT i).filter fun r =>
        (spec.partitionBy.map (Row.atCol r)) == k) :=
      List.mem_of_getElem? (mem_zipIdx_getElem _ 0 hpair).2
    have hrow : row ∈ getT i :=
      (List.mem_filter.mp ((orderRows_perm _ _).subset hrow_ord)).1
    have hmem := SetEq.mem_eraseDups.mp hc
    rcases List.mem_append.mp hmem with hl | hf
    · have hlt : c < row.length := (hN i c hl).lt_length hrow
      rw [atCol_append_left hlt]
      exact hN i c hl row hrow
    · cases hwi : getW i with
      | none => simp [hwi] at hf
      | some w =>
        simp only [hwi, List.mem_filterMap] at hf
        rcases hf with ⟨⟨fn, j⟩, hjmem, hsome⟩
        split at hsome
        · rename_i hfn
          simp only [Option.some.injEq] at hsome; subst hsome
          have hget : spec.functions[j]? = some fn := by
            simpa using (mem_zipIdx_getElem spec.functions 0 hjmem).2
          have hlen : row.length = w := hW i w hwi row hrow
          rw [← hlen, atCol_append_right]
          simp only [Row.atCol, List.getElem?_map, hget, Option.map_some, Option.getD_some]
          exact windowFnNonNull_sound hfn _ _ _ _
        · cases hsome
  | uncollect _ _ _ | repeatUnion _ _ _ | matchRows _ _ | asofJoin _ _ _ | tableModify _ _ _ =>
    intro c hc; nomatch hc

/-- Standalone certified non-null property (without width coupling). -/
def nonNullProperty (cs : TableConstraints := TableConstraints.none) : Property NonNullCols where
  derive get := nonNullStep cs (fun _ => none) get
  requires := cs.holds
  holds := NonNullCols.holds
  empty := fun _ hc => nomatch hc
  sound db hcs a b hab n :=
    nonNullStep_sound cs db hcs (fun _ => none) a b (fun _ _ h => nomatch h) hab n

end SummonDB.DAG
