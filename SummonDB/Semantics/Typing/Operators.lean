import SummonDB.Semantics.Typing.Conformance

namespace SummonDB

/-!
# Operator-Level Semantic Type Conformance

Factorizes operator conformance lemmas below the `Metadata` layer so `DAG.Node.schema_sound`
can discharge every relational operator cleanly and without duplication.
-/

/-! ## Cell arithmetic, aggregate, and table function conformance -/

theorem Cell.absolute_accepts_number (x : Cell) :
    DataType.number.accepts x.absolute = true := by
  unfold Cell.absolute
  cases x.number? with
  | none => exact DataType.accepts_null _
  | some q => exact DataType.accepts_num _

theorem Cell.arith_accepts_number (f : ℚ → ℚ → ℚ) (x y : Cell) :
    DataType.number.accepts (Cell.arith f x y) = true := by
  unfold Cell.arith
  cases x.number? with
  | none => exact DataType.accepts_null _
  | some a =>
    cases y.number? with
    | none => exact DataType.accepts_null _
    | some b => exact DataType.accepts_num _

theorem AggCall.run_accepts_number (call : AggCall) (t : Table) :
    DataType.number.accepts (call.run t) = true := by
  unfold AggCall.run
  dsimp only
  cases call.fn.eval _ with
  | none => exact DataType.accepts_null _
  | some q => exact DataType.accepts_num _

theorem TableFunction.run_conforms (fn : TableFunction) :
    fn.run.Conforms [.number] := by
  cases fn with
  | search q t =>
    apply Table.Conforms.map
    intro i _
    rw [Schema.accepts_cons]
    simp [DataType.accepts_num]
  | series a b d =>
    apply Table.Conforms.map
    intro i _
    rw [Schema.accepts_cons]
    simp [DataType.accepts_num]

namespace Table.Conforms

/-! ## Join and correlation conformance -/

theorem extend {l r : Schema} {a : Row} (ha : l.accepts a = true)
    {w : Option Nat} (hw : w.all (· == r.length) = true)
    {hits : Table} (hh : hits.Conforms r) :
    (SummonDB.extend a w hits).Conforms (l ++ r) := by
  cases w with
  | none =>
    apply map
    intro b hb
    exact Schema.accepts_append ha (hh.mem hb)
  | some n =>
    simp only [Option.all_some, beq_iff_eq] at hw
    subst hw
    cases hits with
    | nil =>
      apply cons
      · exact Schema.accepts_append ha (Schema.accepts_replicate_null r)
      · exact nil _
    | cons y ys =>
      apply map
      intro b hb
      exact Schema.accepts_append ha (hh.mem hb)

theorem joinRows_inner (p : Pred) (fetch : Option Nat) {ls rs : Schema} {l r : Table}
    (hl : l.Conforms ls) (hr : r.Conforms rs) :
    (joinRows .inner p l r fetch).Conforms (ls ++ rs) := by
  cases fetch with
  | none =>
    apply filter
    apply flatMap
    intro a ha
    apply map
    intro b hb
    exact Schema.accepts_append (hl.mem ha) (hr.mem hb)
  | some n =>
    apply flatMap
    intro a ha
    exact extend (hl.mem ha) rfl (limitRows (some n) (filter _ hr))

theorem joinRows_semi (p : Pred) (fetch : Option Nat) {ls : Schema} {l r : Table}
    (hl : l.Conforms ls) :
    (joinRows .semi p l r fetch).Conforms ls :=
  filter _ hl

theorem joinRows_anti (p : Pred) (fetch : Option Nat) {ls : Schema} {l r : Table}
    (hl : l.Conforms ls) :
    (joinRows .anti p l r fetch).Conforms ls :=
  filter _ hl

theorem joinRows_left (p : Pred) (fetch : Option Nat) {ls rs : Schema} {l r : Table}
    (hl : l.Conforms ls) (hr : r.Conforms rs) {w : Nat} (hw : w = rs.length) :
    (joinRows (.left w) p l r fetch).Conforms (ls ++ rs) := by
  apply flatMap
  intro a ha
  exact extend (hl.mem ha) (by simp [hw]) (limitRows fetch (filter _ hr))

theorem joinRows_right (p : Pred) (fetch : Option Nat) {ls rs : Schema} {l r : Table}
    (hl : l.Conforms ls) (hr : r.Conforms rs) {w : Nat} (hw : w = ls.length) :
    (joinRows (.right w) p l r fetch).Conforms (ls ++ rs) := by
  apply append
  · apply flatMap
    intro a ha
    exact extend (hl.mem ha) rfl (limitRows fetch (filter _ hr))
  · apply map
    intro b hb
    rw [hw]
    exact Schema.accepts_append (Schema.accepts_replicate_null ls) (hr.mem (List.mem_filter.mp hb).1)

theorem joinRows_full (p : Pred) (fetch : Option Nat) {ls rs : Schema} {l r : Table}
    (hl : l.Conforms ls) (hr : r.Conforms rs)
    {u v : Nat} (hu : u = ls.length) (hv : v = rs.length) :
    (joinRows (.full u v) p l r fetch).Conforms (ls ++ rs) := by
  apply append
  · apply flatMap
    intro a ha
    exact extend (hl.mem ha) (by simp [hv]) (limitRows fetch (filter _ hr))
  · apply map
    intro b hb
    rw [hu]
    exact Schema.accepts_append (Schema.accepts_replicate_null ls) (hr.mem (List.mem_filter.mp hb).1)

/-! ## Grouping / aggregate conformance -/

theorem grouping {spec : Grouping} {s ks : Schema} {t : Table}
    (ht : t.Conforms s)
    (hlen : ks.length = spec.keys.length)
    (hkeys : ∀ r, s.accepts r = true → ks.accepts (SummonDB.project spec.keys r) = true) :
    (spec.run t).Conforms (ks ++ List.replicate spec.calls.length .number) := by
  unfold Grouping.run
  dsimp only
  apply flatMap
  intro indices _
  apply map
  intro k hk
  have hk_acc : ks.accepts k = true := by
    split at hk
    · simp only [List.mem_singleton] at hk
      subst hk
      rw [← hlen]
      exact Schema.accepts_replicate_null ks
    · have hk' := SetEq.mem_eraseDups.mp hk
      rcases List.mem_map.mp hk' with ⟨r, hr, rfl⟩
      exact Schema.accepts_mask_null (hkeys r (ht.mem hr)) (indices.contains ·)
  have hcalls_acc : ∀ (group : Table),
      Schema.accepts (List.replicate spec.calls.length DataType.number)
        (spec.calls.map fun a => a.run group) = true := by
    intro group
    have hlen_map : (spec.calls.map fun a => a.run group).length = spec.calls.length :=
      List.length_map _
    rw [← hlen_map]
    apply Schema.accepts_replicate_of_all
    intro c hc
    rcases List.mem_map.mp hc with ⟨call, _, rfl⟩
    exact AggCall.run_accepts_number call _
  exact Schema.accepts_append hk_acc (hcalls_acc _)

/-! ## Window conformance -/

private theorem mem_of_mem_zipIdx {α : Type} :
    ∀ {xs : List α} {x : α} {i k : Nat}, (x, i) ∈ xs.zipIdx k → x ∈ xs
  | [], _, _, _, h => by cases h
  | a :: xs, x, i, k, h => by
    simp only [List.zipIdx, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, _⟩ | htl
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem a (mem_of_mem_zipIdx htl)

theorem window {w : Window} {s ws : Schema} {t : Table}
    (ht : t.Conforms s)
    (hfns : ∀ (rows : Table) (r : Row) (i : Nat),
      rows.Conforms s → s.accepts r = true →
      ws.accepts (w.functions.map (WindowFn.run w.order rows r i)) = true) :
    (w.run t).Conforms (s ++ ws) := by
  unfold Window.run
  dsimp only
  apply flatMap
  intro k _
  have hrows : (SummonDB.orderRows w.order (t.filter fun r => w.partitionBy.map (Row.atCol r) == k)).Conforms s :=
    orderRows w.order (filter _ ht)
  apply map
  intro p hp
  rcases p with ⟨r, i⟩
  have hr : s.accepts r = true := hrows.mem (mem_of_mem_zipIdx hp)
  exact Schema.accepts_append hr (hfns _ r i hrows hr)

/-! ## Collection expansion (`unnest`) conformance -/

private theorem unnest_add_ord {base : Schema} {items : Table} (ord : Bool)
    (h : items.Conforms base) :
    Table.Conforms (items.zipIdx.map fun (row, i) => if ord then row ++ [.num (i + 1)] else row)
      (base ++ if ord then [DataType.number] else []) := by
  apply map
  intro p hp
  rcases p with ⟨row, i⟩
  have hrow : base.accepts row = true := h.mem (mem_of_mem_zipIdx hp)
  cases ord with
  | false => simpa using hrow
  | true =>
    simp only [↓reduceIte]
    exact Schema.accepts_append hrow (by rw [Schema.accepts_cons]; simp [DataType.accepts_num])

theorem unnest_array {c : Nat} {ord : Bool} {s : Schema} {k : ScalarType} {r : Row}
    (hr : s.accepts r = true) (hc : s[c]? = some (.array k)) :
    (unnest c ord r).Conforms ([.scalar k] ++ if ord then [.number] else []) := by
  have hcell : (DataType.array k).accepts (Row.atCol r c) = true := Schema.accepts_atCol hr hc
  unfold unnest
  dsimp only
  apply unnest_add_ord ord
  cases hval : Row.atCol r c with
  | array xs =>
    rw [hval] at hcell
    simp only [DataType.accepts, Cell.null, Bool.or_eq_true, beq_iff_eq, reduceCtorEq,
      false_or, List.all_eq_true] at hcell
    apply map
    intro a ha
    rw [Schema.accepts_cons]
    simp [DataType.accepts, hcell a ha]
  | scalar _ | record _ =>
    exact nil _
  | map _ =>
    rw [hval] at hcell
    simp [DataType.accepts, Cell.null] at hcell

theorem unnest_map {c : Nat} {ord : Bool} {s : Schema} {k v : ScalarType} {r : Row}
    (hr : s.accepts r = true) (hc : s[c]? = some (.map k v)) :
    (unnest c ord r).Conforms ([.scalar k, .scalar v] ++ if ord then [.number] else []) := by
  have hcell : (DataType.map k v).accepts (Row.atCol r c) = true := Schema.accepts_atCol hr hc
  unfold unnest
  dsimp only
  apply unnest_add_ord ord
  cases hval : Row.atCol r c with
  | map es =>
    rw [hval] at hcell
    simp only [DataType.accepts, Cell.null, Bool.or_eq_true, beq_iff_eq, reduceCtorEq,
      false_or, List.all_eq_true] at hcell
    apply map
    intro e he
    rcases e with ⟨a, b⟩
    have hab := hcell (a, b) he
    simp only [Bool.and_eq_true] at hab
    rw [Schema.accepts_cons, Schema.accepts_cons]
    simp [DataType.accepts, hab.1, hab.2]
  | scalar _ | record _ =>
    exact nil _
  | array _ =>
    rw [hval] at hcell
    simp [DataType.accepts, Cell.null] at hcell

/-! ## Sequence matching (`matchSequence`) conformance -/

private theorem matchSequence_def (ps : List Pred) (rows : Table) :
    SummonDB.matchSequence ps rows =
      (List.range rows.length).filterMap fun i =>
        let qs := ps.map test
        let group := (rows.drop i).take qs.length
        if !qs.isEmpty && group.length == qs.length && (qs.zip group).all (fun (p, r) => p r)
        then some group.flatten else none := rfl

theorem matchSequence (ps : List Pred) {s : Schema} {t : Table} (ht : t.Conforms s) :
    Table.Conforms (SummonDB.matchSequence ps t) (List.replicate ps.length s).flatten := by
  apply of_forall
  intro row hrow
  rw [matchSequence_def] at hrow
  simp only [List.mem_filterMap] at hrow
  rcases hrow with ⟨i, _, hsome⟩
  split at hsome
  · next hcond =>
    simp only [Option.some.injEq] at hsome
    subst hsome
    simp only [Bool.and_eq_true, beq_iff_eq, List.length_map] at hcond
    have hlen : ((t.drop i).take ps.length).length = ps.length := hcond.1.2
    have hsub : ∀ x ∈ (t.drop i).take ps.length, s.accepts x = true :=
      fun x hx => ht.mem (List.mem_of_mem_drop (List.mem_of_mem_take hx))
    simpa [List.length_map, hlen] using Schema.accepts_flatten_replicate hsub
  · cases hsome

/-! ## Recursive iteration (`iterateRows`) conformance -/

theorem iterateRows (all : Bool) (limit : Nat) {s : Schema} {seed : Table}
    {advance : Table → Table}
    (hseed : seed.Conforms s)
    (hstep : ∀ delta, delta.Conforms s → (advance delta).Conforms s) :
    (SummonDB.iterateRows all limit seed advance).Conforms s := by
  have hgo : ∀ (n : Nat) (acc delta : Table),
      acc.Conforms s → delta.Conforms s →
      (SummonDB.iterateRows.go all advance acc delta n).Conforms s := by
    intro n
    induction n with
    | zero =>
      intro acc _ hacc _
      exact hacc
    | succ n ih =>
      intro acc delta hacc hdelta
      unfold SummonDB.iterateRows.go
      split
      · exact hacc
      · have hnext : (advance delta).Conforms s := hstep delta hdelta
        have hfresh : (if all then advance delta else (advance delta).eraseDups.filter (!acc.contains ·)).Conforms s := by
          cases all
          · exact filter _ hnext.eraseDups
          · exact hnext
        exact ih _ _ (append hacc hfresh) hfresh
  unfold SummonDB.iterateRows
  have hinit : (if all then seed else seed.eraseDups).Conforms s := by
    cases all
    · exact hseed.eraseDups
    · exact hseed
  exact hgo limit _ _ hinit hinit

/-! ## As-of join conformance -/

theorem asofJoin {spec : AsOf} {ls rs : Schema} {l r : Table}
    (hl : l.Conforms ls) (hr : r.Conforms rs)
    (hw : spec.rightWidth.all (· == rs.length) = true) :
    (spec.run l r).Conforms (ls ++ rs) := by
  unfold AsOf.run
  dsimp only
  apply flatMap
  intro a ha
  apply extend (hl.mem ha) hw
  apply of_forall
  intro b hb
  cases hfind : (SummonDB.orderRows [{ col := spec.rightTime, descending := true }] r).find? _ with
  | none => rw [hfind] at hb; cases hb
  | some y =>
    rw [hfind] at hb
    simp only [Option.toList_some, List.mem_singleton] at hb
    subst hb
    exact hr.mem ((orderRows_perm _ r).subset (List.mem_of_find?_eq_some hfind))

/-! ## Table modification conformance -/

theorem updateRows (p : Row → Bool) (f : Row → Row) {s : Schema}
    (hf : ∀ r, s.accepts r = true → s.accepts (f r) = true) :
    ∀ {old input : Table}, old.Conforms s →
      (SummonDB.updateRows p f old input).Conforms s
  | [], _, _ => nil s
  | r :: rs, input, hold => by
    have hr : s.accepts r = true := hold.mem (by simp)
    have hrs : Table.Conforms rs s := of_subset (fun _ hx => List.mem_cons_of_mem r hx) hold
    unfold SummonDB.updateRows
    split
    · apply cons
      · split
        · exact hf r hr
        · exact hr
      · exact updateRows p f hf hrs
    · exact cons hr (updateRows p f hf hrs)

theorem modification {op : Modification} {s : Schema} {old input : Table}
    (hold : old.Conforms s)
    (hin : match op with
      | .insert => input.Conforms s
      | .delete => True
      | .update _ es => ∀ r, s.accepts r = true → s.accepts (SummonDB.project es r) = true) :
    (op.run old input).Conforms s := by
  cases op with
  | insert => exact append hold hin
  | delete => exact matchBag false hold
  | update p es => exact updateRows (test p) (SummonDB.project es) hin hold

end Table.Conforms

end SummonDB
