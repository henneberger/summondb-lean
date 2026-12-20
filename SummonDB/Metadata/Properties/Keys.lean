import SummonDB.Metadata.Properties.MatchBounds
import SummonDB.Metadata.Properties.NonNull

namespace SummonDB.DAG

/-!
# Certified Candidate Keys & Projected Keys Property

Derives a list of `StrictKey` column sets (`KeySet := List (List Nat)`) for every relational DAG node.
Supports projected keys, aggregate keys, distinct set-operation keys, series keys, at-most-one
join key preservation, and supplied `TableConstraints` candidate keys (checking nullability via
`usableKey`).
-/

/-- Certified list of strict keys (`StrictKey t ks`) for a table. -/
abbrev KeySet := List (List Nat)

def KeySet.holds (ks : KeySet) (t : Table) : Prop :=
  ∀ cols ∈ ks, StrictKey t cols

/-- Find an output index `j` where `es[j]? = some (.col c)`. -/
def findProjectedCol (es : List Expr) (c : Nat) : Option Nat :=
  (es.zipIdx.find? fun (e, _) => e == .col c).map Prod.snd

/-- Project a key `cols` through a projection list `es`. Fails (`none`) if any key column is dropped. -/
def projectKey? (es : List Expr) (cols : List Nat) : Option (List Nat) :=
  cols.mapM (findProjectedCol es)

/-- Project all keys in `ks` that survive projection `es`. -/
def projectKeys (es : List Expr) (ks : KeySet) : KeySet :=
  (ks.filterMap (projectKey? es)).eraseDups

private def valuesKeys : Table → KeySet
  | [] => [[]]
  | r :: rs =>
    let rows := r :: rs
    let singleKeys := (List.range r.length).filterMap fun c =>
      let proj := rows.map fun row => [Row.atCol row c]
      if proj.eraseDups == proj then some [c] else none
    let fullKey :=
      if rs.all (·.length == r.length) && rows.eraseDups == rows then
        [List.range r.length]
      else []
    (singleKeys ++ fullKey).eraseDups

private def seriesStepPos (start stop step : Int) : TableFunction :=
  .series start stop step

/-- Left keys preserved across an inner or left outer join with at-most-one right match. -/
def joinPreservedKeys (wl? : Option Nat) (p : Pred) (lk rk : KeySet) (fetch : Option Nat) : KeySet :=
  if joinMatchBound wl? p rk fetch == .atMostOne then
    match wl? with
    | some wl => lk.filter fun cols => cols.all (· < wl)
    | none => []
  else []

/-- Single-node key transfer, consuming certified input widths, non-null columns, and keys. -/
def keysStep (cs : TableConstraints)
    (getW : Nat → Option Nat) (_getN : Nat → NonNullCols) (getK : Nat → KeySet) :
    Node → KeySet
  | .scan name =>
    let nn := cs.nonNull name
    ((cs.keys name).filterMap fun ck =>
      if usableKey nn ck.cols ck.nullsNotDistinct then some ck.cols else none).eraseDups
  | .values _ rows => valuesKeys rows
  | .tableFunctionScan (.search ..) => []
  | .tableFunctionScan (.series start stop step) =>
    if step > 0 then
      let rows := (TableFunction.series start stop step).run
      if (rows.map fun r => [Row.atCol r 0]).eraseDups == rows.map fun r => [Row.atCol r 0] then
        [[0]]
      else []
    else []
  | .filter _ i | .sort _ _ _ i | .exchange _ i | .sortExchange _ _ i
  | .tableSpool i | .snapshot _ _ _ i => getK i
  | .intersect all i _ | .minus all i _ =>
    let base := getK i
    if !all then
      match getW i with
      | some w => (List.range w :: base).eraseDups
      | none => base
    else base
  | .union false i j =>
    match getW i, getW j with
    | some u, some v => if u == v then [List.range u] else []
    | _, _ => []
  | .project es i | .calc _ es i => projectKeys es (getK i)
  | .aggregate spec _ =>
    match spec.sets with
    | none | some [_] => [List.range spec.keys.length]
    | some [] => [[]]
    | some (_ :: _ :: _) => []
  | .join k p i j => match k with
    | .semi | .anti => getK i
    | .inner | .left _ => joinPreservedKeys (getW i) p (getK i) (getK j) none
    | .right _ | .full _ _ => []
  | .correlate k p fetch i j => match k with
    | .semi | .anti => getK i
    | .inner | .left _ => joinPreservedKeys (getW i) p (getK i) (getK j) fetch
    | .right _ | .full _ _ => []
  | _ => []

/-! ## Soundness Proofs -/

theorem findProjectedCol_sound {es : List Expr} {c j : Nat}
    (h : findProjectedCol es c = some j) (r : Row) :
    Row.atCol (SummonDB.project es r) j = Row.atCol r c := by
  unfold findProjectedCol at h
  cases hf : es.zipIdx.find? (fun (e, _) => e == .col c) with
  | none => simp [hf] at h
  | some p =>
    rcases p with ⟨e, idx⟩
    rw [hf] at h
    cases h
    have hmem : (e, idx) ∈ es.zipIdx := List.mem_of_find?_eq_some hf
    have heq : e = .col c := eq_of_beq (List.find?_eq_some_iff_append.mp hf).1
    subst heq
    have hget : es[idx]? = some (.col c) := by simpa using (mem_zipIdx_getElem es 0 hmem).2
    simp [Row.atCol, SummonDB.project, List.getElem?_map, hget, Expr.eval]

theorem projectKey?_sound {es : List Expr} {cols out : List Nat}
    (h : projectKey? es cols = some out) (r : Row) :
    out.map (Row.atCol (SummonDB.project es r)) = cols.map (Row.atCol r) := by
  induction cols generalizing out with
  | nil =>
    simp only [projectKey?, List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; rfl
  | cons c cs ih =>
    simp only [projectKey?, List.mapM_cons, Option.bind_eq_bind, Option.pure_def] at h
    cases hf : findProjectedCol es c with
    | none => simp [hf] at h
    | some j =>
      cases hm : cs.mapM (findProjectedCol es) with
      | none => simp [hf, hm] at h
      | some rest =>
        rw [hf, hm] at h
        cases h
        rw [List.map_cons, List.map_cons, findProjectedCol_sound hf r, ih hm]

theorem projectKeys_sound {es : List Expr} {ks : KeySet} {t : Table}
    (hk : ks.holds t) : (projectKeys es ks).holds (t.map (SummonDB.project es)) := by
  intro out hout
  have hmem := SetEq.mem_eraseDups.mp hout
  rcases List.mem_filterMap.mp hmem with ⟨cols, hcols, hp⟩
  refine StrictKey.of_map_inj (cols := cols) ?_ (hk cols hcols)
  intro r₁ _ r₂ _ heq
  rw [← projectKey?_sound hp r₁, ← projectKey?_sound hp r₂]
  exact heq

private theorem range_atCol_eq_row {r : Row} {w : Nat} (hw : r.length = w) :
    (List.range w).map (Row.atCol r) = r := by
  apply List.ext_getElem
  · simp [hw]
  · intro i hi1 hi2
    have hlt : i < r.length := hi2
    simp [Row.atCol, List.getElem?_eq_getElem hlt]

private theorem strictKey_range_of_nodup {t : Table} {w : Nat}
    (hnd : t.Nodup) (hw : ∀ r ∈ t, r.length = w) : StrictKey t (List.range w) := by
  unfold StrictKey
  have hmap : t.map (fun r => (List.range w).map (Row.atCol r)) = t :=
    (List.map_congr_left (g := id) fun r hr => range_atCol_eq_row (hw r hr)).trans (List.map_id t)
  rw [hmap]
  exact hnd

private theorem atCol_append_left_keys {x y : Row} {cols : List Nat}
    (h : ∀ c ∈ cols, c < x.length) :
    cols.map (Row.atCol (x ++ y)) = cols.map (Row.atCol x) := by
  apply List.map_congr_left
  intro c hc
  simp [Row.atCol, List.getElem?_append_left (h c hc)]

private theorem matchBag_sublist (keep : Bool) :
    ∀ (xs ys : Table), (matchBag keep xs ys).Sublist xs
  | [], _ => .slnil
  | x :: xs, ys => by
    simp only [matchBag]
    split
    · exact .cons₂ x (matchBag_sublist keep xs (ys.erase x))
    · exact .cons x (matchBag_sublist keep xs (ys.erase x))

private theorem strictKey_of_sublist {t₁ t₂ : Table} {cols : List Nat}
    (hsub : t₁.Sublist t₂) (hk : StrictKey t₂ cols) : StrictKey t₁ cols :=
  List.Nodup.sublist (hsub.map _) hk

private theorem strictKey_setRows {all : Bool} {t : Table} {cols : List Nat}
    (hk : StrictKey t cols) : StrictKey (setRows all t) cols := by
  cases all with
  | true => exact hk
  | false =>
    simp only [setRows]
    rw [eraseDups_eq_self_of_nodup hk.nodup]
    exact hk

private theorem strictKey_intersect_minus (keep all : Bool)
    {getW : Nat → Option Nat} {getK : Nat → KeySet} {getT : Nat → Table} {i j : Nat}
    (hW : ∀ i w, getW i = some w → ∀ r ∈ getT i, r.length = w)
    (hK : ∀ i, (getK i).holds (getT i))
    {cols : List Nat}
    (hcols : cols ∈ (let base := getK i
      if !all then
        match getW i with
        | some w => (List.range w :: base).eraseDups
        | none => base
      else base)) :
    StrictKey (matchBag keep (setRows all (getT i)) (getT j)) cols := by
  dsimp only at hcols
  cases all with
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcols
    exact strictKey_of_sublist (matchBag_sublist keep _ _) (strictKey_setRows (hK i cols hcols))
  | false =>
    simp only [Bool.not_false, ↓reduceIte] at hcols
    cases hwi : getW i with
    | none =>
      simp only [hwi] at hcols
      exact strictKey_of_sublist (matchBag_sublist keep _ _) (strictKey_setRows (hK i cols hcols))
    | some w =>
      simp only [hwi] at hcols
      have hmem := SetEq.mem_eraseDups.mp hcols
      rcases List.mem_cons.mp hmem with rfl | hbase
      · have hnd : (matchBag keep (setRows false (getT i)) (getT j)).Nodup :=
          matchBag_nodup_of_nodup keep _ _ (SetEq.nodup_eraseDups _)
        refine strictKey_range_of_nodup hnd ?_
        intro r hr
        have hm : r ∈ getT i := SetEq.mem_eraseDups.mp (matchBag_mem_left keep _ _ hr)
        exact hW i w hwi r hm
      · exact strictKey_of_sublist (matchBag_sublist keep _ _) (strictKey_setRows (hK i cols hbase))

private theorem strictKey_join_inner_left (k : JoinKind) (p : Pred) (fetch : Option Nat)
    {l r : Table} {wl? : Option Nat} {lk rk : KeySet}
    (hW : ∀ wl, wl? = some wl → ∀ x ∈ l, x.length = wl)
    (hKl : lk.holds l) (hKr : rk.holds r)
    (hk_kind : k = .inner ∨ ∃ rw, k = .left rw)
    {cols : List Nat}
    (hcols : cols ∈ joinPreservedKeys wl? p lk rk fetch) :
    StrictKey (joinRows k p l r fetch) cols := by
  unfold joinPreservedKeys at hcols
  split at hcols
  · rename_i hmb
    have hmb' : joinMatchBound wl? p rk fetch = .atMostOne := eq_of_beq hmb
    cases hwl : wl? with
    | none => simp [hwl] at hcols
    | some wl =>
      simp only [hwl, List.mem_filter] at hcols
      have hone := joinMatchBound_sound hW hKr hmb'
      have hbounds : ∀ x ∈ l, ∀ c ∈ cols, c < x.length := by
        intro x hx c hc
        rw [hW wl hwl x hx]
        exact of_decide_eq_true (List.all_eq_true.mp hcols.2 c hc)
      rcases hk_kind with rfl | ⟨rw, rfl⟩
      · rw [joinRows_inner_eq_flatMap]
        refine join_preserves_leftKey_of_atMostOne (hKl cols hcols.1) hbounds
          (fun x hx => by simpa [List.length_map] using hone x hx) ?_
        intro x hx z hz
        rcases List.mem_map.mp hz with ⟨y, _, rfl⟩
        exact atCol_append_left_keys (hbounds x hx)
      · simp only [joinRows]
        refine join_preserves_leftKey_of_atMostOne (hKl cols hcols.1) hbounds ?_ ?_
        · intro x hx
          have h1 := hone x hx
          cases hm : limitRows fetch (r.filter fun y => test p (x ++ y)) with
          | nil => simp [extend]
          | cons y ys =>
            rw [hm, List.length_cons] at h1
            have hys : ys = [] := List.eq_nil_of_length_eq_zero (by omega)
            subst hys; simp [extend]
        · intro x hx z hz
          unfold extend at hz
          split at hz
          · simp only [List.mem_singleton] at hz; subst hz
            exact atCol_append_left_keys (hbounds x hx)
          · rcases List.mem_map.mp hz with ⟨y, _, rfl⟩
            exact atCol_append_left_keys (hbounds x hx)
  · nomatch hcols

theorem keysStep_sound (cs : TableConstraints) (db : DB) (hcs : cs.holds db)
    (getW : Nat → Option Nat) (getN : Nat → NonNullCols) (getK : Nat → KeySet) (getT : Nat → Table)
    (hW : ∀ i w, getW i = some w → ∀ r ∈ getT i, r.length = w)
    (_hN : ∀ i, (getN i).holds (getT i))
    (hK : ∀ i, (getK i).holds (getT i))
    (n : Node) :
    (keysStep cs getW getN getK n).holds (n.exec db getT) := by
  cases n with
  | scan name =>
    intro cols hcols
    have hmem := SetEq.mem_eraseDups.mp hcols
    rcases List.mem_filterMap.mp hmem with ⟨ck, hck, hsome⟩
    split at hsome
    · rename_i hu
      simp only [Option.some.injEq] at hsome; subst hsome
      exact usableKey_sound (fun c hc => hcs.2.1 name c hc) (hcs.2.2.1 name ck hck) hu
    · cases hsome
  | values s rows =>
    cases rows with
    | nil =>
      intro cols _
      exact StrictKey.empty cols
    | cons hd tl =>
      intro cols hcols
      have hmem := SetEq.mem_eraseDups.mp hcols
      rcases List.mem_append.mp hmem with hsing | hfull
      · rcases List.mem_filterMap.mp hsing with ⟨c, _, hsome⟩
        dsimp only at hsome
        split at hsome
        · rename_i heq
          simp only [Option.some.injEq] at hsome; subst hsome
          exact nodup_of_eraseDups_eq_self (eq_of_beq heq)
        · cases hsome
      · split at hfull
        · rename_i hcond
          simp only [List.mem_singleton] at hfull; subst hfull
          simp only [Bool.and_eq_true, beq_iff_eq] at hcond
          have hnd : (hd :: tl).Nodup := nodup_of_eraseDups_eq_self hcond.2
          refine strictKey_range_of_nodup hnd ?_
          intro r hr
          rcases List.mem_cons.mp hr with rfl | htl
          · rfl
          · exact eq_of_beq (List.all_eq_true.mp hcond.1 r htl)
        · nomatch hfull
  | tableFunctionScan fn =>
    cases fn with
    | search q t => intro cols hcols; nomatch hcols
    | series start stop step =>
      intro cols hcols
      simp only [keysStep] at hcols
      split at hcols
      · split at hcols
        · rename_i heq
          simp only [List.mem_singleton] at hcols; subst hcols
          exact nodup_of_eraseDups_eq_self (eq_of_beq heq)
        · nomatch hcols
      · nomatch hcols
  | filter p i =>
    intro cols hcols
    exact (hK i cols hcols).filter (test p)
  | sort keys offset fetch i =>
    intro cols hcols
    have h1 : StrictKey (orderRows keys (getT i)) cols :=
      (hK i cols hcols).of_perm (orderRows_perm keys (getT i)).symm
    have h2 : StrictKey ((orderRows keys (getT i)).drop offset) cols := h1.drop offset
    cases fetch with
    | none => exact h2
    | some m => exact h2.take m
  | exchange _ i | tableSpool i => exact hK i
  | sortExchange _ keys i =>
    intro cols hcols
    exact (hK i cols hcols).of_perm (orderRows_perm keys (getT i)).symm
  | snapshot _ _ _ i =>
    intro cols hcols
    exact (hK i cols hcols).filter _
  | intersect all i j =>
    intro cols hcols
    exact strictKey_intersect_minus true all hW hK hcols
  | minus all i j =>
    intro cols hcols
    exact strictKey_intersect_minus false all hW hK hcols
  | union all i j =>
    cases all with
    | true => intro cols hcols; nomatch hcols
    | false =>
      intro cols hcols
      simp only [keysStep] at hcols
      cases hwi : getW i <;> cases hwj : getW j <;> simp only [hwi, hwj] at hcols
      · nomatch hcols
      · nomatch hcols
      · nomatch hcols
      · rename_i u v
        split at hcols
        · rename_i heq
          have huv : u = v := eq_of_beq heq; subst huv
          simp only [List.mem_singleton] at hcols; subst hcols
          refine strictKey_range_of_nodup (SetEq.nodup_eraseDups _) ?_
          intro r hr
          rcases List.mem_append.mp (SetEq.mem_eraseDups.mp hr) with hl | hr'
          · exact hW i u hwi r hl
          · exact hW j u hwj r hr'
        · nomatch hcols
  | project es i => exact projectKeys_sound (hK i)
  | «calc» p es i => exact projectKeys_sound (fun cols hcols => (hK i cols hcols).filter (test p))
  | aggregate spec i =>
    intro cols hcols
    simp only [keysStep] at hcols
    cases hsets : spec.sets with
    | some sets =>
      cases sets with
      | nil =>
        simp only [hsets, List.mem_singleton] at hcols; subst hcols
        simp [Node.exec, Grouping.run, hsets, StrictKey]
      | cons idxs rest =>
        cases rest with
        | cons _ _ => simp [hsets] at hcols
        | nil =>
          simp only [hsets, List.mem_singleton] at hcols; subst hcols
          simp only [Node.exec, Grouping.run, hsets, Option.getD_some, List.flatMap_cons,
            List.flatMap_nil, List.append_nil]
          let key : Row → Row := fun r => (SummonDB.project spec.keys r).zipIdx.map fun (x, idx) =>
            if idxs.contains idx then x else Cell.null
          let groups : Table :=
            if idxs.isEmpty then [List.replicate spec.keys.length Cell.null]
            else ((getT i).map key).eraseDups
          have hgroups_nd : groups.Nodup := by
            dsimp only [groups]
            split
            · exact List.pairwise_singleton _ _
            · exact SetEq.nodup_eraseDups _
          have hgroups_len : ∀ k ∈ groups, k.length = spec.keys.length := by
            intro k hk
            dsimp only [groups] at hk
            split at hk
            · simp only [List.mem_singleton] at hk; subst hk; simp
            · rcases List.mem_map.mp (SetEq.mem_eraseDups.mp hk) with ⟨row, _, rfl⟩
              simp [key, SummonDB.project]
          unfold StrictKey
          rw [List.map_map]
          have hmap : groups.map ((fun r => (List.range spec.keys.length).map (Row.atCol r)) ∘
              fun k => k ++ spec.calls.map (fun a => a.run ((getT i).filter fun r => key r == k))) = groups := by
            refine (List.map_congr_left (g := id) fun k hk => ?_).trans (List.map_id groups)
            have hlen := hgroups_len k hk
            simp only [Function.comp_def, id_eq]
            rw [atCol_append_left_keys (fun c hc => by rw [hlen]; exact List.mem_range.mp hc)]
            exact range_atCol_eq_row hlen
          rw [hmap]
          exact hgroups_nd
    | none =>
      simp only [hsets, List.mem_singleton] at hcols; subst hcols
      simp only [Node.exec, Grouping.run, hsets, Option.getD_none, List.flatMap_cons,
        List.flatMap_nil, List.append_nil]
      let key : Row → Row := fun r => (SummonDB.project spec.keys r).zipIdx.map fun (x, idx) =>
        if (List.range spec.keys.length).contains idx then x else Cell.null
      let groups : Table :=
        if (List.range spec.keys.length).isEmpty then [List.replicate spec.keys.length Cell.null]
        else ((getT i).map key).eraseDups
      have hgroups_nd : groups.Nodup := by
        dsimp only [groups]
        split
        · exact List.pairwise_singleton _ _
        · exact SetEq.nodup_eraseDups _
      have hgroups_len : ∀ k ∈ groups, k.length = spec.keys.length := by
        intro k hk
        dsimp only [groups] at hk
        split at hk
        · simp only [List.mem_singleton] at hk; subst hk; simp
        · rcases List.mem_map.mp (SetEq.mem_eraseDups.mp hk) with ⟨row, _, rfl⟩
          simp [key, SummonDB.project]
      unfold StrictKey
      rw [List.map_map]
      have hmap : groups.map ((fun r => (List.range spec.keys.length).map (Row.atCol r)) ∘
          fun k => k ++ spec.calls.map (fun a => a.run ((getT i).filter fun r => key r == k))) = groups := by
        refine (List.map_congr_left (g := id) fun k hk => ?_).trans (List.map_id groups)
        have hlen := hgroups_len k hk
        simp only [Function.comp_def, id_eq]
        rw [atCol_append_left_keys (fun c hc => by rw [hlen]; exact List.mem_range.mp hc)]
        exact range_atCol_eq_row hlen
      rw [hmap]
      exact hgroups_nd
  | join k p i j =>
    cases k with
    | semi | anti =>
      intro cols hcols
      exact (hK i cols hcols).filter _
    | inner =>
      intro cols hcols
      exact strictKey_join_inner_left .inner p none (hW i) (hK i) (hK j) (Or.inl rfl) hcols
    | left rw =>
      intro cols hcols
      exact strictKey_join_inner_left (.left rw) p none (hW i) (hK i) (hK j) (Or.inr ⟨rw, rfl⟩) hcols
    | right _ | full _ _ => intro cols hcols; nomatch hcols
  | correlate k p fetch i j =>
    cases k with
    | semi | anti =>
      intro cols hcols
      exact (hK i cols hcols).filter _
    | inner =>
      intro cols hcols
      exact strictKey_join_inner_left .inner p fetch (hW i) (hK i) (hK j) (Or.inl rfl) hcols
    | left rw =>
      intro cols hcols
      exact strictKey_join_inner_left (.left rw) p fetch (hW i) (hK i) (hK j) (Or.inr ⟨rw, rfl⟩) hcols
    | right _ | full _ _ => intro cols hcols; nomatch hcols
  | window _ _ | uncollect _ _ _ | repeatUnion _ _ _ | matchRows _ _
  | asofJoin _ _ _ | tableModify _ _ _ =>
    intro cols hcols; nomatch hcols

/-- Standalone certified candidate-keys property (without width coupling). -/
def keysProperty (cs : TableConstraints := TableConstraints.none) : Property KeySet where
  derive get := keysStep cs (fun _ => none) (fun _ => []) get
  requires := cs.holds
  holds := KeySet.holds
  empty := fun _ hc => nomatch hc
  sound db hcs a b hab n :=
    keysStep_sound cs db hcs (fun _ => none) (fun _ => []) a b
      (fun _ _ h => nomatch h) (fun _ _ hc => nomatch hc) hab n

end SummonDB.DAG
