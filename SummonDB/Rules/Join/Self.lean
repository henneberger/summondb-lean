import SummonDB.Rewrite.Registry.Core
import SummonDB.Metadata.Properties.Fused
import SummonDB.Rules.Join.Elimination

namespace SummonDB.DAG

/-!
# Self-Join Elimination on Certified Unique Non-Null Keys (`join.elim-self`)

Eliminates an equality (or null-safe equality) self-join `.join k p i i` over a shared input
`i` when certified bottom-up facts establish:
1. Uniform row width `wl` (`rowWidthProperty`),
2. A certified strict candidate key `cols ∈ keys` (`keysStep`),
3. Every conjunct of `p` is a self-column equality `col c = col (wl + c)` (with `c` certified
   non-null via `nonNullStep`) or `col c IS NOT DISTINCT FROM col (wl + c)`,
4. The matched self-equality columns cover some certified strict key `cols`.

Reconstructs the concatenated row `a ++ a` via `.project (identityExprs wl ++ identityExprs wl) i`,
preserving exact row order, multiplicities, and schema.
-/

/-- Match a single conjunct as a self-column equality between column `c < wl` and `wl + c`.
Plain SQL `=` additionally requires `c` to be certified non-null; `IS NOT DISTINCT FROM`
matches `NULL` with `NULL` unconditionally. -/
def selfEqCol (wl : Nat) (nn : NonNullCols) : Pred → Option Nat
  | .eq (.col a) (.col b) =>
    if a < wl && b == wl + a && nn.contains a then some a
    else if b < wl && a == wl + b && nn.contains b then some b
    else none
  | .notDistinct (.col a) (.col b) =>
    if a < wl && b == wl + a then some a
    else if b < wl && a == wl + b then some b
    else none
  | _ => none

private theorem atCol_append_left_eq {x y : Row} {c : Nat} (h : c < x.length) :
    Row.atCol (x ++ y) c = Row.atCol x c := by
  simp [Row.atCol, List.getElem?_append_left h]

private theorem atCol_append_right_eq {x y : Row} {c : Nat} :
    Row.atCol (x ++ y) (x.length + c) = Row.atCol y c := by
  simp [Row.atCol, List.getElem?_append_right (Nat.le_add_right _ _)]

private theorem test_eq_iff_of_nonNull {r : Row} {a b : Nat}
    (hne : Row.atCol r a ≠ .null ∨ Row.atCol r b ≠ .null) :
    test (.eq (.col a) (.col b)) r = true ↔ Row.atCol r a = Row.atCol r b := by
  constructor
  · intro ht
    have hpe : (Pred.eq (.col a) (.col b)).eval r = some true := by
      cases hp : (Pred.eq (.col a) (.col b)).eval r with
      | none => simp [test, Truth.accept, hp] at ht
      | some bv => cases bv <;> simp [test, Truth.accept, hp] at ht; rfl
    exact ((Pred.eq_spec r (.col a) (.col b)).mp hpe).2
  · intro heq
    have ha : Row.atCol r a ≠ .null := by
      rcases hne with h | h
      · exact h
      · rwa [heq]
    have hpe : (Pred.eq (.col a) (.col b)).eval r = some true :=
      (Pred.eq_spec r (.col a) (.col b)).mpr ⟨ha, heq⟩
    simp [test, Truth.accept, hpe]

private theorem selfEqCol_iff {wl c : Nat} {nn : NonNullCols} {q : Pred} {t : Table}
    (h : selfEqCol wl nn q = some c)
    (hnn : nn.holds t)
    {x y : Row} (hx : x ∈ t) (hxlen : x.length = wl) :
    test q (x ++ y) = true ↔ Row.atCol x c = Row.atCol y c := by
  cases q with
  | eq e1 e2 =>
    cases e1 <;> cases e2 <;> simp only [selfEqCol] at h
    all_goals try cases h
    rename_i a b
    split at h
    · rename_i hcond
      simp only [Option.some.injEq] at h; subst h
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.contains_iff_mem] at hcond
      rcases hcond with ⟨⟨hlt, hb⟩, hmem⟩
      subst hb
      have hl : a < x.length := hxlen ▸ hlt
      have hne : Row.atCol (x ++ y) a ≠ .null := by
        rw [atCol_append_left_eq hl]
        exact hnn a hmem x hx
      rw [test_eq_iff_of_nonNull (Or.inl hne), atCol_append_left_eq hl, ← hxlen,
        atCol_append_right_eq]
    · split at h
      · rename_i hcond
        simp only [Option.some.injEq] at h; subst h
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.contains_iff_mem] at hcond
        rcases hcond with ⟨⟨hlt, ha⟩, hmem⟩
        subst ha
        have hl : b < x.length := hxlen ▸ hlt
        have hne : Row.atCol (x ++ y) b ≠ .null := by
          rw [atCol_append_left_eq hl]
          exact hnn b hmem x hx
        rw [test_eq_iff_of_nonNull (Or.inr hne), ← hxlen, atCol_append_right_eq,
          atCol_append_left_eq hl]
        exact eq_comm
      · cases h
  | notDistinct e1 e2 =>
    cases e1 <;> cases e2 <;> simp only [selfEqCol] at h
    all_goals try cases h
    rename_i a b
    split at h
    · rename_i hcond
      simp only [Option.some.injEq] at h; subst h
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
      rcases hcond with ⟨hlt, hb⟩
      subst hb
      have hl : a < x.length := hxlen ▸ hlt
      rw [Pred.test_notDistinct_eq_true_iff]
      simp only [Expr.eval, atCol_append_left_eq hl, ← hxlen, atCol_append_right_eq]
    · split at h
      · rename_i hcond
        simp only [Option.some.injEq] at h; subst h
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
        rcases hcond with ⟨hlt, ha⟩
        subst ha
        have hl : b < x.length := hxlen ▸ hlt
        rw [Pred.test_notDistinct_eq_true_iff]
        simp only [Expr.eval, ← hxlen, atCol_append_right_eq, atCol_append_left_eq hl]
        exact eq_comm
      · cases h
  | _ => simp [selfEqCol] at h

private theorem test_iff_forall_splitConjuncts (p : Pred) (r : Row) :
    test p r = true ↔ ∀ q ∈ splitConjuncts p, test q r = true := by
  induction p with
  | and a b iha ihb =>
    simp only [splitConjuncts, test_and, Bool.and_eq_true, List.mem_append, iha, ihb]
    constructor
    · intro ⟨ha, hb⟩ q hq
      rcases hq with h | h
      · exact ha q h
      · exact hb q h
    · intro h
      exact ⟨fun q hq => h q (Or.inl hq), fun q hq => h q (Or.inr hq)⟩
  | _ => simp [splitConjuncts]

private theorem mapM_eq_some_mem {α β : Type} {f : α → Option β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys →
      (∀ x ∈ xs, ∃ y ∈ ys, f x = some y) ∧ (∀ y ∈ ys, ∃ x ∈ xs, f x = some y)
  | [], ys, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    exact ⟨(fun _ hx => nomatch hx), (fun _ hy => nomatch hy)⟩
  | x :: xs, ys, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def] at h
    cases hx : f x with
    | none => simp [hx] at h
    | some y =>
      cases hxs : xs.mapM f with
      | none => simp [hx, hxs] at h
      | some rest =>
        simp [hx, hxs] at h
        subst h
        obtain ⟨ih1, ih2⟩ := mapM_eq_some_mem hxs
        constructor
        · intro a ha
          rcases List.mem_cons.mp ha with rfl | ha'
          · exact ⟨y, List.mem_cons_self .., hx⟩
          · obtain ⟨b, hb, hfb⟩ := ih1 a ha'
            exact ⟨b, List.mem_cons_of_mem y hb, hfb⟩
        · intro b hb
          rcases List.mem_cons.mp hb with rfl | hb'
          · exact ⟨x, List.mem_cons_self .., hx⟩
          · obtain ⟨a, ha, hfa⟩ := ih2 b hb'
            exact ⟨a, List.mem_cons_of_mem x ha, hfa⟩

private theorem selfJoinPred_spec {wl : Nat} {nn : NonNullCols} {ks : KeySet} {p : Pred}
    {t : Table} {matched : List Nat}
    (hw : ∀ a ∈ t, a.length = wl)
    (hnn : nn.holds t)
    (hks : ks.holds t)
    (hmap : (splitConjuncts p).mapM (selfEqCol wl nn) = some matched)
    (hkey : ks.any (fun cols => cols.all (matched.contains ·)) = true) :
    t.Nodup ∧ ∀ a ∈ t, ∀ b ∈ t, test p (a ++ b) = true ↔ b = a := by
  obtain ⟨hmap_l, hmap_r⟩ := mapM_eq_some_mem hmap
  rcases List.any_eq_true.mp hkey with ⟨cols, hcols_mem, hcols_all⟩
  have hsk : StrictKey t cols := hks cols hcols_mem
  refine ⟨hsk.nodup, ?_⟩
  intro a ha b hb
  constructor
  · intro ht
    have hcols_eq : cols.map (Row.atCol a) = cols.map (Row.atCol b) := by
      apply List.map_congr_left
      intro c hc
      have hc_matched : c ∈ matched :=
        List.contains_iff_mem.mp (List.all_eq_true.mp hcols_all c hc)
      obtain ⟨q, hq_mem, hq_eq⟩ := hmap_r c hc_matched
      have htq : test q (a ++ b) = true := test_of_mem_splitConjuncts ht hq_mem
      exact (selfEqCol_iff hq_eq hnn ha (hw a ha)).mp htq
    exact (hsk.determines ha hb hcols_eq).symm
  · rintro rfl
    rw [test_iff_forall_splitConjuncts]
    intro q hq
    obtain ⟨c, _, hqc⟩ := hmap_l q hq
    exact (selfEqCol_iff hqc hnn hb (hw b hb)).mpr rfl

private theorem filter_eq_singleton_of_nodup_iff {t : Table} {a : Row} {f : Row → Bool}
    (hnd : t.Nodup) (ha : a ∈ t) (hiff : ∀ b ∈ t, f b = true ↔ b = a) :
    t.filter f = [a] := by
  have hsub : ∀ xs : Table, xs.Nodup → (∀ x ∈ xs, f x = true ↔ x = a) →
      (a ∈ xs → xs.filter f = [a]) ∧ (a ∉ xs → xs.filter f = []) := by
    intro xs hxs hfx
    induction xs with
    | nil => simp
    | cons x rest ih =>
      rcases List.nodup_cons.mp hxs with ⟨hxnot, hrest_nd⟩
      obtain ⟨ih_in, ih_out⟩ := ih hrest_nd (fun y hy => hfx y (List.mem_cons_of_mem x hy))
      constructor
      · intro hain
        rcases List.mem_cons.mp hain with rfl | harest
        · have ht : f a = true := (hfx a (List.mem_cons_self ..)).mpr rfl
          simp [List.filter_cons, ht, ih_out hxnot]
        · have hne : x ≠ a := fun heq => hxnot (heq ▸ harest)
          have hf : f x = false := by
            cases hv : f x
            · rfl
            · exact absurd ((hfx x (List.mem_cons_self ..)).mp hv) hne
          simp [List.filter_cons, hf, ih_in harest]
      · intro hanot
        have hne : x ≠ a := fun heq => hanot (heq ▸ List.mem_cons_self ..)
        have hanot' : a ∉ rest := fun h => hanot (List.mem_cons_of_mem x h)
        have hf : f x = false := by
          cases hv : f x
          · rfl
          · exact absurd ((hfx x (List.mem_cons_self ..)).mp hv) hne
        simp [List.filter_cons, hf, ih_out hanot']
  exact (hsub t hnd hiff).1 ha

private theorem map_project_dup_eq {wl : Nat} {t : Table} (hw : ∀ a ∈ t, a.length = wl) :
    t.map (SummonDB.project (identityExprs wl ++ identityExprs wl)) =
      t.map (fun a => a ++ a) := by
  apply List.map_congr_left
  intro a ha
  have hlen : a.length = wl := hw a ha
  unfold SummonDB.project
  rw [List.map_append, ← hlen]
  exact congrArg₂ (· ++ ·) (project_identityExprs a) (project_identityExprs a)

private theorem unmatched_eq_nil_of_refl {p : Pred} {t : Table} {w : Nat}
    (hrefl : ∀ b ∈ t, test p (b ++ b) = true) :
    (t.filter fun b => !(t.any fun a => test p (a ++ b))).map
      (List.replicate w Cell.null ++ ·) = [] := by
  have hfilt : (t.filter fun b => !(t.any fun a => test p (a ++ b))) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro b hb
    have hany : (t.any fun a => test p (a ++ b)) = true :=
      List.any_eq_true.mpr ⟨b, hb, hrefl b hb⟩
    simp [hany]
  simp [hfilt]

/-- Exact order- and multiplicity-preserving self-join elimination for all concatenating join
kinds (`.inner`, `.left`, `.right`, `.full`). -/
theorem selfJoin_elim {k : JoinKind} {wl : Nat} {p : Pred} {t : Table}
    (hk : k = .inner ∨ (∃ rw, k = .left rw) ∨ (∃ lw, k = .right lw) ∨ (∃ lw rw, k = .full lw rw))
    (hw : ∀ a ∈ t, a.length = wl)
    (hnd : t.Nodup)
    (hiff : ∀ a ∈ t, ∀ b ∈ t, test p (a ++ b) = true ↔ b = a) :
    joinRows k p t t none =
      t.map (SummonDB.project (identityExprs wl ++ identityExprs wl)) := by
  rw [map_project_dup_eq hw]
  have hfilt : ∀ a ∈ t, (t.filter fun b => test p (a ++ b)) = [a] := fun a ha =>
    filter_eq_singleton_of_nodup_iff hnd ha (hiff a ha)
  have hrefl : ∀ b ∈ t, test p (b ++ b) = true := fun b hb => (hiff b hb b hb).mpr rfl
  have hflat : ∀ (w : Option Nat),
      t.flatMap (fun a => extend a w (limitRows none (t.filter fun b => test p (a ++ b)))) =
        t.map (fun a => a ++ a) := by
    intro w
    have hgo : ∀ xs : Table, (∀ a ∈ xs, a ∈ t) →
        xs.flatMap (fun a => extend a w (limitRows none (t.filter fun b => test p (a ++ b)))) =
          xs.map (fun a => a ++ a) := by
      intro xs hxs
      induction xs with
      | nil => rfl
      | cons a tl ih =>
        have ha : a ∈ t := hxs a (List.mem_cons_self ..)
        simp only [List.flatMap_cons, List.map_cons, limitRows, hfilt a ha, extend,
          List.map_cons, List.map_nil, List.singleton_append]
        exact congrArg ((a ++ a) :: ·) (ih fun x hx => hxs x (List.mem_cons_of_mem a hx))
    exact hgo t (fun _ h => h)
  rcases hk with rfl | ⟨rw, rfl⟩ | ⟨lw, rfl⟩ | ⟨lw, rw, rfl⟩
  · have hinner : joinRows .inner p t t none =
        t.flatMap fun a => extend a none (limitRows none (t.filter fun b => test p (a ++ b))) := by
      simp only [joinRows, limitRows, extend, List.filter_flatMap, List.filter_map]; rfl
    rw [hinner]
    exact hflat none
  · simp only [joinRows]
    exact hflat (some rw)
  · simp only [joinRows, unmatched_eq_nil_of_refl hrefl, List.append_nil]
    exact hflat none
  · simp only [joinRows, unmatched_eq_nil_of_refl hrefl, List.append_nil]
    exact hflat (some rw)

/-- Check whether `.join k p i j` in graph `g` is a certified unique non-null self-join,
returning the certified input row width `wl` when eligible. -/
def selfJoinEligible (g : Graph) (k : JoinKind) (p : Pred) (i j : Nat) : Option Nat :=
  if i != j then none
  else match k with
    | .inner | .left _ | .right _ | .full _ _ =>
      let facts := read (tabulate (fusedFactsProperty TableConstraints.none).derive g) i
      match facts.2.1 with
      | none => none
      | some wl =>
        let nn := facts.2.2.2.2.nonNull
        let ks := facts.2.2.2.2.keys
        match (splitConjuncts p).mapM (selfEqCol wl nn) with
        | none => none
        | some matched =>
          if ks.any (fun cols => cols.all (matched.contains ·)) then some wl else none
    | .semi | .anti => none

/-- Certified expansion eliminating an equality self-join of a shared certified unique non-null
input and reconstructing the concatenated row via projection. -/
def selfJoinElimExpansion : Expansion where
  apply g n := match n with
    | .join k p i j =>
      match selfJoinEligible g k p i j with
      | some wl => .keep (.project (identityExprs wl ++ identityExprs wl) i)
      | none => .keep n
    | _ => .keep n
  sound := by
    intro db g n
    cases n with
    | join k p i j =>
      dsimp only
      cases helig : selfJoinEligible g k p i j with
      | none => rfl
      | some wl =>
        simp only [Replacement.result, Replacement.keep, List.cons_append, List.nil_append,
          tables_cons, read_cons, Node.exec]
        unfold selfJoinEligible at helig
        split at helig
        · cases helig
        · rename_i hne
          have hij : i = j := by
            have : (i == j) = true := by simpa [bne] using hne
            exact eq_of_beq this
          subst hij
          have hfacts := (fusedFactsProperty TableConstraints.none).correct
            db (TableConstraints.holds_none db) g i
          set facts := read (tabulate (fusedFactsProperty TableConstraints.none).derive g) i
          have hW : rowWidthProperty.holds facts.2.1 (read (tables db g) i) := hfacts.2.1
          have hN : facts.2.2.2.2.nonNull.holds (read (tables db g) i) := hfacts.2.2.2.2.1
          have hK : facts.2.2.2.2.keys.holds (read (tables db g) i) := hfacts.2.2.2.2.2.1
          cases k with
          | semi | anti => cases helig
          | inner | left rw | right lw | full lw rw =>
            dsimp only at helig
            cases hw : facts.2.1 with
            | none => rw [hw] at helig; cases helig
            | some w =>
              rw [hw] at helig
              dsimp only at helig
              cases hmap : (splitConjuncts p).mapM (selfEqCol w facts.2.2.2.2.nonNull) with
              | none => rw [hmap] at helig; cases helig
              | some matched =>
                rw [hmap] at helig
                dsimp only at helig
                split at helig
                · rename_i hkey
                  simp only [Option.some.injEq] at helig
                  subst helig
                  have hwidth : ∀ a ∈ read (tables db g) i, a.length = w := hW w hw
                  obtain ⟨hnd, hiff⟩ := selfJoinPred_spec hwidth hN hK hmap hkey
                  exact (selfJoin_elim
                    (by first | exact Or.inl rfl
                              | exact Or.inr (Or.inl ⟨_, rfl⟩)
                              | exact Or.inr (Or.inr (Or.inl ⟨_, rfl⟩))
                              | exact Or.inr (Or.inr (Or.inr ⟨_, _, rfl⟩)))
                    hwidth hnd hiff).symm
                · cases helig
    | _ => rfl

/-- Certified exploration rule for `join.elim-self` at priority 45. -/
def SelfTopicRule : Rule :=
  .ofExpansion
    ⟨"join.elim-self", "join", [.explore], 45,
      fun
        | .join .inner .. | .join (.left _) .. | .join (.right _) .. | .join (.full _ _) .. => true
        | _ => false⟩
    selfJoinElimExpansion

end SummonDB.DAG
