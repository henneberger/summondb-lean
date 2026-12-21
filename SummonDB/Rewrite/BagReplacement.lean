import SummonDB.DAG.BagReplacement
import SummonDB.Metadata.Properties.Keys
import SummonDB.Metadata.Schema.Soundness
import SummonDB.Metadata.Width
import SummonDB.Semantics.Laws.Order

namespace SummonDB.DAG

/-!
# Schema-Typed Bag Replacement with StrictKey-Covered Sort Preservation

Extends `BagExpansion` rebuilding to allow `.sort ks offset fetch i` whenever:
1. Input `i` has an inferred schema `si` with `si.sortable ks = true` (giving `KeysComparable`
   on every database conforming to `sources`), and
2. `ks` covers a certified `StrictKey` of input `i` (giving `KeyUniqueOn`).

Under these two conditions, `sortSlice_exact_of_keyUnique` upgrades `BagEq` on input `i` to
`ExactEq` (and hence `BagEq`) on the sorted/sliced output, yielding
`Refines (fun db => db.Conforms sources) .bag`.
-/

/-- Executable check that every column in `cols` appears among the sort keys `ks`. -/
def sortKeysCover (ks : List SortKey) (cols : List Nat) : Bool :=
  cols.all fun c => ks.any fun k => k.col == c

/-- Any `StrictKey` covered by `ks` certifies `KeyUniqueOn ks t`. -/
theorem StrictKey.toKeyUniqueOn {t : Table} {cols : List Nat} {ks : List SortKey}
    (hk : StrictKey t cols) (hcov : sortKeysCover ks cols = true) :
    KeyUniqueOn ks t := by
  intro a ha b hb hkt
  refine hk.determines ha hb ?_
  apply List.map_congr_left
  intro c hc
  have hany : ks.any (fun k => k.col == c) = true := List.all_eq_true.mp hcov c hc
  rcases List.any_eq_true.mp hany with ⟨k, hkmem, hkeq⟩
  have hcol : k.col = c := eq_of_beq hkeq
  rcases List.mem_iff_getElem.mp hkmem with ⟨idx, hidx, rfl⟩
  have hget := congrArg (fun l => l[idx]?) hkt
  simp only [keyTuple, List.getElem?_map, List.getElem?_eq_getElem hidx, Option.map_some,
    Option.some.injEq] at hget
  simpa [hcol] using hget

/-- `Schema.sortable` implies `KeysComparable` for all rows accepted by the schema. -/
theorem Schema.sortable_keysComparable {s : Schema} {ks : List SortKey}
    (hsort : s.sortable ks = true) :
    KeysComparable (fun r => s.accepts r = true) ks := by
  refine Schema.accepts_keysComparable s ks fun k hk => ?_
  have hany : s[k.col]?.any DataType.ordered = true := List.all_eq_true.mp hsort k hk
  cases hs : s[k.col]? with
  | none => simp [hs] at hany
  | some dt => simpa [hs] using hany

/-- Under `KeysComparable` and a `StrictKey` covered by `ks`, `orderRows ks` is bag-invariant
and produces exact equality. -/
theorem orderRows_eq_of_bagEq_strictKey {ks : List SortKey} {cols : List Nat} {t₁ t₂ : Table}
    (hc : KeysComparable (· ∈ t₂) ks) (hk : StrictKey t₂ cols)
    (hcov : sortKeysCover ks cols = true) (hp : BagEq t₁ t₂) :
    orderRows ks t₁ = orderRows ks t₂ :=
  (orderRows_bag_to_exact_of_keyUnique hc (hk.toKeyUniqueOn hcov) hp.symm).symm

/-- Under `KeysComparable` and a `StrictKey` covered by `ks`, any `SORT ... OFFSET ... LIMIT`
slice is bag-invariant and produces exact equality. -/
theorem sortSlice_eq_of_bagEq_strictKey {ks : List SortKey} (offset : Nat) (fetch : Option Nat)
    {cols : List Nat} {t₁ t₂ : Table}
    (hc : KeysComparable (· ∈ t₂) ks) (hk : StrictKey t₂ cols)
    (hcov : sortKeysCover ks cols = true) (hp : BagEq t₁ t₂) :
    limitRows fetch ((orderRows ks t₁).drop offset) =
    limitRows fetch ((orderRows ks t₂).drop offset) :=
  (sortSlice_exact_of_keyUnique offset fetch hc (hk.toKeyUniqueOn hcov) hp.symm).symm

/-- Coupled schema, row-width, and candidate-key property derived in a single bottom-up pass. -/
def typedWidthKeysProperty (sources : Schemas) : Property (Option Schema × Option Nat × KeySet) where
  derive get n :=
    (n.schema sources (fun i => (get i).1),
     rowWidthProperty.derive (fun i => (get i).2.1) n,
     keysStep TableConstraints.none (fun i => (get i).2.1) (fun _ => []) (fun i => (get i).2.2) n)
  requires db := db.Conforms sources
  holds entry t :=
    (∀ s, entry.1 = some s → t.Conforms s) ∧
    rowWidthProperty.holds entry.2.1 t ∧
    entry.2.2.holds t
  empty := ⟨(fun _ h => by cases h), rowWidthProperty.empty, (fun _ hc => by cases hc)⟩
  sound db hdb a b hab n :=
    ⟨fun _ hs => Node.schema_sound hdb (fun i s hi => (hab i).1 s hi) n hs,
     rowWidthProperty.sound db trivial _ b (fun i => (hab i).2.1) n,
     keysStep_sound TableConstraints.none db (TableConstraints.holds_none db)
       (fun i => (a i).2.1) (fun _ => []) (fun i => (a i).2.2) b
       (fun i => (hab i).2.1) (fun _ _ hc => nomatch hc) (fun i => (hab i).2.2) n⟩

/-- Executable check that node `n` preserves bag equivalence given input schemas and strict keys:
either `n.preservesBag` holds unconditionally, or `n` is a `.sort` whose sort keys are sortable
according to the input schema and cover a certified `StrictKey` of its input. -/
def nodeBagSafe (getS : Nat → Option Schema) (getK : Nat → KeySet) (n : Node) : Bool :=
  n.preservesBag || match n with
  | .sort ks _ _ i =>
    match getS i with
    | some si => si.sortable ks && (getK i).any (sortKeysCover ks)
    | none => false
  | _ => false

/-- Single-pass bottom-up check computing whether every node in `g` satisfies `nodeBagSafe`
alongside the tabulated `(Option Schema × Option Nat × KeySet)` entries. -/
def bagSafeAnalysis (sources : Schemas) :
    Graph → Bool × List (Option Schema × Option Nat × KeySet)
  | [] => (true, [])
  | n :: g =>
    let (ok, cache) := bagSafeAnalysis sources g
    let getS := fun i => (read cache i).1
    let getW := fun i => (read cache i).2.1
    let getK := fun i => (read cache i).2.2
    let entry := (n.schema sources getS,
      rowWidthProperty.derive getW n,
      keysStep TableConstraints.none getW (fun _ => []) getK n)
    (ok && nodeBagSafe getS getK n, entry :: cache)

private theorem bagSafeAnalysis_snd (sources : Schemas) (g : Graph) :
    (bagSafeAnalysis sources g).2 = tabulate (typedWidthKeysProperty sources).derive g := by
  induction g with
  | nil => rfl
  | cons n g ih =>
    rw [bagSafeAnalysis, tabulate, ← ih]
    rfl

theorem BagExpansion.correctTyped (r : BagExpansion) (sources : Schemas)
    (db : DB) (hdb : db.Conforms sources) (atId : Option Nat) (g : Graph)
    (hsafe : (bagSafeAnalysis sources g).1 = true) (i : Nat) :
    let b := r.rebuildGraph atId g
    BagEq (read (tables db b.graph) (b.translate i)) (read (tables db g) i) := by
  induction g generalizing i with
  | nil => exact BagEq.refl _
  | cons n g ih =>
    simp only [bagSafeAnalysis, Bool.and_eq_true] at hsafe
    obtain ⟨hok, hnode⟩ := hsafe
    let b := r.rebuildGraph atId g
    let node := n.mapRefs b.translate
    let a := if atId.all (· == g.length) then r.apply b.graph node else Replacement.keep node
    cases i with
    | succ i =>
      change BagEq (read (tables db (a.nodes ++ b.graph)) (b.translate i + a.nodes.length))
        (read (tables db g) i)
      rw [read_append db a.nodes b.graph (b.translate i)]
      exact ih hok i
    | zero =>
      change BagEq (a.result db b.graph) (n.exec db (read (tables db g)))
      have h1 : BagEq (a.result db b.graph) (node.exec db (read (tables db b.graph))) := by
        unfold a
        split
        · exact r.sound _ _ _
        · exact BagEq.refl _
      have h2 : node.exec db (read (tables db b.graph)) =
          n.exec db (fun j => read (tables db b.graph) (b.translate j)) := by
        unfold node
        rw [mapRefs_exec]
        rfl
      rw [h2] at h1
      refine BagEq.trans h1 ?_
      simp only [nodeBagSafe, Bool.or_eq_true] at hnode
      rcases hnode with hpres | hsortNode
      · exact Node.exec_bag_congr db n hpres _ _ (fun j _ => ih hok j)
      · cases n with
        | sort ks off fetch j =>
          dsimp only at hsortNode
          cases hsi : (read (bagSafeAnalysis sources g).2 j).1 with
          | none => simp [hsi] at hsortNode
          | some si =>
            simp only [hsi, Bool.and_eq_true] at hsortNode
            obtain ⟨hsortable, hany⟩ := hsortNode
            rcases List.any_eq_true.mp hany with ⟨cols, hcols, hcov⟩
            have htab := bagSafeAnalysis_snd sources g
            have hprop := Property.correct (typedWidthKeysProperty sources) db hdb g j
            rw [← htab] at hprop
            have hconf : (read (tables db g) j).Conforms si := hprop.1 si hsi
            have hsk : StrictKey (read (tables db g) j) cols := hprop.2.2 cols hcols
            have hc : KeysComparable (· ∈ read (tables db g) j) ks :=
              (Schema.sortable_keysComparable hsortable).mono (fun _ hr => hconf.mem hr)
            have heq := sortSlice_eq_of_bagEq_strictKey off fetch hc hsk hcov (ih hok j)
            change BagEq (limitRows fetch ((orderRows ks (read (tables db b.graph) (b.translate j))).drop off))
              (limitRows fetch ((orderRows ks (read (tables db g) j)).drop off))
            rw [heq]
            exact BagEq.refl _
        | _ => cases hsortNode

/-- Schema-typed rebuild using a `BagExpansion`: allows both unconditionally bag-preserving
nodes and `.sort ks offset fetch i` nodes whose sort keys are schema-sortable and cover a
certified `StrictKey` of input `i`. -/
def BagExpansion.rebuildTyped (r : BagExpansion) (sources : Schemas)
    (atId : Option Nat) (m : MultiRoot) : MultiRoot :=
  if (bagSafeAnalysis sources m.graph).1 then
    let b := r.rebuildGraph atId m.graph
    ⟨b.graph, m.roots.map b.translate⟩
  else m

theorem BagExpansion.rebuildTyped_refines (r : BagExpansion) (sources : Schemas)
    (atId : Option Nat) (m : MultiRoot) :
    Refines (fun db => db.Conforms sources) .bag (r.rebuildTyped sources atId m) m := by
  unfold rebuildTyped
  split
  · next hsafe =>
    refine Refines.of_roots_rel (by simp) fun k ha hb db hdb => ?_
    simp only [List.getElem_map]
    exact r.correctTyped sources db hdb atId m.graph hsafe m.roots[k]
  · exact Refines.refl _ _ _

/-- Multi-root pass preserving bag (multiset) equivalence across all conforming databases. -/
structure TypedBagPass (sources : Schemas) where
  name : String
  run : MultiRoot → MultiRoot
  preserves : ∀ m, Refines (fun db => db.Conforms sources) .bag (run m) m

def BagPass.toTyped (r : BagPass) (sources : Schemas) : TypedBagPass sources where
  name := r.name
  run := r.run
  preserves m := (r.preserves m).weaken_assumption (fun _ _ => trivial)

def BagExpansion.toTypedBagPass (r : BagExpansion) (sources : Schemas) (name : String)
    (atId : Option Nat := none) : TypedBagPass sources where
  name := name
  run := r.rebuildTyped sources atId
  preserves := r.rebuildTyped_refines sources atId

end SummonDB.DAG
