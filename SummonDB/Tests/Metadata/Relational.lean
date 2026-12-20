import SummonDB.Metadata.Cache.Constrained

namespace SummonDB.Tests.Metadata.Relational
open DAG

/-! ## Fixtures -/

private def textTy : DataType := .scalar .text

private def sources : Schemas
  | "orders" => some [.number, .number]       -- (order_id, cust_id)
  | "customers" => some [.number, textTy]     -- (cust_id, name)
  | "nullable_tbl" => some [.number, textTy]  -- (maybe_id, label)
  | _ => none

private def catalogDB : DB
  | "orders" => [[10, 1], [11, 2], [12, 1]]
  | "customers" => [[1, .scalar (.text "alice")], [2, .scalar (.text "bob")]]
  | "nullable_tbl" => [[.null, .scalar (.text "a")], [.null, .scalar (.text "b")]]
  | _ => []

private def catalogConstraints : TableConstraints where
  bounds
    | "orders" => CardBound.exact 3
    | "customers" => CardBound.exact 2
    | _ => CardBound.unknown
  nonNull
    | "orders" => [0, 1]
    | "customers" => [0]
    | _ => []
  keys
    | "orders" => [{ cols := [0], nullsNotDistinct := false }]
    | "customers" => [{ cols := [0], nullsNotDistinct := false }]
    -- Nullable UNIQUE (nullsNotDistinct = false) without NOT NULL: MUST NOT become StrictKey!
    | "nullable_tbl" => [{ cols := [0], nullsNotDistinct := false }]
    | _ => []
  fds
    | "customers" => [{ lhs := [0], rhs := 1 }]
    | _ => []

private theorem catalogConstraints_holds : catalogConstraints.holds catalogDB := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro name
    by_cases h1 : name = "orders"
    · subst h1; exact ⟨by decide, fun u hu => by cases hu; decide⟩
    · by_cases h2 : name = "customers"
      · subst h2; exact ⟨by decide, fun u hu => by cases hu; decide⟩
      · have hb : catalogConstraints.bounds name = CardBound.unknown := by
          simp [catalogConstraints, h1, h2]
        rw [hb]; exact CardBound.holds_unknown _
  · intro name c hc
    by_cases h1 : name = "orders"
    · subst h1
      simp only [catalogConstraints, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> (unfold NonNullOn; decide)
    · by_cases h2 : name = "customers"
      · subst h2
        simp only [catalogConstraints, List.mem_singleton] at hc
        subst hc; unfold NonNullOn; decide
      · simp [catalogConstraints, h1, h2] at hc
  · intro name ck hck
    by_cases h1 : name = "orders"
    · subst h1
      simp only [catalogConstraints, List.mem_singleton] at hck
      subst hck; unfold KeyValid StrictKey; decide
    · by_cases h2 : name = "customers"
      · subst h2
        simp only [catalogConstraints, List.mem_singleton] at hck
        subst hck; unfold KeyValid StrictKey; decide
      · by_cases h3 : name = "nullable_tbl"
        · subst h3
          simp only [catalogConstraints, List.mem_singleton] at hck
          subst hck; unfold KeyValid StrictKey; decide
        · simp [catalogConstraints, h1, h2, h3] at hck
  · intro name fd hfd
    by_cases h1 : name = "customers"
    · subst h1
      simp only [catalogConstraints, List.mem_singleton] at hfd
      subst hfd; unfold FunctionalDep.holds; decide
    · simp [catalogConstraints, h1] at hfd

/-! ## 1. Nullable Keys vs Non-Null Keys vs NULLS NOT DISTINCT -/

/-- Adversarial counterexample: standard SQL `UNIQUE` (`nullsNotDistinct = false`) allows
duplicate NULLs, so it satisfies `KeyValid` yet is NOT a `StrictKey` and does NOT imply `Nodup`. -/
theorem nullable_key_not_strict :
    let t : Table := [[.null], [.null]]
    KeyValid t [0] false ∧ ¬ StrictKey t [0] ∧ ¬ t.Nodup := by
  unfold KeyValid StrictKey; decide

private def nullablePlan : MultiRoot := .single [.scan "nullable_tbl"]
private def nullableCA := ConstrainedAnalysis.build sources catalogConstraints nullablePlan

-- Nullable UNIQUE key is NOT promoted to a StrictKey.
#guard nullableCA.keysAt 0 == []
#guard usableKey [] [0] false == false
-- Adding NOT NULL or NULLS NOT DISTINCT promotes it to a StrictKey.
#guard usableKey [0] [0] false == true
#guard usableKey [] [0] true == true

private def nndConstraints : TableConstraints :=
  TableConstraints.ofLists (keys := [("nullable_tbl", [{ cols := [0], nullsNotDistinct := true }])])
#guard (ConstrainedAnalysis.build sources nndConstraints nullablePlan).keysAt 0 == [[0]]

/-! ## 2. Conflicting Constraints vs Unconditional Analysis -/

/-- Conflicting cardinality bounds (`lower = 5, upper = some 2`) are unsatisfiable for every `db`. -/
theorem conflicting_card_bounds_unsat (db : DB) :
    ¬ (TableConstraints.ofLists (bounds := [("orders", CardBound.between 5 2)])).holds db := by
  intro h
  have hb := h.1 "orders"
  have heq : (TableConstraints.ofLists (bounds := [("orders", CardBound.between 5 2)])).bounds "orders" =
      CardBound.between 5 2 := by decide
  rw [heq] at hb
  have hle : (db "orders").length ≤ 2 := hb.2 2 rfl
  have hge : 5 ≤ (db "orders").length := hb.1
  omega

/-- Conflicting NOT NULL constraint on a table containing NULL is rejected by `TableConstraints.holds`. -/
theorem conflicting_nonNull_unsat :
    ¬ (TableConstraints.ofLists (nonNull := [("nullable_tbl", [0])])).holds catalogDB := by
  intro h
  have hnn := h.2.1 "nullable_tbl" 0 (by decide)
  exact hnn [.null, .scalar (.text "a")] (by decide) rfl

-- Unconditional `Analysis` ignores conflicting user constraints and remains sound for all `db`.
private def ordersUncond := Analysis.build sources (.single [.scan "nullable_tbl"])
#guard ordersUncond.nonNullAt 0 == []
#guard ordersUncond.keysAt 0 == []

/-! ## 3. Missing Sources -/

private def missingPlan : MultiRoot :=
  ⟨[.filter (.gt (.col 0) (.lit 0)) 0, .scan "missing_table", .values [.number] [[1], [2]]], [0, 2]⟩
private def missingA := Analysis.build sources missingPlan
private def missingCA := ConstrainedAnalysis.build sources catalogConstraints missingPlan

#guard missingA.validate == none
#guard missingCA.validate == none
#guard missingA.schemaAt 1 == none
-- Valid sibling node in the same DAG still derives certified facts!
#guard missingA.schemaAt 2 == some [.number]
#guard missingA.nonNullAt 2 == [0]
#guard missingA.keysAt 2 == [[0]]

/-! ## 4. Two Consumers with Different Projections (Shared Producer + Repeated Roots) -/

-- Shared `orders` scan feeds:
--   node 0: projection preserving key `[0]` at output position 1 (`[.col 1, .col 0]`)
--   node 1: projection dropping key `[0]` (`[.col 1]`)
--   root list: `[0, 1, 0]` (repeated root + two distinct consumers of shared producer node 2)
private def twoConsumers : MultiRoot :=
  ⟨[.project [.col 1, .col 0] 1,
    .project [.col 1] 0,
    .scan "orders"], [0, 1, 0]⟩

private def twoConsumersCA := ConstrainedAnalysis.build sources catalogConstraints twoConsumers

#guard twoConsumersCA.validate == some [[.number, .number], [.number], [.number, .number]]
-- Consumer 0 keeps the key at projected column 1 and both columns non-null.
#guard twoConsumersCA.keysAt 0 == [[1]]
#guard twoConsumersCA.nonNullAt 0 == [0, 1]
-- Consumer 1 drops the key column, so no key is derived, while non-null `[0]` is preserved.
#guard twoConsumersCA.keysAt 1 == []
#guard twoConsumersCA.nonNullAt 1 == [0]
-- Producer node 2 has key `[0]` and non-null `[0, 1]`.
#guard twoConsumersCA.keysAt 2 == [[0]]

theorem twoConsumers_consumer0_key :
    StrictKey (read (tables catalogDB twoConsumers.graph) 0) [1] :=
  twoConsumersCA.keysAt_sound catalogConstraints_holds 0 [1] (by decide)

theorem twoConsumers_consumer1_nonNull :
    NonNullOn (read (tables catalogDB twoConsumers.graph) 1) 0 :=
  twoConsumersCA.nonNullAt_sound catalogConstraints_holds 1 0 (by decide)

/-! ## 5. Empty but Typed Relation -/

private def emptyTyped : MultiRoot := .single [.values [.number, textTy] []]
private def emptyTypedA := Analysis.build sources emptyTyped

#guard emptyTypedA.validate == some [[.number, textTy]]
#guard emptyTypedA.cardAt 0 == CardBound.exact 0
#guard emptyTypedA.widthAt 0 == some 2
#guard emptyTypedA.nonNullAt 0 == [0, 1]
#guard emptyTypedA.keysAt 0 == [[]]
#guard emptyTypedA.nodupAt 0 == true

/-! ## 6. Equality Classes, Functional Dependencies, Match Bounds (09), and Schema Transport (06) -/

-- Transitive equality class: col 0 = col 1 ∧ col 1 = col 2
private def eqPlan : MultiRoot :=
  .single [.project [.col 0, .col 2, .col 0] 0,
           .filter (.and (.eq (.col 0) (.col 1)) (.eq (.col 1) (.col 2))) 0,
           .values [.number, .number, .number] [[1, 1, 1], [2, 2, 2]]]

private def eqA := Analysis.build sources eqPlan

#guard (eqA.eqClassesAt 1).equiv 0 2 == true
#guard (eqA.eqClassesAt 0).equiv 0 2 == true
#guard eqA.nonNullAt 1 == [0, 1, 2]
-- Functional dependencies: `[0] → 1` and `[1] → 2` at filter node 1.
#guard (eqA.fdsAt 1).contains ⟨[0], 1⟩
#guard (eqA.fdsAt 1).contains ⟨[1], 2⟩

theorem eqPlan_transitive_sound (db : DB) :
    ∀ r ∈ read (tables db eqPlan.graph) 1, Row.atCol r 0 = Row.atCol r 2 :=
  EqClasses.equiv_sound (eqA.eqClassesAt_sound db 1) (by decide)

-- Multiplicity evidence for Owner 09:
-- Left: `orders` (width 2, key [0]), Right: `customers` (key [0])
-- Join predicate: `orders.cust_id (col 1) = customers.cust_id (col 2)`
private def orderCustJoin : MultiRoot :=
  ⟨[.join (.left 2) (.eq (.col 1) (.col 2)) 0 1,
    .project [.col 0, .col 1] 1,  -- ensures width = some 2 for left side
    .scan "orders",
    .scan "customers"], [0]⟩

-- Note: in `orderCustJoin`, node 0 references offset 0 (node 1) and offset 1 (node 2) -- let's make offsets exact:
-- node 0: join (.left 2) (.eq (.col 1) (.col 2)) 0 2   (left = node 1, right = node 3)
-- node 1: project [.col 0, .col 1] 0                   (child = node 2 = orders)
-- node 2: scan "orders"
-- node 3: scan "customers"
private def orderCustJoinGraph : MultiRoot :=
  ⟨[.join (.left 2) (.eq (.col 1) (.col 2)) 0 2,
    .project [.col 0, .col 1] 0,
    .scan "orders",
    .scan "customers"], [0]⟩

private def orderCustCA := ConstrainedAnalysis.build sources catalogConstraints orderCustJoinGraph

#guard orderCustCA.validate == some [[.number, .number, .number, textTy]]
-- Certified at-most-one match on customers PK!
#guard orderCustCA.joinMatchBoundAt 1 3 (.eq (.col 1) (.col 2)) == .atMostOne
-- Left key [0] is preserved across the left outer join!
#guard orderCustCA.keysAt 0 == [[0]]
-- Negative control: joining on non-key column `customers.name` (col 3) is unbounded!
#guard orderCustCA.joinMatchBoundAt 1 3 (.eq (.col 1) (.col 3)) == .unbounded

theorem orderCustJoin_exact_left_cardinality :
    (read (tables catalogDB orderCustJoinGraph.graph) 0).length =
      (read (tables catalogDB orderCustJoinGraph.graph) 1).length :=
  leftJoin_length_eq_of_atMostOne
    (orderCustCA.joinMatchBoundAt_sound catalogConstraints_holds 1 3 (.eq (.col 1) (.col 2)) none (by decide))

-- Schema transport for Owner 06:
example :
    ((Lineage.projection [.col 1, .col 0]).predicate (.gt (.col 0) (.lit 0))).validFor [.number, .number] = true :=
  Lineage.projection_validFor (s := [.number, .number]) (s' := [.number, .number]) (by decide) (by decide)

/-! ## 7. Combined vs Independent Transfer Counts & Refresh vs Rebuild Measurements -/

-- Shared suffix of 6 nodes + changed prefix of 2 nodes (total length 8).
private def sharedSuffix : Graph :=
  [.filter (.gt (.col 0) (.lit 0)) 0,
   .project [.col 0, .col 1] 0,
   .sort [{ col := 0 }] 0 (some 10) 0,
   .tableSpool 0,
   .exchange .single 0,
   .values [.number, .number] [[1, 2], [3, 4]]]

private def beforeEdit : MultiRoot :=
  ⟨[.project [.col 1, .col 0] 0, .filter (.neg (.isNull (.col 1))) 0] ++ sharedSuffix, [0]⟩

private def afterEdit : MultiRoot :=
  ⟨[.project [.col 0] 0, .filter (.eq (.col 0) (.col 1)) 0] ++ sharedSuffix, [0]⟩

-- Combined fused pass: 8 node transfers vs 9 independent property passes (72 node transfers).
#guard Transfer.buildSteps beforeEdit.graph == 8
#guard Transfer.independentSteps 9 beforeEdit.graph == 72

-- Incremental refresh on changed prefix (2) + shared suffix (6): 2 transfers vs 8 for full rebuild.
#guard Transfer.sharedLength beforeEdit.graph afterEdit.graph == 6
#guard Transfer.refreshSteps beforeEdit.graph afterEdit.graph == 2
#guard Transfer.buildSteps afterEdit.graph == 8

private def aBefore := Analysis.build sources beforeEdit
private def aRefreshed := aBefore.refresh afterEdit
private def aRebuilt := Analysis.build sources afterEdit

-- Refreshed entries match full rebuild identically and reuse the 6-node suffix directly.
#guard aRefreshed.entries == aRebuilt.entries
#guard aRefreshed.entries.drop 2 == aBefore.entries.drop 2
#guard aRefreshed.nonNullAt 0 == [0]
#guard aRefreshed.keysAt 0 == [[0]]
#guard (aRefreshed.eqClassesAt 1).equiv 0 1 == true

-- Same refresh equivalence for `ConstrainedAnalysis`.
private def caBefore := ConstrainedAnalysis.build sources catalogConstraints beforeEdit
private def caRefreshed := caBefore.refresh afterEdit
#guard caRefreshed.entries == (ConstrainedAnalysis.build sources catalogConstraints afterEdit).entries
#guard caRefreshed.entries.drop 2 == caBefore.entries.drop 2

/-! ## 8. Shared Diamond (Cached vs Fresh), Outer Join Weakening, Grouping Keys, and Stale Declarations -/

-- Shared diamond: shared `orders` scan feeds (1) filtered/projected branch and (2) projected branch,
-- recombined via LEFT JOIN on `order_id`.
private def diamondPlan : MultiRoot :=
  ⟨[.join (.left 2) (.eq (.col 0) (.col 2)) 0 1,
    .project [.col 0, .col 1] 1,
    .filter (.gt (.col 0) (.lit 10)) 0,
    .scan "orders"], [0, 1, 2]⟩

private def diamondFreshA := Analysis.build sources diamondPlan
private def diamondCachedA := (Analysis.build sources (.single [.scan "orders"])).refreshReuse diamondPlan
private def diamondFreshCA := ConstrainedAnalysis.build sources catalogConstraints diamondPlan
private def diamondCachedCA :=
  (ConstrainedAnalysis.build sources catalogConstraints (.single [.scan "orders"])).refreshReuse diamondPlan

#guard diamondCachedA.entries == diamondFreshA.entries
#guard diamondCachedCA.entries == diamondFreshCA.entries
#guard diamondCachedCA.validate == diamondPlan.validate sources
#guard diamondCachedCA.keysAt 0 == [[0]]
#guard diamondCachedCA.nonNullAt 0 == [0, 1]
-- Right columns (2, 3) are NOT certified non-null across LEFT JOIN because unmatched rows NULL-pad!
#guard !(diamondCachedCA.nonNullAt 0).contains 2
#guard !(diamondCachedCA.nonNullAt 0).contains 3

-- Outer join with missing matches:
-- Left has rows [[1, 1], [2, 2]] (col 0 = col 1, non-null [0, 1], key [0], FD [0] → 1).
-- Right has row [[1, 1]] (col 0 = col 1, non-null [0, 1], key [0], FD [0] → 1).
-- Joining on col 0 = col 2 leaves left row [2, 2] unmatched → emits [2, 2, null, null].
private def outerLeftMissing : MultiRoot :=
  ⟨[.join (.left 2) (.eq (.col 0) (.col 2)) 0 1,
    .filter (.eq (.col 0) (.col 1)) 1,
    .filter (.eq (.col 0) (.col 1)) 1,
    .values [.number, .number] [[1, 1], [2, 2]],
    .values [.number, .number] [[1, 1]]], [0]⟩

private def outerLeftA := Analysis.build sources outerLeftMissing
private def outerLeftCached := (Analysis.build sources .empty).refreshReuse outerLeftMissing

#guard outerLeftCached.entries == outerLeftA.entries
-- Left-side nonNull, eqClasses, FDs, and key [0] (via atMostOne right key) are preserved!
#guard outerLeftA.nonNullAt 0 == [0, 1]
#guard (outerLeftA.keysAt 0).contains [0]
#guard !(outerLeftA.keysAt 0).contains [2]
#guard (outerLeftA.eqClassesAt 0).equiv 0 1 == true
#guard (outerLeftA.fdsAt 0).contains ⟨[0], 1⟩
-- Right-side nonNull and cross-join equality (col 0 = col 2) are weakened away!
#guard !(outerLeftA.nonNullAt 0).contains 2
#guard (outerLeftA.eqClassesAt 0).equiv 0 2 == false

/-- Concrete counterexample: in a LEFT OUTER JOIN with an unmatched left row,
right-side `NonNullOn` and join predicate equality `col 0 = col 2` FAIL on the NULL-padded output row. -/
theorem leftJoin_missing_match_breaks_right_nonNull_and_predEq :
    let out := read (tables catalogDB outerLeftMissing.graph) 0
    ¬ NonNullOn out 2 ∧ ∃ r ∈ out, Row.atCol r 0 ≠ Row.atCol r 2 := by
  refine ⟨?_, [2, 2, .null, .null], by decide, by decide⟩
  intro hnn
  exact hnn [2, 2, .null, .null] (by decide) rfl

-- Right outer join with missing left matches preserves right-side nonNull, eqClasses, FDs (shifted by wl=2)
-- while weakening left-side nonNull, eqClasses, FDs.
private def outerRightMissing : MultiRoot :=
  ⟨[.join (.right 2) (.eq (.col 0) (.col 2)) 0 1,
    .filter (.eq (.col 0) (.col 1)) 1,
    .filter (.eq (.col 0) (.col 1)) 1,
    .values [.number, .number] [[1, 1]],
    .values [.number, .number] [[1, 1], [2, 2]]], [0]⟩

private def outerRightA := Analysis.build sources outerRightMissing
#guard outerRightA.nonNullAt 0 == [2, 3]
#guard (outerRightA.eqClassesAt 0).equiv 2 3 == true
#guard (outerRightA.eqClassesAt 0).equiv 0 1 == false
#guard (outerRightA.fdsAt 0).contains ⟨[2], 3⟩
#guard !(outerRightA.fdsAt 0).contains ⟨[0], 1⟩

-- Full outer join weakens both sides.
private def outerFullMissing : MultiRoot :=
  ⟨[.join (.full 2 2) (.eq (.col 0) (.col 2)) 0 1,
    .filter (.eq (.col 0) (.col 1)) 1,
    .filter (.eq (.col 0) (.col 1)) 1,
    .values [.number, .number] [[1, 1], [2, 2]],
    .values [.number, .number] [[1, 1], [3, 3]]], [0]⟩

private def outerFullA := Analysis.build sources outerFullMissing
#guard outerFullA.nonNullAt 0 == []
#guard outerFullA.keysAt 0 == []
#guard outerFullA.eqClassesAt 0 == []
#guard outerFullA.fdsAt 0 == []

-- Grouping key preservation: single grouping set (`none` and `some [[0]]`) vs multiple grouping sets (`some [[0], []]`).
private def aggSingleNone : Grouping := { keys := [.col 0], sets := none, calls := [{ fn := .count }] }
private def aggSingleSome : Grouping := { keys := [.col 0], sets := some [[0]], calls := [{ fn := .count }] }
private def aggMultiSets : Grouping := { keys := [.col 0], sets := some [[0], []], calls := [{ fn := .count }] }

private def aggPlanSingleNone : MultiRoot := .single [.aggregate aggSingleNone 0, .values [.number] [[1], [.null]]]
private def aggPlanSingleSome : MultiRoot := .single [.aggregate aggSingleSome 0, .values [.number] [[1], [.null]]]
private def aggPlanMultiSets : MultiRoot := .single [.aggregate aggMultiSets 0, .values [.number] [[1], [.null]]]

#guard (Analysis.build sources aggPlanSingleNone).keysAt 0 == [[0]]
#guard (Analysis.build sources aggPlanSingleSome).keysAt 0 == [[0]]
#guard ((Analysis.build sources aggPlanSingleSome).fdsAt 0).contains ⟨[0], 1⟩
-- Multiple grouping sets must NOT certify `[0]` as a StrictKey!
#guard (Analysis.build sources aggPlanMultiSets).keysAt 0 == []

/-- Counterexample: `GROUPING SETS ((0), ())` over a table containing NULL produces duplicate
key tuples `[.null]` (one from group `[0]` and one from grand total `[]`), so `[0]` is NOT a `StrictKey`. -/
theorem multi_grouping_sets_breaks_strictKey :
    ¬ StrictKey (read (tables catalogDB aggPlanMultiSets.graph) 0) [0] := by
  unfold StrictKey; decide

-- Stale user declaration: declares `nullable_tbl` has NOT NULL col 0 and exact 1 row,
-- which is stale/false on `catalogDB` (which has 2 rows with NULL in col 0).
private def staleConstraints : TableConstraints :=
  TableConstraints.ofLists
    (bounds := [("nullable_tbl", CardBound.exact 1)])
    (nonNull := [("nullable_tbl", [0])])
    (keys := [("nullable_tbl", [{ cols := [0], nullsNotDistinct := false }])])

private def staleCached := (ConstrainedAnalysis.build sources staleConstraints .empty).refreshReuse nullablePlan
private def staleFresh := ConstrainedAnalysis.build sources staleConstraints nullablePlan

-- Cached and fresh agree on the derived entries under the stale declaration...
#guard staleCached.entries == staleFresh.entries
-- ...but the stale declaration fails `TableConstraints.holds catalogDB`, so no sound rewrite
-- can be discharged from the user declaration alone!
theorem stale_declaration_fails_holds : ¬ staleConstraints.holds catalogDB := by
  intro h
  have hnn := h.2.1 "nullable_tbl" 0 (by decide)
  exact hnn [.null, .scalar (.text "a")] (by decide) rfl

end SummonDB.Tests.Metadata.Relational
