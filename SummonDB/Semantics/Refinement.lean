import SummonDB.Semantics.Refinement.Operators

namespace SummonDB

/-! ## 6. Unified `DAG.Node` observation classifiers and compositional soundness -/

namespace DAG

/-- Executable conservative classifier for nodes whose `Node.exec` preserves `BagEq` on all inputs. -/
def Node.preservesBag : Node → Bool
  | .scan _ => true
  | .values _ _ => true
  | .tableFunctionScan _ => true
  | .filter _ _ => true
  | .project _ _ => true
  | .calc _ _ _ => true
  | .join _ _ _ _ => true
  | .aggregate _ _ => true
  | .sort _ offset fetch _ => offset == 0 && fetch.isNone
  | .window _ _ => false
  | .union _ _ _ => true
  | .intersect _ _ _ => true
  | .minus _ _ _ => true
  | .correlate _ _ fetch _ _ => fetch.isNone
  | .exchange _ _ => true
  | .sortExchange _ _ _ => true
  | .uncollect _ _ _ => true
  | .snapshot _ _ _ _ => true
  | .repeatUnion _ _ _ => true
  | .tableSpool _ => true
  | .matchRows _ _ => false
  | .asofJoin _ _ _ => false
  | .tableModify _ _ _ => true

/-- Executable conservative classifier for order-sensitive consumers (cannot be discharged by a bag proof alone). -/
def Node.orderSensitive (n : Node) : Bool := !n.preservesBag

/-- Executable conservative classifier for nodes whose `Node.exec` preserves `SetEq` on all inputs. -/
def Node.preservesSet : Node → Bool
  | .scan _ => true
  | .values _ _ => true
  | .tableFunctionScan _ => true
  | .filter _ _ => true
  | .project _ _ => true
  | .calc _ _ _ => true
  | .join _ _ _ _ => true
  | .aggregate _ _ => false
  | .sort _ offset fetch _ => offset == 0 && fetch.isNone
  | .window _ _ => false
  | .union _ _ _ => true
  | .intersect _ _ _ => true
  | .minus all _ _ => !all
  | .correlate _ _ fetch _ _ => fetch.isNone
  | .exchange _ _ => true
  | .sortExchange _ _ _ => true
  | .uncollect _ _ _ => true
  | .snapshot _ _ _ _ => true
  | .repeatUnion _ _ _ => false
  | .tableSpool _ => true
  | .matchRows _ _ => false
  | .asofJoin _ _ _ => false
  | .tableModify _ _ _ => false

theorem Node.exec_exact_congr (db : DB) (n : Node) (a b : Nat → Table)
    (h : ∀ i ∈ n.refs, ExactEq (a i) (b i)) :
    ExactEq (n.exec db a) (n.exec db b) :=
  exec_congr db n a b h

theorem Node.exec_bag_congr (db : DB) (n : Node) (hpres : n.preservesBag = true)
    (a b : Nat → Table) (hab : ∀ i ∈ n.refs, BagEq (a i) (b i)) :
    BagEq (n.exec db a) (n.exec db b) := by
  cases n with
  | scan _ | values _ _ | tableFunctionScan _ => exact BagEq.refl _
  | filter p i =>
    exact BagEq.filter (test p) (hab i (by simp [Node.refs]))
  | project es i =>
    exact BagEq.map (SummonDB.project es) (hab i (by simp [Node.refs]))
  | «calc» p es i =>
    exact BagEq.map (SummonDB.project es) (BagEq.filter (test p) (hab i (by simp [Node.refs])))
  | join k p i j =>
    exact joinRows_bag_congr k p (hab i (by simp [Node.refs])) (hab j (by simp [Node.refs]))
  | aggregate spec i =>
    exact Grouping.run_bag_congr spec (hab i (by simp [Node.refs]))
  | sort keys offset fetch i =>
    simp only [Node.preservesBag, Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at hpres
    rcases hpres with ⟨rfl, rfl⟩
    simp only [Node.exec, limitRows, List.drop_zero]
    exact orderRows_bag_congr keys (hab i (by simp [Node.refs]))
  | window _ _ => simp [Node.preservesBag] at hpres
  | union all i j =>
    exact setRows_bag_congr all (BagEq.append (hab i (by simp [Node.refs])) (hab j (by simp [Node.refs])))
  | intersect all i j =>
    exact matchBag_bag_congr true
      (setRows_bag_congr all (hab i (by simp [Node.refs])))
      (hab j (by simp [Node.refs]))
  | minus all i j =>
    exact matchBag_bag_congr false
      (setRows_bag_congr all (hab i (by simp [Node.refs])))
      (hab j (by simp [Node.refs]))
  | correlate k p fetch i j =>
    simp only [Node.preservesBag, Option.isNone_iff_eq_none] at hpres
    subst hpres
    exact joinRows_bag_congr k p (hab i (by simp [Node.refs])) (hab j (by simp [Node.refs]))
  | exchange _ i | tableSpool i =>
    exact hab i (by simp [Node.refs])
  | sortExchange _ keys i =>
    exact orderRows_bag_congr keys (hab i (by simp [Node.refs]))
  | uncollect c ord i =>
    exact uncollect_bag_congr c ord (hab i (by simp [Node.refs]))
  | snapshot _ _ _ i =>
    exact BagEq.filter _ (hab i (by simp [Node.refs]))
  | repeatUnion spec i j =>
    exact Iteration.run_bag_congr spec (hab i (by simp [Node.refs])) (hab j (by simp [Node.refs]))
  | matchRows _ _ | asofJoin _ _ _ => simp [Node.preservesBag] at hpres
  | tableModify s op i =>
    exact Modification.run_bag_congr op (db s) (hab i (by simp [Node.refs]))

theorem Node.exec_set_congr (db : DB) (n : Node) (hpres : n.preservesSet = true)
    (a b : Nat → Table) (hab : ∀ i ∈ n.refs, SetEq (a i) (b i)) :
    SetEq (n.exec db a) (n.exec db b) := by
  cases n with
  | scan _ | values _ _ | tableFunctionScan _ => exact SetEq.refl _
  | filter p i =>
    exact SetEq.filter (test p) (hab i (by simp [Node.refs]))
  | project es i =>
    exact SetEq.map (SummonDB.project es) (hab i (by simp [Node.refs]))
  | «calc» p es i =>
    exact SetEq.map (SummonDB.project es) (SetEq.filter (test p) (hab i (by simp [Node.refs])))
  | join k p i j =>
    exact joinRows_set_congr k p (hab i (by simp [Node.refs])) (hab j (by simp [Node.refs]))
  | aggregate _ _ | window _ _ | repeatUnion _ _ _ | matchRows _ _ | asofJoin _ _ _ | tableModify _ _ _ =>
    simp [Node.preservesSet] at hpres
  | sort keys offset fetch i =>
    simp only [Node.preservesSet, Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at hpres
    rcases hpres with ⟨rfl, rfl⟩
    simp only [Node.exec, limitRows, List.drop_zero]
    exact orderRows_set_congr keys (hab i (by simp [Node.refs]))
  | union all i j =>
    exact setRows_set_congr all (SetEq.append (hab i (by simp [Node.refs])) (hab j (by simp [Node.refs])))
  | intersect all i j =>
    exact intersect_set_congr
      (setRows_set_congr all (hab i (by simp [Node.refs])))
      (hab j (by simp [Node.refs]))
  | minus all i j =>
    cases all
    · exact (minus_distinct_set_to_bag (hab i (by simp [Node.refs])) (hab j (by simp [Node.refs]))).toSetEq
    · simp [Node.preservesSet] at hpres
  | correlate k p fetch i j =>
    simp only [Node.preservesSet, Option.isNone_iff_eq_none] at hpres
    subst hpres
    exact joinRows_set_congr k p (hab i (by simp [Node.refs])) (hab j (by simp [Node.refs]))
  | exchange _ i | tableSpool i =>
    exact hab i (by simp [Node.refs])
  | sortExchange _ keys i =>
    exact orderRows_set_congr keys (hab i (by simp [Node.refs]))
  | uncollect c ord i =>
    exact uncollect_set_congr c ord (hab i (by simp [Node.refs]))
  | snapshot _ _ _ i =>
    exact SetEq.filter _ (hab i (by simp [Node.refs]))

/-- Compositional lifting of `RelUnder P .exact` across any `Node.exec`. -/
theorem Node.exec_relUnder_exact (P : DB → Prop) (n : Node) (a b : Nat → DB → Table)
    (h : ∀ i ∈ n.refs, RelUnder P .exact (a i) (b i)) :
    RelUnder P .exact (fun db => n.exec db (fun i => a i db))
                      (fun db => n.exec db (fun i => b i db)) :=
  fun db hp => Node.exec_exact_congr db n _ _ (fun i hi => h i hi db hp)

/-- Compositional lifting of `RelUnder P .bag` across any bag-preserving `Node.exec`. -/
theorem Node.exec_relUnder_bag (P : DB → Prop) (n : Node) (hpres : n.preservesBag = true)
    (a b : Nat → DB → Table)
    (h : ∀ i ∈ n.refs, RelUnder P .bag (a i) (b i)) :
    RelUnder P .bag (fun db => n.exec db (fun i => a i db))
                    (fun db => n.exec db (fun i => b i db)) :=
  fun db hp => Node.exec_bag_congr db n hpres _ _ (fun i hi => h i hi db hp)

/-- Compositional lifting of `RelUnder P .set` across any set-preserving `Node.exec`. -/
theorem Node.exec_relUnder_set (P : DB → Prop) (n : Node) (hpres : n.preservesSet = true)
    (a b : Nat → DB → Table)
    (h : ∀ i ∈ n.refs, RelUnder P .set (a i) (b i)) :
    RelUnder P .set (fun db => n.exec db (fun i => a i db))
                    (fun db => n.exec db (fun i => b i db)) :=
  fun db hp => Node.exec_set_congr db n hpres _ _ (fun i hi => h i hi db hp)

/-! ## 7. Counterexamples: why bag/set proofs cannot discharge order-sensitive/bag-sensitive consumers -/

private def emptyDB : DB := fun _ => []

/-- `LIMIT 1` (`sort [] 0 (some 1)`) breaks even `SetEq` on `BagEq` inputs. -/
theorem sort_limit_not_bag_congr :
    ∃ (t₁ t₂ : Table),
      BagEq t₁ t₂ ∧
      ¬ SetEq ((Node.sort [] 0 (some 1) 0).exec emptyDB (fun _ => t₁))
              ((Node.sort [] 0 (some 1) 0).exec emptyDB (fun _ => t₂)) := by
  refine ⟨[[1], [2]], [[2], [1]], List.Perm.swap [2] [1] [], ?_⟩
  intro hset
  have hmem : ([1] : Row) ∈ ([[2]] : Table) :=
    (hset [1]).mp (by simp [Node.exec, orderRows, limitRows])
  revert hmem; decide

/-- Even sorted inputs equal under `OrderModuloTies` break `SetEq` under `SORT ... LIMIT`
    when the limit cuts across a tie boundary. -/
theorem sort_tied_limit_not_orderModuloTies_congr :
    ∃ (keys : List SortKey) (t₁ t₂ : Table),
      OrderModuloTies keys t₁ t₂ ∧
      ¬ SetEq ((Node.sort keys 0 (some 1) 0).exec emptyDB (fun _ => t₁))
              ((Node.sort keys 0 (some 1) 0).exec emptyDB (fun _ => t₂)) := by
  refine ⟨[{col := 0}], [[1, 10], [1, 20]], [[1, 20], [1, 10]],
    ⟨List.Perm.swap [1, 20] [1, 10] [], by decide⟩, ?_⟩
  intro hset
  have h1 : (Node.sort [{col := 0}] 0 (some 1) 0).exec emptyDB (fun _ => [[1, 10], [1, 20]]) =
      [[1, 10]] := by
    simp [Node.exec, orderRows, limitRows, List.mergeSort, compareRows, SortKey.compareRows,
      Row.atCol]
  have h2 : (Node.sort [{col := 0}] 0 (some 1) 0).exec emptyDB (fun _ => [[1, 20], [1, 10]]) =
      [[1, 20]] := by
    simp [Node.exec, orderRows, limitRows, List.mergeSort, compareRows, SortKey.compareRows,
      Row.atCol]
  rw [h1, h2] at hset
  have hmem : ([1, 10] : Row) ∈ ([[1, 20]] : Table) := (hset [1, 10]).mp (by simp)
  revert hmem; decide

/-- `OFFSET 1` (`sort [] 1 none`) breaks even `SetEq` on `BagEq` inputs. -/
theorem sort_offset_not_bag_congr :
    ∃ (t₁ t₂ : Table),
      BagEq t₁ t₂ ∧
      ¬ SetEq ((Node.sort [] 1 none 0).exec emptyDB (fun _ => t₁))
              ((Node.sort [] 1 none 0).exec emptyDB (fun _ => t₂)) := by
  refine ⟨[[1], [2]], [[2], [1]], List.Perm.swap [2] [1] [], ?_⟩
  intro hset
  have hmem : ([2] : Row) ∈ ([[1]] : Table) := (hset [2]).mp (by simp [Node.exec, orderRows, limitRows])
  revert hmem; decide

/-- `Window` with `rowNumber` breaks even `SetEq` on `BagEq` inputs. -/
theorem window_rowNumber_not_bag_congr :
    ∃ (t₁ t₂ : Table),
      BagEq t₁ t₂ ∧
      ¬ SetEq ((Node.window {functions := [.rowNumber]} 0).exec emptyDB (fun _ => t₁))
              ((Node.window {functions := [.rowNumber]} 0).exec emptyDB (fun _ => t₂)) := by
  refine ⟨[[1], [2]], [[2], [1]], List.Perm.swap [2] [1] [], ?_⟩
  intro hset
  have h1 : (Node.window {functions := [.rowNumber]} 0).exec emptyDB (fun _ => [[1], [2]]) =
      [[1, 1], [2, 2]] := by
    simp [Node.exec, Window.run, WindowFn.run, orderRows, List.eraseDups, List.eraseDups.loop]
    exact ⟨rfl, congrArg Cell.num (by rw [← Nat.cast_one, ← Nat.cast_add])⟩
  have h2 : (Node.window {functions := [.rowNumber]} 0).exec emptyDB (fun _ => [[2], [1]]) =
      [[2, 1], [1, 2]] := by
    simp [Node.exec, Window.run, WindowFn.run, orderRows, List.eraseDups, List.eraseDups.loop]
    exact ⟨rfl, congrArg Cell.num (by rw [← Nat.cast_one, ← Nat.cast_add])⟩
  rw [h1, h2] at hset
  have hmem : ([1, 1] : Row) ∈ ([[2, 1], [1, 2]] : Table) := (hset [1, 1]).mp (by simp)
  revert hmem; decide

/-- `Window` with `lag` breaks even `SetEq` on `BagEq` inputs. -/
theorem window_lag_not_bag_congr :
    ∃ (t₁ t₂ : Table),
      BagEq t₁ t₂ ∧
      ¬ SetEq ((Node.window {functions := [.lag 0 1 .null]} 0).exec emptyDB (fun _ => t₁))
              ((Node.window {functions := [.lag 0 1 .null]} 0).exec emptyDB (fun _ => t₂)) := by
  refine ⟨[[1], [2]], [[2], [1]], List.Perm.swap [2] [1] [], ?_⟩
  intro hset
  have h1 : (Node.window {functions := [.lag 0 1 .null]} 0).exec emptyDB (fun _ => [[1], [2]]) =
      [[1, .null], [2, 1]] := by decide
  have h2 : (Node.window {functions := [.lag 0 1 .null]} 0).exec emptyDB (fun _ => [[2], [1]]) =
      [[2, .null], [1, 2]] := by decide
  rw [h1, h2] at hset
  have hmem : ([1, .null] : Row) ∈ ([[2, .null], [1, 2]] : Table) := (hset [1, .null]).mp (by simp)
  revert hmem; decide

/-- `matchRows` observes contiguous input order and breaks `SetEq` on `BagEq` inputs. -/
theorem matchRows_not_bag_congr :
    ∃ (t₁ t₂ : Table),
      BagEq t₁ t₂ ∧
      ¬ SetEq ((Node.matchRows [.eq (.col 0) (.lit 1), .eq (.col 0) (.lit 2)] 0).exec emptyDB (fun _ => t₁))
              ((Node.matchRows [.eq (.col 0) (.lit 1), .eq (.col 0) (.lit 2)] 0).exec emptyDB (fun _ => t₂)) := by
  refine ⟨[[1], [2]], [[2], [1]], List.Perm.swap [2] [1] [], ?_⟩
  intro hset
  have h1 : (Node.matchRows [.eq (.col 0) (.lit 1), .eq (.col 0) (.lit 2)] 0).exec emptyDB (fun _ => [[1], [2]]) =
      [[1, 2]] := by decide
  have h2 : (Node.matchRows [.eq (.col 0) (.lit 1), .eq (.col 0) (.lit 2)] 0).exec emptyDB (fun _ => [[2], [1]]) =
      [] := by decide
  rw [h1, h2] at hset
  have hmem : ([1, 2] : Row) ∈ ([] : Table) := (hset [1, 2]).mp (by simp)
  cases hmem

/-- `asofJoin` breaks ties on `rightTime` using right-input order, violating `SetEq` on `BagEq` inputs. -/
theorem asofJoin_not_bag_congr :
    ∃ (r₁ r₂ : Table),
      BagEq r₁ r₂ ∧
      ¬ SetEq ((Node.asofJoin {condition := .const true, leftTime := 0, rightTime := 0} 0 1).exec
                emptyDB (fun i => if i == 0 then [[5]] else r₁))
              ((Node.asofJoin {condition := .const true, leftTime := 0, rightTime := 0} 0 1).exec
                emptyDB (fun i => if i == 0 then [[5]] else r₂)) := by
  refine ⟨[[3, 10], [3, 20]], [[3, 20], [3, 10]], List.Perm.swap [3, 20] [3, 10] [], ?_⟩
  intro hset
  have h1 : (Node.asofJoin {condition := .const true, leftTime := 0, rightTime := 0} 0 1).exec
      emptyDB (fun i => if i == 0 then [[5]] else [[3, 10], [3, 20]]) = [[5, 3, 10]] := by
    simp [Node.exec, AsOf.run, orderRows, List.mergeSort, compareRows, SortKey.compareRows,
      Row.atCol, Cell.compare?, extend, test, Pred.eval]
    rfl
  have h2 : (Node.asofJoin {condition := .const true, leftTime := 0, rightTime := 0} 0 1).exec
      emptyDB (fun i => if i == 0 then [[5]] else [[3, 20], [3, 10]]) = [[5, 3, 20]] := by
    simp [Node.exec, AsOf.run, orderRows, List.mergeSort, compareRows, SortKey.compareRows,
      Row.atCol, Cell.compare?, extend, test, Pred.eval]
    rfl
  rw [h1, h2] at hset
  have hmem : ([5, 3, 10] : Row) ∈ ([[5, 3, 20]] : Table) := (hset [5, 3, 10]).mp (by simp)
  revert hmem; decide

/-- Bounded `correlate` (`fetch = some 1`) breaks `SetEq` on `BagEq` right inputs. -/
theorem correlate_fetch_not_bag_congr :
    ∃ (r₁ r₂ : Table),
      BagEq r₁ r₂ ∧
      ¬ SetEq ((Node.correlate .inner (.const true) (some 1) 0 1).exec
                emptyDB (fun i => if i == 0 then [[0]] else r₁))
              ((Node.correlate .inner (.const true) (some 1) 0 1).exec
                emptyDB (fun i => if i == 0 then [[0]] else r₂)) := by
  refine ⟨[[1], [2]], [[2], [1]], List.Perm.swap [2] [1] [], ?_⟩
  intro hset
  have h1 : (Node.correlate .inner (.const true) (some 1) 0 1).exec
      emptyDB (fun i => if i == 0 then [[0]] else [[1], [2]]) = [[0, 1]] := by decide
  have h2 : (Node.correlate .inner (.const true) (some 1) 0 1).exec
      emptyDB (fun i => if i == 0 then [[0]] else [[2], [1]]) = [[0, 2]] := by decide
  rw [h1, h2] at hset
  have hmem : ([0, 1] : Row) ∈ ([[0, 2]] : Table) := (hset [0, 1]).mp (by simp)
  revert hmem; decide

/-- `MINUS ALL` (`minus true`) breaks `SetEq` on `SetEq` inputs, showing why a set proof
    cannot discharge a bag-sensitive consumer. -/
theorem minus_all_not_set_congr :
    ∃ (l₁ l₂ : Table),
      SetEq l₁ l₂ ∧
      ¬ SetEq ((Node.minus true 0 1).exec emptyDB (fun i => if i == 0 then l₁ else [[1]]))
              ((Node.minus true 0 1).exec emptyDB (fun i => if i == 0 then l₂ else [[1]])) := by
  refine ⟨[[1], [1]], [[1]], fun r => by simp, ?_⟩
  intro hset
  have h1 : (Node.minus true 0 1).exec emptyDB (fun i => if i == 0 then [[1], [1]] else [[1]]) =
      [[1]] := by decide
  have h2 : (Node.minus true 0 1).exec emptyDB (fun i => if i == 0 then [[1]] else [[1]]) =
      [] := by decide
  rw [h1, h2] at hset
  have hmem : ([1] : Row) ∈ ([] : Table) := (hset [1]).mp (by simp)
  cases hmem

/-- Even a bag-preserving operator like `filter` does NOT upgrade `BagEq` to `ExactEq`,
    so an outer exact-sequence consumer still requires an `ExactEq` proof. -/
theorem filter_bag_not_exact_congr :
    ∃ (t₁ t₂ : Table),
      BagEq t₁ t₂ ∧
      ¬ ExactEq ((Node.filter (.const true) 0).exec emptyDB (fun _ => t₁))
                ((Node.filter (.const true) 0).exec emptyDB (fun _ => t₂)) := by
  refine ⟨[[1], [2]], [[2], [1]], List.Perm.swap [2] [1] [], ?_⟩
  unfold ExactEq
  decide

end DAG

end SummonDB
