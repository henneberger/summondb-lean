import SummonDB.DAG.Equivalence.Heterogeneous

namespace SummonDB.DAG
/-- Unified executable conservative classifier: does node `n` preserve observation `obs`
across all its inputs? -/
def Node.preservesObs (obs : Observation) (n : Node) : Bool :=
  match obs with
  | .exact => true
  | .orderModuloTies _ =>
    match n with
    | .scan _ | .values _ _ | .tableFunctionScan _ | .exchange _ _ | .tableSpool _ => true
    | _ => false
  | .bag => n.preservesBag
  | .set => n.preservesSet

@[simp] theorem Node.preservesObs_exact (n : Node) :
    n.preservesObs .exact = true := rfl

@[simp] theorem Node.preservesObs_bag (n : Node) :
    n.preservesObs .bag = n.preservesBag := rfl

@[simp] theorem Node.preservesObs_set (n : Node) :
    n.preservesObs .set = n.preservesSet := rfl

theorem Node.preservesSet_implies_preservesBag {n : Node} (h : n.preservesSet = true) :
    n.preservesBag = true := by
  cases n <;> simp_all [Node.preservesSet, Node.preservesBag]

theorem Node.mapRefs_id (n : Node) : n.mapRefs id = n := by
  cases n <;> rfl

theorem Node.exec_obs_congr (db : DB) (obs : Observation) (n : Node)
    (hpres : n.preservesObs obs = true) (a b : Nat → Table)
    (hab : ∀ i ∈ n.refs, obs.Rel (a i) (b i)) :
    obs.Rel (n.exec db a) (n.exec db b) := by
  cases obs with
  | exact => exact Node.exec_exact_congr db n a b hab
  | orderModuloTies keys =>
    cases n with
    | scan _ | values _ _ | tableFunctionScan _ => exact OrderModuloTies.refl keys _
    | exchange _ i | tableSpool i => exact hab i (by simp [Node.refs])
    | filter _ _ | project _ _ | «calc» _ _ _ | join _ _ _ _ | aggregate _ _
    | sort _ _ _ _ | window _ _ | union _ _ _ | intersect _ _ _ | minus _ _ _
    | correlate _ _ _ _ _ | sortExchange _ _ _ | uncollect _ _ _ | snapshot _ _ _ _
    | repeatUnion _ _ _ | matchRows _ _ | asofJoin _ _ _ | tableModify _ _ _ =>
      simp [Node.preservesObs] at hpres
  | bag => exact Node.exec_bag_congr db n hpres a b hab
  | set => exact Node.exec_set_congr db n hpres a b hab

theorem Node.exec_relUnder_obs (P : DB → Prop) (obs : Observation) (n : Node)
    (hpres : n.preservesObs obs = true) (a b : Nat → DB → Table)
    (h : ∀ i ∈ n.refs, RelUnder P obs (a i) (b i)) :
    RelUnder P obs (fun db => n.exec db (fun i => a i db))
                   (fun db => n.exec db (fun i => b i db)) :=
  fun db hp => Node.exec_obs_congr db obs n hpres _ _ (fun i hi => h i hi db hp)

/-- Executable classifier for duplicate-eliminating nodes that upgrade `SetEq` inputs to `BagEq` output. -/
def Node.upgradesSetToBag : Node → Bool
  | .union false _ _ => true
  | .intersect false _ _ => true
  | .minus false _ _ => true
  | _ => false

theorem Node.exec_set_to_bag_congr (db : DB) (n : Node) (hup : n.upgradesSetToBag = true)
    (a b : Nat → Table) (hab : ∀ i ∈ n.refs, SetEq (a i) (b i)) :
    BagEq (n.exec db a) (n.exec db b) := by
  cases n with
  | union all i j =>
    cases all
    · exact setRows_false_set_to_bag (SetEq.append (hab i (by simp [Node.refs])) (hab j (by simp [Node.refs])))
    · simp [Node.upgradesSetToBag] at hup
  | intersect all i j =>
    cases all
    · exact intersect_distinct_set_to_bag (hab i (by simp [Node.refs])) (hab j (by simp [Node.refs]))
    · simp [Node.upgradesSetToBag] at hup
  | minus all i j =>
    cases all
    · exact minus_distinct_set_to_bag (hab i (by simp [Node.refs])) (hab j (by simp [Node.refs]))
    · simp [Node.upgradesSetToBag] at hup
  | scan _ | values _ _ | tableFunctionScan _ | filter _ _ | project _ _ | «calc» _ _ _
  | join _ _ _ _ | aggregate _ _ | sort _ _ _ _ | window _ _ | correlate _ _ _ _ _
  | exchange _ _ | sortExchange _ _ _ | uncollect _ _ _ | snapshot _ _ _ _
  | repeatUnion _ _ _ | tableSpool _ | matchRows _ _ | asofJoin _ _ _ | tableModify _ _ _ =>
    simp [Node.upgradesSetToBag] at hup

theorem Node.exec_relUnder_set_to_bag (P : DB → Prop) (n : Node) (hup : n.upgradesSetToBag = true)
    (a b : Nat → DB → Table) (h : ∀ i ∈ n.refs, RelUnder P .set (a i) (b i)) :
    RelUnder P .bag (fun db => n.exec db (fun i => a i db))
                    (fun db => n.exec db (fun i => b i db)) :=
  fun db hp => Node.exec_set_to_bag_congr db n hup _ _ (fun i hi => h i hi db hp)

/-- `tableModify _ (.update _ _) _` upgrades a `BagEq` input delta to `ExactEq` output. -/
theorem Node.exec_relUnder_update_bag_to_exact (P : DB → Prop) (s : String) (p : Pred)
    (es : List Expr) (i : Nat) (a b : Nat → DB → Table)
    (h : RelUnder P .bag (a i) (b i)) :
    RelUnder P .exact
      (fun db => (Node.tableModify s (.update p es) i).exec db (fun j => a j db))
      (fun db => (Node.tableModify s (.update p es) i).exec db (fun j => b j db)) := by
  intro db hp
  exact updateRows_bag_right_exact (test p) (SummonDB.project es) (db s) (h db hp)

/-! ## 4. Compositional Consumer Propagation (Black-Box and White-Box DAG Contexts) -/

/-- Attach a consumer node `n` whose references index into the ordered outputs of `m`,
exposing the consumer as the new head output `0` while keeping all prior outputs. -/
def MultiRoot.addConsumer (m : MultiRoot) (n : Node) : MultiRoot :=
  let node := n.mapRefs (fun k => m.roots.getD k 0)
  ⟨node :: m.graph, 0 :: m.roots.map (· + 1)⟩

/-- Attach a consumer node `n` whose references index into the ordered outputs of `m`,
returning a single-root plan for the consumer output. -/
def MultiRoot.applyConsumer (m : MultiRoot) (n : Node) : MultiRoot :=
  let node := n.mapRefs (fun k => m.roots.getD k 0)
  ⟨node :: m.graph, [0]⟩

theorem MultiRoot.addConsumer_output_zero (m : MultiRoot) (n : Node) (db : DB)
    (hrefs : ∀ k ∈ n.refs, k < m.roots.length) :
    (m.addConsumer n).output 0 db = n.exec db (fun k => m.output k db) := by
  change (n.mapRefs (fun k => m.roots.getD k 0)).exec db (read (tables db m.graph)) = _
  rw [mapRefs_exec]
  apply exec_congr
  intro k hk
  have hlt := hrefs k hk
  simp only [Function.comp_def, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt,
    Option.getD_some]
  exact (m.output_eq_read_root hlt db).symm

theorem MultiRoot.addConsumer_output_succ (m : MultiRoot) (n : Node) (k : Nat) (db : DB) :
    (m.addConsumer n).output (k + 1) db = m.output k db := by
  by_cases hk : k < m.roots.length
  · have hks : k + 1 < (m.addConsumer n).roots.length := by
      simp only [MultiRoot.addConsumer, List.length_cons, List.length_map]
      omega
    rw [(m.addConsumer n).output_eq_read_root hks db, m.output_eq_read_root hk db]
    simp [MultiRoot.addConsumer, tables_cons, read_cons]
  · have hge : m.roots.length ≤ k := Nat.le_of_not_lt hk
    have hges : (m.addConsumer n).roots.length ≤ k + 1 := by
      simp only [MultiRoot.addConsumer, List.length_cons, List.length_map]
      omega
    rw [(m.addConsumer n).output_eq_default_of_ge hges db, m.output_eq_default_of_ge hge db]

theorem MultiRoot.applyConsumer_output_zero (m : MultiRoot) (n : Node) (db : DB)
    (hrefs : ∀ k ∈ n.refs, k < m.roots.length) :
    (m.applyConsumer n).output 0 db = n.exec db (fun k => m.output k db) :=
  m.addConsumer_output_zero n db hrefs

/-- Black-box compositional propagation: attaching a compatible consumer node preserves
`Refines P obs` across structurally distinct `MultiRoot` plans. -/
theorem Refines.addConsumer {P : DB → Prop} {obs : Observation} {a b : MultiRoot}
    (h : Refines P obs a b) (n : Node) (hpres : n.preservesObs obs = true)
    (hrefs : ∀ k ∈ n.refs, k < a.roots.length) :
    Refines P obs (a.addConsumer n) (b.addConsumer n) := by
  have hrefs_b : ∀ k ∈ n.refs, k < b.roots.length := fun k hk => h.1 ▸ hrefs k hk
  refine ⟨by simp [MultiRoot.addConsumer, h.1], fun k hk db hp => ?_⟩
  cases k with
  | zero =>
    rw [a.addConsumer_output_zero n db hrefs, b.addConsumer_output_zero n db hrefs_b]
    exact Node.exec_obs_congr db obs n hpres _ _ (fun j hj => h.2 j (hrefs j hj) db hp)
  | succ k =>
    simp only [MultiRoot.addConsumer, List.length_cons, List.length_map] at hk
    rw [a.addConsumer_output_succ n k db, b.addConsumer_output_succ n k db]
    exact h.2 k (by omega) db hp

theorem Refines.applyConsumer {P : DB → Prop} {obs : Observation} {a b : MultiRoot}
    (h : Refines P obs a b) (n : Node) (hpres : n.preservesObs obs = true)
    (hrefs : ∀ k ∈ n.refs, k < a.roots.length) :
    Refines P obs (a.applyConsumer n) (b.applyConsumer n) := by
  have hrefs_b : ∀ k ∈ n.refs, k < b.roots.length := fun k hk => h.1 ▸ hrefs k hk
  refine ⟨rfl, fun k hk db hp => ?_⟩
  simp only [MultiRoot.applyConsumer, List.length_singleton] at hk
  have : k = 0 := by omega
  subst this
  rw [a.applyConsumer_output_zero n db hrefs, b.applyConsumer_output_zero n db hrefs_b]
  exact Node.exec_obs_congr db obs n hpres _ _ (fun j hj => h.2 j (hrefs j hj) db hp)

/-- Bag propagation across any bag-preserving consumer node. -/
theorem Refines.addConsumer_bag {P : DB → Prop} {a b : MultiRoot}
    (h : Refines P .bag a b) (n : Node) (hpres : n.preservesBag = true)
    (hrefs : ∀ k ∈ n.refs, k < a.roots.length) :
    Refines P .bag (a.addConsumer n) (b.addConsumer n) :=
  h.addConsumer n hpres hrefs

/-- Set propagation across any set-preserving consumer node. -/
theorem Refines.addConsumer_set {P : DB → Prop} {a b : MultiRoot}
    (h : Refines P .set a b) (n : Node) (hpres : n.preservesSet = true)
    (hrefs : ∀ k ∈ n.refs, k < a.roots.length) :
    Refines P .set (a.addConsumer n) (b.addConsumer n) :=
  h.addConsumer n hpres hrefs

/-- Set-to-bag upgrade across a duplicate-eliminating consumer (`union false`, `intersect false`,
`minus false`): upgrades `Refines P .set` to `Refines P .bag`. -/
theorem Refines.applyConsumer_set_to_bag {P : DB → Prop} {a b : MultiRoot}
    (h : Refines P .set a b) (n : Node) (hup : n.upgradesSetToBag = true)
    (hrefs : ∀ k ∈ n.refs, k < a.roots.length) :
    Refines P .bag (a.applyConsumer n) (b.applyConsumer n) := by
  have hrefs_b : ∀ k ∈ n.refs, k < b.roots.length := fun k hk => h.1 ▸ hrefs k hk
  refine ⟨rfl, fun k hk db hp => ?_⟩
  simp only [MultiRoot.applyConsumer, List.length_singleton] at hk
  have : k = 0 := by omega
  subst this
  rw [a.applyConsumer_output_zero n db hrefs, b.applyConsumer_output_zero n db hrefs_b]
  exact Node.exec_set_to_bag_congr db n hup _ _ (fun j hj => h.2 j (hrefs j hj) db hp)

theorem Refines.addConsumer_set_to_bag {P : DB → Prop} {a b : MultiRoot}
    (h : Refines P .set a b) (n : Node) (hup : n.upgradesSetToBag = true)
    (hrefs : ∀ k ∈ n.refs, k < a.roots.length) :
    RefinesOutputs P (.bag :: List.replicate a.roots.length .set) (a.addConsumer n) (b.addConsumer n) := by
  have hrefs_b : ∀ k ∈ n.refs, k < b.roots.length := fun k hk => h.1 ▸ hrefs k hk
  refine ⟨by simp [MultiRoot.addConsumer], by simp [MultiRoot.addConsumer, h.1], fun k hk db hp => ?_⟩
  cases k with
  | zero =>
    simp only [List.getElem_cons_zero]
    rw [a.addConsumer_output_zero n db hrefs, b.addConsumer_output_zero n db hrefs_b]
    exact Node.exec_set_to_bag_congr db n hup _ _ (fun j hj => h.2 j (hrefs j hj) db hp)
  | succ k =>
    simp only [List.length_cons, List.length_replicate] at hk
    have hlt : k < a.roots.length := by omega
    simp only [List.getElem_cons_succ, List.getElem_replicate]
    rw [a.addConsumer_output_succ n k db, b.addConsumer_output_succ n k db]
    exact h.2 k hlt db hp


end SummonDB.DAG
