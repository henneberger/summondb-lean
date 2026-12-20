import SummonDB.Semantics.Typing.Operators
import SummonDB.Metadata.Schema.Inference
import SummonDB.Metadata.Properties.Core

namespace SummonDB

/-!
# Soundness of Schema Inference and DAG Property Instantiation

Proves:
1. `Cell.type_sound`, `Expr.type_sound`, `project_sound`, `WindowFn.type_sound`.
2. `DAG.Node.schema_sound` across all 22 `DAG.Node` constructors.
3. `DAG.schemaProperty` instantiating `DAG.Property (Option Schema)` and
   `DAG.schemaProperty_correct` via `DAG.Property.correct`.
-/

private theorem option_guard_eq_some {b : Bool} {u : Unit}
    (h : (guard (f := Option) (b = true) : Option Unit) = some u) : b = true := by
  cases b <;> simp [guard, failure] at h ⊢

private theorem option_guard_bind {α : Type} {b : Bool} {k : Unit → Option α} {y : α}
    (h : (guard (f := Option) (b = true) >>= k) = some y) : b = true ∧ k () = some y := by
  cases b with
  | false => simp [guard, failure] at h
  | true => simpa [guard, pure] using h

private def atomTypeSpec (xs : List Atom) : Option ScalarType := do
  let t := (xs.find? (· != .null)).map Atom.kind |>.getD .null
  guard (xs.all t.accepts)
  return t

private theorem atomTypeSpec_sound {xs : List Atom} {k : ScalarType}
    (h : atomTypeSpec xs = some k) :
    xs.all k.accepts = true := by
  unfold atomTypeSpec at h
  dsimp only at h
  obtain ⟨hall, hret⟩ := option_guard_bind h
  simp only [pure, Option.pure_def, Option.some.injEq] at hret
  subst hret
  exact hall

private theorem cell_array_type?_eq (xs : List Atom) :
    (Cell.array xs).type? = (atomTypeSpec xs).map DataType.array := rfl

private theorem cell_map_type?_eq (es : List (Atom × Atom)) :
    (Cell.map es).type? = (do
      return DataType.map (← atomTypeSpec (es.map Prod.fst)) (← atomTypeSpec (es.map Prod.snd))) := rfl

/-- If `Cell.type?` succeeds on a cell `x`, then the inferred `DataType` accepts `x`. -/
theorem Cell.type_sound {x : Cell} {t : DataType} (h : x.type? = some t) :
    t.accepts x = true := by
  cases x with
  | scalar a =>
    simp only [Cell.type?, Option.some.injEq] at h
    subst h
    exact DataType.accepts_scalar_self a
  | array xs =>
    rw [cell_array_type?_eq] at h
    rcases Option.map_eq_some'.mp h with ⟨k, hk, rfl⟩
    simp [DataType.accepts, atomTypeSpec_sound hk]
  | record fs =>
    simp only [Cell.type?, Option.some.injEq] at h
    subst h
    simp only [DataType.accepts, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.length_map,
      true_and, List.all_eq_true]
    right
    intro p hp
    rw [List.mem_iff_getElem] at hp
    rcases hp with ⟨i, hi, rfl⟩
    simp only [List.length_zip, List.length_map, Nat.min_self] at hi
    simp [ScalarType.accepts_self]
  | map es =>
    rw [cell_map_type?_eq] at h
    rcases Option.bind_eq_some_iff.mp h with ⟨k, hk, h⟩
    rcases Option.bind_eq_some_iff.mp h with ⟨v, hv, h⟩
    simp only [pure, Option.pure_def, Option.some.injEq] at h
    subst h
    have hka := List.all_eq_true.mp (atomTypeSpec_sound hk)
    have hva := List.all_eq_true.mp (atomTypeSpec_sound hv)
    simp only [DataType.accepts, Bool.or_eq_true, List.all_eq_true, Bool.and_eq_true]
    right
    intro e he
    exact ⟨hka e.1 (List.mem_map.mpr ⟨e, he, rfl⟩), hva e.2 (List.mem_map.mpr ⟨e, he, rfl⟩)⟩

/-- If `Expr.type?` succeeds under `s` and row `r` is accepted by `s`, the inferred type accepts `e.eval r`. -/
theorem Expr.type_sound {s : Schema} {e : Expr} {t : DataType} {r : Row}
    (hr : s.accepts r = true) (he : e.type? s = some t) :
    t.accepts (e.eval r) = true := by
  cases e with
  | col i =>
    simp only [Expr.type?] at he
    exact Schema.accepts_atCol hr he
  | lit v =>
    simp only [Expr.type?] at he
    exact Cell.type_sound he
  | abs a =>
    unfold Expr.type? at he
    rcases Option.bind_eq_some_iff.mp he with ⟨ta, _, he⟩
    obtain ⟨_, hret⟩ := option_guard_bind he
    simp only [pure, Option.pure_def, Option.some.injEq] at hret
    subst hret
    exact Cell.absolute_accepts_number (a.eval r)
  | add a b =>
    unfold Expr.type? at he
    rcases Option.bind_eq_some_iff.mp he with ⟨ta, _, he⟩
    rcases Option.bind_eq_some_iff.mp he with ⟨tb, _, he⟩
    obtain ⟨_, hret⟩ := option_guard_bind he
    simp only [pure, Option.pure_def, Option.some.injEq] at hret
    subst hret
    exact Cell.arith_accepts_number (· + ·) (a.eval r) (b.eval r)
  | call op a b =>
    unfold Expr.type? at he
    rcases Option.bind_eq_some_iff.mp he with ⟨_, _, he⟩
    rcases Option.bind_eq_some_iff.mp he with ⟨_, _, he⟩
    simp only [pure, Option.pure_def, Option.some.injEq] at he
    subst he
    simp only [Expr.eval, Builtin.eval, DataType.checked]
    split
    · assumption
    · exact DataType.accepts_null _
  | mul a b =>
    unfold Expr.type? at he
    rcases Option.bind_eq_some_iff.mp he with ⟨ta, _, he⟩
    rcases Option.bind_eq_some_iff.mp he with ⟨tb, _, he⟩
    obtain ⟨_, hret⟩ := option_guard_bind he
    simp only [pure, Option.pure_def, Option.some.injEq] at hret
    subst hret
    exact Cell.arith_accepts_number (· * ·) (a.eval r) (b.eval r)

/-- Row-level projection soundness: a well-typed projection maps accepted input rows to accepted output rows. -/
theorem project_sound {s s' : Schema} {es : List Expr} {r : Row}
    (hr : s.accepts r = true) (hes : es.mapM (Expr.type? s) = some s') :
    s'.accepts (project es r) = true :=
  Schema.accepts_map_of_mapM (fun _ _ he => Expr.type_sound hr he) hes

/-- Table-level projection soundness. -/
theorem Table.Conforms.project {s s' : Schema} {es : List Expr} {t : Table}
    (ht : t.Conforms s) (hes : es.mapM (Expr.type? s) = some s') :
    Table.Conforms (t.map (SummonDB.project es)) s' :=
  Table.Conforms.map fun _ hr => project_sound (ht.mem hr) hes

/-- Soundness of `WindowFn.type?` against `WindowFn.run` for conforming partition rows and current row. -/
theorem WindowFn.type_sound {s : Schema} {order : List SortKey} {wf : WindowFn} {t : DataType}
    {rows : Table} {r : Row} {i : Nat}
    (hrows : rows.Conforms s) (_hr : s.accepts r = true)
    (hwf : wf.type? s order = some t) :
    t.accepts (wf.run order rows r i) = true := by
  cases wf with
  | rowNumber =>
    simp only [WindowFn.type?, Option.some.injEq] at hwf
    subst hwf
    exact DataType.accepts_num _
  | rank =>
    simp only [WindowFn.type?, Option.some.injEq] at hwf
    subst hwf
    exact DataType.accepts_num _
  | denseRank =>
    simp only [WindowFn.type?, Option.some.injEq] at hwf
    subst hwf
    exact DataType.accepts_num _
  | lead c d v =>
    unfold WindowFn.type? at hwf
    rcases Option.bind_eq_some_iff.mp hwf with ⟨tc, hc, hwf⟩
    obtain ⟨hv, hret⟩ := option_guard_bind hwf
    simp only [pure, Option.pure_def, Option.some.injEq] at hret
    subst hret
    unfold WindowFn.run
    cases hrow : rows[i + d]? with
    | none => simpa [hrow] using hv
    | some x =>
      have hx : x ∈ rows := List.mem_of_getElem? hrow
      simpa [hrow] using Schema.accepts_atCol (hrows.mem hx) hc
  | lag c d v =>
    unfold WindowFn.type? at hwf
    rcases Option.bind_eq_some_iff.mp hwf with ⟨tc, hc, hwf⟩
    obtain ⟨hv, hret⟩ := option_guard_bind hwf
    simp only [pure, Option.pure_def, Option.some.injEq] at hret
    subst hret
    simp only [WindowFn.run]
    split
    · exact hv
    · cases hrow : rows[i - d]? with
      | none => simpa [hrow] using hv
      | some x =>
        have hx : x ∈ rows := List.mem_of_getElem? hrow
        simpa [hrow] using Schema.accepts_atCol (hrows.mem hx) hc
  | aggregate call frame =>
    unfold WindowFn.type? at hwf
    obtain ⟨_, hwf⟩ := option_guard_bind hwf
    dsimp only at hwf
    cases frame with
    | rows a b =>
      obtain ⟨_, hret⟩ := option_guard_bind hwf
      simp only [pure, Option.pure_def, Option.some.injEq] at hret
      subst hret
      exact AggCall.run_accepts_number call _
    | range a b =>
      obtain ⟨_, hwf⟩ := option_guard_bind hwf
      split at hwf
      · obtain ⟨_, hret⟩ := option_guard_bind hwf
        simp only [pure, Option.pure_def, Option.some.injEq] at hret
        subst hret
        exact AggCall.run_accepts_number call _
      · simp only [pure, Option.pure_def, Option.bind_eq_bind, Option.bind, Option.some.injEq] at hwf
        subst hwf
        exact AggCall.run_accepts_number call _

/-- Join schema output soundness for any `JoinKind` and `fetch`. -/
theorem JoinKind.output?_sound {k : JoinKind} {p : Pred} {ls rs out : Schema}
    {l r : Table} (fetch : Option Nat)
    (hl : l.Conforms ls) (hr : r.Conforms rs)
    (hout : k.output? ls rs p = some out) :
    (joinRows k p l r fetch).Conforms out := by
  unfold JoinKind.output? at hout
  obtain ⟨_, hout⟩ := option_guard_bind hout
  cases k with
  | inner =>
    rcases Option.bind_eq_some_iff.mp hout with ⟨_, _, hret⟩
    simp only [pure, Option.pure_def, Option.some.injEq] at hret
    subst hret
    exact Table.Conforms.joinRows_inner p fetch hl hr
  | semi =>
    simp only [pure, Option.pure_def, Option.some.injEq] at hout
    subst hout
    exact Table.Conforms.joinRows_semi p fetch hl
  | anti =>
    simp only [pure, Option.pure_def, Option.some.injEq] at hout
    subst hout
    exact Table.Conforms.joinRows_anti p fetch hl
  | left w =>
    rcases Option.bind_eq_some_iff.mp hout with ⟨u, hguard, hret⟩
    have hw := beq_iff_eq.mp (option_guard_eq_some hguard)
    simp only [pure, Option.pure_def, Option.some.injEq] at hret
    subst hret
    exact Table.Conforms.joinRows_left p fetch hl hr hw
  | right w =>
    rcases Option.bind_eq_some_iff.mp hout with ⟨u, hguard, hret⟩
    have hw := beq_iff_eq.mp (option_guard_eq_some hguard)
    simp only [pure, Option.pure_def, Option.some.injEq] at hret
    subst hret
    exact Table.Conforms.joinRows_right p fetch hl hr hw
  | full a b =>
    rcases Option.bind_eq_some_iff.mp hout with ⟨u, hguard, hret⟩
    have hw := option_guard_eq_some hguard
    simp only [Bool.and_eq_true, beq_iff_eq] at hw
    simp only [pure, Option.pure_def, Option.some.injEq] at hret
    subst hret
    exact Table.Conforms.joinRows_full p fetch hl hr hw.1 hw.2

namespace DAG

private theorem mapM_length_eq {α β : Type} {f : α → Option β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys → ys.length = xs.length
  | [], ys, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; rfl
  | x :: xs, ys, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def] at h
    rcases Option.bind_eq_some_iff.mp h with ⟨y, _, h⟩
    rcases Option.bind_eq_some_iff.mp h with ⟨rest, hxs, h⟩
    simp only [Option.some.injEq] at h
    subst h
    simp [mapM_length_eq hxs]

/-- Exhaustive per-node semantic type preservation: if `db` conforms to `sources` and every
successfully inferred input schema is respected by its input table, then `n.exec db` conforms
to `n.schema sources`. -/
theorem Node.schema_sound {db : DB} {sources : Schemas}
    (hdb : db.Conforms sources)
    {a : Nat → Option Schema} {b : Nat → Table}
    (hab : ∀ i s, a i = some s → (b i).Conforms s)
    (n : Node) {s : Schema} (hs : n.schema sources a = some s) :
    (n.exec db b).Conforms s := by
  cases n with
  | scan name =>
    exact hdb name s hs
  | values s' t =>
    unfold Node.schema at hs
    obtain ⟨hall, hret⟩ := option_guard_bind hs
    simp only [pure, Option.pure_def, Option.some.injEq] at hret
    subst hret
    exact hall
  | tableFunctionScan fn =>
    cases fn with
    | search q t =>
      simp only [Node.schema, Option.some.injEq] at hs
      subst hs
      exact TableFunction.run_conforms (.search q t)
    | series start stop step =>
      unfold Node.schema at hs
      obtain ⟨_, hret⟩ := option_guard_bind hs
      simp only [pure, Option.pure_def, Option.some.injEq] at hret
      subst hret
      exact TableFunction.run_conforms (.series start stop step)
  | project es i =>
    unfold Node.schema at hs
    rcases Option.bind_eq_some_iff.mp hs with ⟨si, hi, hes⟩
    exact Table.Conforms.project (hab i si hi) hes
  | «calc» p es i =>
    unfold Node.schema at hs
    rcases Option.bind_eq_some_iff.mp hs with ⟨si, hi, hs⟩
    obtain ⟨_, hes⟩ := option_guard_bind hs
    exact Table.Conforms.project (Table.Conforms.filter _ (hab i si hi)) hes
  | filter p i =>
    unfold Node.schema at hs
    rcases Option.bind_eq_some_iff.mp hs with ⟨si, hi, hs⟩
    obtain ⟨_, hret⟩ := option_guard_bind hs
    simp only [pure, Option.pure_def, Option.some.injEq] at hret
    subst hret
    exact Table.Conforms.filter _ (hab i si hi)
  | join k p i j =>
    unfold Node.schema at hs
    rcases Option.bind_eq_some_iff.mp hs with ⟨si, hi, hs⟩
    rcases Option.bind_eq_some_iff.mp hs with ⟨sj, hj, hout⟩
    exact JoinKind.output?_sound none (hab i si hi) (hab j sj hj) hout
  | correlate k p fetch i j =>
    unfold Node.schema at hs
    cases k with
    | right _ | full _ _ => cases hs
    | inner | semi | anti | left _ =>
      rcases Option.bind_eq_some_iff.mp hs with ⟨si, hi, hs⟩
      rcases Option.bind_eq_some_iff.mp hs with ⟨sj, hj, hout⟩
      exact JoinKind.output?_sound fetch (hab i si hi) (hab j sj hj) hout
  | window w i =>
    unfold Node.schema at hs
    rcases Option.bind_eq_some_iff.mp hs with ⟨si, hi, hs⟩
    obtain ⟨_, hs⟩ := option_guard_bind hs
    rcases Option.bind_eq_some_iff.mp hs with ⟨ws, hfns, hret⟩
    simp only [pure, Option.pure_def, Option.some.injEq] at hret
    subst hret
    exact Table.Conforms.window (hab i si hi) fun rows r idx hrows hr =>
      Schema.accepts_map_of_mapM (fun _ _ hwf => WindowFn.type_sound hrows hr hwf) hfns
  | aggregate spec i =>
    unfold Node.schema at hs
    rcases Option.bind_eq_some_iff.mp hs with ⟨si, hi, hs⟩
    rcases Option.bind_eq_some_iff.mp hs with ⟨ks, hkeys, hs⟩
    obtain ⟨_, hret⟩ := option_guard_bind hs
    simp only [pure, Option.pure_def, Option.some.injEq] at hret
    subst hret
    exact Table.Conforms.grouping (hab i si hi) (mapM_length_eq hkeys)
      (fun r hr => project_sound hr hkeys)
  | sort ks offset fetch i =>
    unfold Node.schema at hs
    rcases Option.bind_eq_some_iff.mp hs with ⟨si, hi, hs⟩
    obtain ⟨_, hret⟩ := option_guard_bind hs
    simp only [pure, Option.pure_def, Option.some.injEq] at hret
    subst hret
    exact Table.Conforms.limitRows fetch
      (Table.Conforms.drop offset (Table.Conforms.orderRows ks (hab i si hi)))
  | exchange d i =>
    unfold Node.schema at hs
    rcases Option.bind_eq_some_iff.mp hs with ⟨si, hi, hs⟩
    obtain ⟨_, hret⟩ := option_guard_bind hs
    simp only [pure, Option.pure_def, Option.some.injEq] at hret
    subst hret
    exact hab i si hi
  | sortExchange d ks i =>
    unfold Node.schema at hs
    rcases Option.bind_eq_some_iff.mp hs with ⟨si, hi, hs⟩
    obtain ⟨_, hret⟩ := option_guard_bind hs
    simp only [pure, Option.pure_def, Option.some.injEq] at hret
    subst hret
    exact Table.Conforms.orderRows ks (hab i si hi)
  | union all i j =>
    unfold Node.schema at hs
    rcases Option.bind_eq_some_iff.mp hs with ⟨si, hi, hs⟩
    rcases Option.bind_eq_some_iff.mp hs with ⟨sj, hj, hs⟩
    obtain ⟨heq, hret⟩ := option_guard_bind hs
    simp only [pure, Option.pure_def, Option.some.injEq] at hret
    subst hret
    have hss : si = sj := beq_iff_eq.mp heq
    subst hss
    exact Table.Conforms.setRows all (Table.Conforms.append (hab i si hi) (hab j si hj))
  | intersect all i j =>
    unfold Node.schema at hs
    rcases Option.bind_eq_some_iff.mp hs with ⟨si, hi, hs⟩
    rcases Option.bind_eq_some_iff.mp hs with ⟨sj, hj, hs⟩
    obtain ⟨_, hret⟩ := option_guard_bind hs
    simp only [pure, Option.pure_def, Option.some.injEq] at hret
    subst hret
    exact Table.Conforms.matchBag true (Table.Conforms.setRows all (hab i si hi))
  | minus all i j =>
    unfold Node.schema at hs
    rcases Option.bind_eq_some_iff.mp hs with ⟨si, hi, hs⟩
    rcases Option.bind_eq_some_iff.mp hs with ⟨sj, hj, hs⟩
    obtain ⟨_, hret⟩ := option_guard_bind hs
    simp only [pure, Option.pure_def, Option.some.injEq] at hret
    subst hret
    exact Table.Conforms.matchBag false (Table.Conforms.setRows all (hab i si hi))
  | uncollect c ord i =>
    unfold Node.schema at hs
    rcases Option.bind_eq_some_iff.mp hs with ⟨si, hi, hs⟩
    rcases Option.bind_eq_some_iff.mp hs with ⟨typ, hc, hs⟩
    cases typ with
    | array k =>
      simp only [pure, Option.pure_def, Option.some.injEq] at hs
      subst hs
      exact Table.Conforms.flatMap fun r hr =>
        Table.Conforms.unnest_array ((hab i si hi).mem hr) hc
    | map k v =>
      simp only [pure, Option.pure_def, Option.some.injEq] at hs
      subst hs
      exact Table.Conforms.flatMap fun r hr =>
        Table.Conforms.unnest_map ((hab i si hi).mem hr) hc
    | scalar _ | record _ => cases hs
  | snapshot colA colB t i =>
    unfold Node.schema at hs
    rcases Option.bind_eq_some_iff.mp hs with ⟨si, hi, hs⟩
    rcases Option.bind_eq_some_iff.mp hs with ⟨k, _, hs⟩
    obtain ⟨_, hret⟩ := option_guard_bind hs
    simp only [pure, Option.pure_def, Option.some.injEq] at hret
    subst hret
    exact Table.Conforms.filter _ (hab i si hi)
  | tableSpool i =>
    exact hab i s hs
  | matchRows ps i =>
    unfold Node.schema at hs
    rcases Option.bind_eq_some_iff.mp hs with ⟨si, hi, hs⟩
    obtain ⟨_, hret⟩ := option_guard_bind hs
    simp only [pure, Option.pure_def, Option.some.injEq] at hret
    subst hret
    exact Table.Conforms.matchSequence ps (hab i si hi)
  | repeatUnion spec i j =>
    unfold Node.schema at hs
    rcases Option.bind_eq_some_iff.mp hs with ⟨si, hi, hs⟩
    rcases Option.bind_eq_some_iff.mp hs with ⟨sj, hj, hs⟩
    obtain ⟨hguard, hret⟩ := option_guard_bind hs
    simp only [pure, Option.pure_def, Option.some.injEq] at hret
    subst hret
    simp only [Bool.and_eq_true, beq_iff_eq] at hguard
    exact Table.Conforms.iterateRows spec.all spec.limit (hab i si hi) fun delta hdelta =>
      Table.Conforms.project
        (Table.Conforms.joinRows_inner spec.condition none hdelta (hab j sj hj))
        hguard.2
  | asofJoin spec i j =>
    unfold Node.schema at hs
    rcases Option.bind_eq_some_iff.mp hs with ⟨si, hi, hs⟩
    rcases Option.bind_eq_some_iff.mp hs with ⟨sj, hj, hs⟩
    rcases Option.bind_eq_some_iff.mp hs with ⟨kt, _, hs⟩
    obtain ⟨_, hs⟩ := option_guard_bind hs
    obtain ⟨hguard2, hret⟩ := option_guard_bind hs
    simp only [pure, Option.pure_def, Option.some.injEq] at hret
    subst hret
    exact Table.Conforms.asofJoin (hab i si hi) (hab j sj hj) hguard2
  | tableModify name op i =>
    unfold Node.schema at hs
    rcases Option.bind_eq_some_iff.mp hs with ⟨ssrc, hsrc, hs1⟩
    rcases Option.bind_eq_some_iff.mp hs1 with ⟨si, hi, hs2⟩
    obtain ⟨heq, hs3⟩ := option_guard_bind hs2
    have hss : ssrc = si := beq_iff_eq.mp heq
    subst hss
    dsimp only at hs3
    cases op with
    | insert =>
      simp only [pure, Option.pure_def, Option.bind_eq_bind, Option.bind, Option.some.injEq] at hs3
      subst hs3
      exact Table.Conforms.modification (op := .insert) (hdb name ssrc hsrc) (hab i ssrc hi)
    | delete =>
      simp only [pure, Option.pure_def, Option.bind_eq_bind, Option.bind, Option.some.injEq] at hs3
      subst hs3
      exact Table.Conforms.modification (op := .delete) (hdb name ssrc hsrc) trivial
    | update p es =>
      obtain ⟨hguard, hret⟩ := option_guard_bind hs3
      simp only [pure, Option.pure_def, Option.some.injEq] at hret
      subst hret
      simp only [Bool.and_eq_true, beq_iff_eq] at hguard
      exact Table.Conforms.modification (op := .update p es) (hdb name ssrc hsrc)
        (fun r hr => project_sound hr hguard.2)

/-- `DAG.Property` instantiation connecting `Node.schema sources` to `Table.Conforms`
over every conforming database. Reuses `Property.correct` without a second traversal. -/
def schemaProperty (sources : Schemas) : Property (Option Schema) where
  derive := Node.schema sources
  holds os t := ∀ s, os = some s → t.Conforms s
  requires db := db.Conforms sources
  empty := fun _ h => by cases h
  sound _ hdb _ _ hab n := fun _ hs => Node.schema_sound hdb hab n hs

/-- Positional conformance for every node whose schema inference succeeded. -/
theorem schemaProperty_correct {db : DB} {sources : Schemas}
    (hdb : db.Conforms sources) (g : Graph) (i : Nat) {s : Schema}
    (h : read (tabulate (Node.schema sources) g) i = some s) :
    (read (tables db g) i).Conforms s :=
  Property.correct (schemaProperty sources) db hdb g i s h

end DAG
end SummonDB
