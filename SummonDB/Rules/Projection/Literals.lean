import SummonDB.Rewrite.Registry.Core

namespace SummonDB

/-- True when a scalar expression contains no column references and therefore
    evaluates independently of the input row. -/
def Expr.isConst : Expr → Bool
  | .lit _ => true
  | .col _ => false
  | .abs x => x.isConst
  | .add a b | .mul a b | .call _ a b => a.isConst && b.isConst

theorem Expr.isConst_eval {e : Expr} (h : e.isConst = true) (r₁ r₂ : Row) :
    e.eval r₁ = e.eval r₂ := by
  induction e with
  | lit _ => rfl
  | col _ => cases h
  | abs x ih => simp [Expr.eval, ih h]
  | add a b iha ihb =>
    simp only [Expr.isConst, Bool.and_eq_true] at h
    simp [Expr.eval, iha h.1, ihb h.2]
  | call builtin a b iha ihb =>
    simp only [Expr.isConst, Bool.and_eq_true] at h
    simp [Expr.eval, iha h.1, ihb h.2]
  | mul a b iha ihb =>
    simp only [Expr.isConst, Bool.and_eq_true] at h
    simp [Expr.eval, iha h.1, ihb h.2]

namespace ProjectionLiterals

/-- Partition projection expressions into:
    - `narrow`: the non-constant expressions retained below `tableSpool`, in order;
    - `restore`: expressions over the narrowed row that restore every original
      output slot in its exact position, hoisting constant slots above `tableSpool`. -/
def splitConstSlotsAux (nextCol : Nat) : List Expr → List Expr × List Expr
  | [] => ([], [])
  | e :: es =>
    if e.isConst then
      let (narrow, restore) := splitConstSlotsAux nextCol es
      (narrow, e :: restore)
    else
      let (narrow, restore) := splitConstSlotsAux (nextCol + 1) es
      (e :: narrow, .col nextCol :: restore)

def splitConstSlots (es : List Expr) : List Expr × List Expr :=
  splitConstSlotsAux 0 es

/-- Narrow a projection list by lifting out constant slots, requiring measurable
    narrowing (`narrow.length < es.length`). -/
def narrowConstSlots? (es : List Expr) : Option (List Expr × List Expr) :=
  let p := splitConstSlots es
  if p.1.length < es.length then
    some p
  else
    none

theorem splitConstSlotsAux_narrow_length_le (nextCol : Nat) (es : List Expr) :
    (splitConstSlotsAux nextCol es).1.length ≤ es.length := by
  induction es generalizing nextCol with
  | nil => simp [splitConstSlotsAux]
  | cons e es ih =>
    unfold splitConstSlotsAux
    split
    · exact Nat.le_trans (ih nextCol) (Nat.le_succ _)
    · exact Nat.succ_le_succ (ih (nextCol + 1))

theorem splitConstSlotsAux_restore_length (nextCol : Nat) (es : List Expr) :
    (splitConstSlotsAux nextCol es).2.length = es.length := by
  induction es generalizing nextCol with
  | nil => rfl
  | cons e es ih =>
    unfold splitConstSlotsAux
    split <;> simp [ih]

theorem narrowConstSlots?_narrow_lt {es narrow restore : List Expr}
    (h : narrowConstSlots? es = some (narrow, restore)) :
    narrow.length < es.length := by
  simp only [narrowConstSlots?] at h
  split at h
  · rename_i hlt
    have h1 : (splitConstSlots es).1 = narrow := congrArg Prod.fst (Option.some.inj h)
    rw [← h1]
    exact hlt
  · cases h

theorem narrowConstSlots?_restore_length {es narrow restore : List Expr}
    (h : narrowConstSlots? es = some (narrow, restore)) :
    restore.length = es.length := by
  simp only [narrowConstSlots?] at h
  split at h
  · have h2 : (splitConstSlots es).2 = restore := congrArg Prod.snd (Option.some.inj h)
    rw [← h2]
    exact splitConstSlotsAux_restore_length 0 es
  · cases h

private theorem project_splitConstSlotsAux (nextCol : Nat) (es : List Expr) (r pre : Row)
    (hpre : pre.length = nextCol) :
    let p := splitConstSlotsAux nextCol es
    project p.2 (pre ++ project p.1 r) = project es r := by
  induction es generalizing nextCol pre with
  | nil => rfl
  | cons e es ih =>
    simp only [splitConstSlotsAux]
    split
    · rename_i hconst
      simp only [project, List.map_cons, List.cons.injEq]
      exact ⟨Expr.isConst_eval hconst _ r, ih nextCol pre hpre⟩
    · simp only [project, List.map_cons, List.cons.injEq]
      constructor
      · simp only [Expr.eval, Row.atCol]
        rw [List.getElem?_append_right (by omega), hpre, Nat.sub_self]
        rfl
      · have hrow : pre ++ (e.eval r :: (splitConstSlotsAux (nextCol + 1) es).1.map (Expr.eval r)) =
            (pre ++ [e.eval r]) ++ (splitConstSlotsAux (nextCol + 1) es).1.map (Expr.eval r) := by
          simp [List.append_assoc]
        rw [hrow]
        exact ih (nextCol + 1) (pre ++ [e.eval r]) (by simp [hpre])

theorem project_splitConstSlots (es : List Expr) (r : Row) :
    let p := splitConstSlots es
    project p.2 (project p.1 r) = project es r := by
  simpa [splitConstSlots] using project_splitConstSlotsAux 0 es r [] rfl

theorem table_splitConstSlots (es : List Expr) (t : Table) :
    let p := splitConstSlots es
    (t.map (project p.1)).map (project p.2) = t.map (project es) := by
  simp only [List.map_map]
  apply List.map_congr_left
  intro r _
  exact project_splitConstSlots es r

theorem table_narrowConstSlots {es narrow restore : List Expr}
    (h : narrowConstSlots? es = some (narrow, restore)) (t : Table) :
    (t.map (project narrow)).map (project restore) = t.map (project es) := by
  simp only [narrowConstSlots?] at h
  split at h
  · have hp := Option.some.inj h
    have h1 : (splitConstSlots es).1 = narrow := congrArg Prod.fst hp
    have h2 : (splitConstSlots es).2 = restore := congrArg Prod.snd hp
    rw [← h1, ← h2]
    exact table_splitConstSlots es t
  · cases h

end ProjectionLiterals

namespace DAG

/-- Certified `Expansion` hoisting constant projection slots across `tableSpool`
    by narrowing the spooled projection and restoring original output positions above
    the spool, firing only when measurable narrowing (`narrow.length < es.length`) occurs. -/
def literalLiftingExpansion : Expansion where
  apply g n := match n with
    | .tableSpool i =>
      match prior g i with
      | .project es j =>
        match ProjectionLiterals.narrowConstSlots? es with
        | some (narrow, restore) =>
          ⟨[.project restore 0, .tableSpool 0, .project narrow j], 0⟩
        | none => .keep n
      | .calc p es j =>
        match ProjectionLiterals.narrowConstSlots? es with
        | some (narrow, restore) =>
          ⟨[.project restore 0, .tableSpool 0, .calc p narrow j], 0⟩
        | none => .keep n
      | _ => .keep n
    | _ => .keep n
  sound := by
    intro db g n
    cases n with
    | tableSpool i =>
      dsimp only
      have hchild : (prior g i).exec db (read (tables db g)) = read (tables db g) i :=
        prior_exec db g i
      cases hpr : prior g i with
      | project es j =>
        dsimp only
        cases hnarrow : ProjectionLiterals.narrowConstSlots? es with
        | none => rfl
        | some pair =>
          rcases pair with ⟨narrow, restore⟩
          change ((read (tables db g) j).map (project narrow)).map (project restore) =
            read (tables db g) i
          rw [← hchild, hpr]
          exact ProjectionLiterals.table_narrowConstSlots hnarrow (read (tables db g) j)
      | «calc» p es j =>
        dsimp only
        cases hnarrow : ProjectionLiterals.narrowConstSlots? es with
        | none => rfl
        | some pair =>
          rcases pair with ⟨narrow, restore⟩
          change (((read (tables db g) j).filter (test p)).map (project narrow)).map
              (project restore) =
            read (tables db g) i
          rw [← hchild, hpr]
          exact ProjectionLiterals.table_narrowConstSlots hnarrow
            ((read (tables db g) j).filter (test p))
      | _ => rfl
    | _ => rfl

/-- Certified `Rule` for `proj.literal-lifting`: lifts constant projection slots across
    `tableSpool` by narrowing the spooled width and restoring output positions. -/
def LiteralsTopicRule : Rule :=
  .ofExpansion
    ⟨"proj.literal-lifting", "projection", [.explore], 45,
      fun
        | .project es _ | .calc _ es _ => (ProjectionLiterals.narrowConstSlots? es).isSome
        | .tableSpool _ => true
        | _ => false⟩
    literalLiftingExpansion

end DAG
end SummonDB
