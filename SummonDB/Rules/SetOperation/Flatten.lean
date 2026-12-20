import SummonDB.Rewrite.Registry.Core

namespace SummonDB.DAG

private def unionAllLeaves (g : Graph) : Nat → Nat → List Nat
  | 0, k => [k]
  | fuel + 1, k =>
    match prior g k with
    | .union true a b => unionAllLeaves g fuel a ++ unionAllLeaves g fuel b
    | _ => [k]

private theorem unionAllLeaves_sound (db : DB) (g : Graph) (fuel k : Nat) :
    (unionAllLeaves g fuel k).flatMap (read (tables db g)) = read (tables db g) k := by
  induction fuel generalizing k with
  | zero => simp [unionAllLeaves]
  | succ fuel ih =>
    unfold unionAllLeaves
    cases h : prior g k with
    | union all a b =>
      cases all with
      | false => simp
      | true =>
        simp only [List.flatMap_append, ih]
        rw [← prior_exec db g k, h]
        rfl
    | _ => simp

private def appendLeftDeep (acc : Graph) : List Nat → Graph
  | [] => acc
  | k :: ks => appendLeftDeep (.union true 0 (k + acc.length) :: acc) ks

private theorem appendLeftDeep_sound (db : DB) (g : Graph) (acc : Graph) (ks : List Nat) :
    read (tables db (appendLeftDeep acc ks ++ g)) 0 =
      read (tables db (acc ++ g)) 0 ++ ks.flatMap (read (tables db g)) := by
  induction ks generalizing acc with
  | nil => simp [appendLeftDeep]
  | cons k ks ih =>
    simp only [appendLeftDeep, List.flatMap_cons]
    rw [ih (.union true 0 (k + acc.length) :: acc)]
    change (read (tables db (acc ++ g)) 0 ++ read (tables db (acc ++ g)) (k + acc.length)) ++
        ks.flatMap (read (tables db g)) =
      read (tables db (acc ++ g)) 0 ++ (read (tables db g) k ++ ks.flatMap (read (tables db g)))
    rw [read_append db acc g k, List.append_assoc]

private def isEmptyValues : Node → Bool
  | .values _ [] => true
  | _ => false

private def unionAllArgs? : Node → Option (Nat × Nat)
  | .union true a b => some (a, b)
  | _ => none

private theorem unionAllArgs?_eq_some {n : Node} {a b : Nat}
    (h : unionAllArgs? n = some (a, b)) : n = .union true a b := by
  cases n with
  | union all x y =>
    cases all with
    | true => simp only [unionAllArgs?, Option.some.injEq, Prod.mk.injEq] at h; rw [h.1, h.2]
    | false => cases h
  | _ => cases h

private def flattenUnionAll (g : Graph) (i j : Nat) : Replacement :=
  let original := Replacement.keep (.union true i j)
  if isEmptyValues (prior g i) then original
  else
    match unionAllArgs? (prior g j) with
    | some (a, b) =>
      match unionAllLeaves g 1 a ++ unionAllLeaves g 1 b with
      | [] => original
      | first :: rest => ⟨appendLeftDeep [.union true i first] rest, 0⟩
    | none => original

private theorem flattenUnionAll_sound (db : DB) (g : Graph) (i j : Nat) :
    (flattenUnionAll g i j).result db g =
      setRows true (read (tables db g) i ++ read (tables db g) j) := by
  unfold flattenUnionAll
  dsimp only
  split
  · rfl
  · cases hu : unionAllArgs? (prior g j) with
    | none => rfl
    | some ab =>
      rcases ab with ⟨a, b⟩
      have hj := unionAllArgs?_eq_some hu
      dsimp only
      cases hleaves : unionAllLeaves g 1 a ++ unionAllLeaves g 1 b with
      | nil => rfl
      | cons first rest =>
        change read (tables db (appendLeftDeep [.union true i first] rest ++ g)) 0 =
          read (tables db g) i ++ read (tables db g) j
        rw [appendLeftDeep_sound]
        change (read (tables db g) i ++ read (tables db g) first) ++
            rest.flatMap (read (tables db g)) =
          read (tables db g) i ++ read (tables db g) j
        rw [List.append_assoc]
        have hflat : read (tables db g) first ++ rest.flatMap (read (tables db g)) =
            (first :: rest).flatMap (read (tables db g)) := rfl
        rw [hflat, ← hleaves, List.flatMap_append,
          unionAllLeaves_sound, unionAllLeaves_sound, ← prior_exec db g j, hj]
        rfl

def flattenUnionAllRule : Expansion where
  apply g n := match n with
    | .union true i j => flattenUnionAll g i j
    | _ => .keep n
  sound db g n := by
    cases n with
    | union all i j =>
      cases all with
      | false => rfl
      | true => exact flattenUnionAll_sound db g i j
    | _ => rfl

def FlattenTopicRule : Rule :=
  .ofExpansion ⟨"merge.setop-flatten", "setop", [.explore], 45,
    fun | .union true .. => true | _ => false⟩ flattenUnionAllRule

end SummonDB.DAG
