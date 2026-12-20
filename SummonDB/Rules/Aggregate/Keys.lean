import SummonDB.Rules.Aggregate.Simplify

namespace SummonDB

private def keyLookup (src dst : List Expr) :=
  dst.map fun e => Expr.col (src.idxOf e)

private theorem keyLookup_sound (src dst : List Expr) (r tail : Row)
    (h : ∀ e ∈ dst, e ∈ src) :
    project (keyLookup src dst) (project src r ++ tail) = project dst r := by
  simp only [project, keyLookup, List.map_map]
  apply List.map_congr_left
  intro e he
  have hi := List.idxOf_lt_length_iff.mpr (h e he)
  have hj : src.idxOf e < (src.map (Expr.eval r)).length := by simpa using hi
  simp [Expr.eval, Row.atCol, List.getElem?_append_left hj, List.getElem?_eq_getElem hj,
    List.getElem_idxOf]

def Grouping.rekeyProj (s : Grouping) (keys : List Expr) :=
  keyLookup keys s.keys ++ ((List.range s.calls.length).map fun j => Expr.col (keys.length+j))

def Grouping.canRekey (s : Grouping) (keys : List Expr) : Bool :=
  s.sets.isNone && !s.keys.isEmpty && !keys.isEmpty && keys != s.keys &&
    s.keys.all keys.contains && keys.all s.keys.contains

theorem Grouping.rekey_sound (s : Grouping) (keys : List Expr) (t : Table)
    (h : s.canRekey keys = true) :
    (({s with keys}).run t).map (project (s.rekeyProj keys)) = s.run t := by
  simp only [canRekey, Bool.and_eq_true, Option.isNone_iff_eq_none, Bool.not_eq_true',
    List.all_eq_true, List.contains_iff_mem] at h
  rcases h with ⟨⟨⟨⟨⟨hs, hn⟩, hk⟩, _⟩, hl⟩, hr⟩
  apply s.restoreKeys keys (keyLookup keys s.keys) t hs (by simpa using hn)
    (by simpa using hk) (fun r tail => keyLookup_sound _ _ r tail hl)
  intro a ha b hb he
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
  obtain ⟨y, _, rfl⟩ := List.mem_map.mp hb
  have go (r : Row) :
      project (keyLookup s.keys keys) (project (keyLookup keys s.keys) (project keys r)) =
        project keys r := by
    have h1 := keyLookup_sound _ _ r [] hl
    have h2 := keyLookup_sound _ _ r [] hr
    simp only [List.append_nil] at h1 h2
    rw [h1, h2]
  exact (go x).symm.trans ((congrArg (project (keyLookup s.keys keys)) he).trans (go y))

namespace DAG

private def orderedKeys (s : Grouping) (input : Node) : List Expr :=
  match input with
  | .sort ks .. | .sortExchange _ ks _ =>
    let prefixKeys := ((ks.map fun k => Expr.col k.col).takeWhile s.keys.contains).eraseDups
    prefixKeys ++ s.keys.filter (fun e => !prefixKeys.contains e)
  | _ => s.keys

def rekeyRule (reorder : Bool) : Expansion where
  apply g n := match n with
    | .aggregate spec i =>
      let keys := if reorder then orderedKeys spec (prior g i) else spec.keys.eraseDups
      if spec.canRekey keys then
        ⟨[.project (spec.rekeyProj keys) 0, .aggregate {spec with keys} i], 0⟩
      else .keep n
    | _ => .keep n
  sound db g n := by
    cases n with
    | aggregate spec i =>
      dsimp only
      generalize (if reorder then orderedKeys spec (prior g i) else spec.keys.eraseDups) = keys
      split
      · next h => exact spec.rekey_sound _ (read (tables db g) i) h
      · rfl
    | _ => rfl

end DAG
end SummonDB
