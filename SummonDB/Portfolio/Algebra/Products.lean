/- Port of ~/orchiddb/cypher-lean @ 42a2cfa, CypherLean/Factorization/Products.lean. -/
import SummonDB.Portfolio.Algebra.Aggregates

namespace SummonDB.Portfolio.Algebra

variable {V : Type} (total : List V → V) (mul : V → V → V)
  (flatten : ∀ gs : List (List V), total (gs.map total) = total gs.flatten)
  (distribute : ∀ x ys, total [mul x (total ys)] = total (ys.map (mul x)))
  (comm : ∀ x y, mul x y = mul y x)
  (assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z))

/-- A reference expansion and its linear-size evaluation over any number of axes. -/
def expandProduct (x : V) : List (List V) → List V
  | [] => [x]
  | ys :: rest => ys.flatMap fun y => expandProduct (mul x y) rest

def sumProduct (x : V) : List (List V) → V
  | [] => x
  | ys :: rest => mul (sumProduct x rest) (total ys)

include flatten distribute comm assoc in
theorem sumProduct_sound (x : V) (axes : List (List V)) :
    total (expandProduct mul x axes) = total [sumProduct total mul x axes] := by
  have move (x y : V) (rest : List (List V)) :
      sumProduct total mul (mul x y) rest = mul (sumProduct total mul x rest) y := by
    induction rest with
    | nil => rfl
    | cons z zs ih => rw [sumProduct,sumProduct,ih,assoc,comm y,assoc]
  induction axes generalizing x with
  | nil => rfl
  | cons ys rest ih =>
    rw [expandProduct,sumProduct,distribute]
    induction ys with
    | nil => rfl
    | cons y ys h =>
      rw [List.flatMap_cons,List.map_cons]
      exact append_total total flatten (b := [mul (sumProduct total mul x rest) y])
        ((ih _).trans (by rw [move])) h

theorem single {β γ : Type} (xs : List β) (f : β → γ) :
    xs.flatMap (fun x => [f x]) = xs.map f := by
  induction xs <;> simp_all

include flatten distribute comm assoc in
theorem foldPairs (x : V) (ys zs : List V) :
    total (ys.flatMap fun y => zs.map (mul (mul x y))) =
      total [mul x (mul (total ys) (total zs))] := by
  have h := sumProduct_sound total mul flatten distribute comm assoc x [ys,zs]
  simp only [expandProduct,sumProduct,single] at h
  rw [h,assoc,comm (total zs)]

theorem filterPairs {β γ δ : Type} (p : β → Bool) (q : γ → Bool)
    (f : β → γ → δ) (xs : List β) (ys : List γ) :
    (xs.flatMap fun x => (ys.filter fun y => p x && q y).map (f x)) =
      (xs.filter p).flatMap fun x => (ys.filter q).map (f x) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : p x <;> simp [h,ih,List.filter_eq_nil_iff]

end SummonDB.Portfolio.Algebra
