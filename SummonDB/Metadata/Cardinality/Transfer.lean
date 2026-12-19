import SummonDB.Metadata.Cardinality.Predicates
import SummonDB.Metadata.Cardinality.Arithmetic

namespace SummonDB.DAG

/-! ## Per-Operator Certified Cardinality Transfers -/

/-- Certified cardinality transfer for `filter` and `calc`. -/
def filterCardBound (p : Pred) (b : CardBound) : CardBound :=
  let st := p.staticStatus
  if st.isTrue then b
  else if st.isUnsat then CardBound.exact 0
  else { lower := 0, upper := b.upper }

/-- Certified cardinality transfer for `sort` (including `OFFSET` and `LIMIT`/`FETCH`). -/
def sortCardBound (offset : Nat) (fetch : Option Nat) (b : CardBound) : CardBound :=
  let lo := b.lower - offset
  let hi := b.upper.map (· - offset)
  match fetch with
  | none => { lower := lo, upper := hi }
  | some n =>
    { lower := min n lo
      upper := some (hi.elim n (min n)) }

/-- Certified cardinality transfer for `union`. -/
def unionCardBound (all : Bool) (l r : CardBound) : CardBound :=
  { lower := if all then l.lower + r.lower else min 1 (l.lower + r.lower)
    upper := CardBound.optAdd l.upper r.upper }

/-- Certified cardinality transfer for `intersect`. -/
def intersectCardBound (_all : Bool) (l r : CardBound) : CardBound :=
  { lower := 0, upper := CardBound.optMin l.upper r.upper }

/-- Certified cardinality transfer for `minus`. -/
def minusCardBound (all : Bool) (l r : CardBound) : CardBound :=
  let lo :=
    if all then
      match r.upper with
      | some u => l.lower - u
      | none => 0
    else
      if r.upper == some 0 then min 1 l.lower else 0
  { lower := lo, upper := l.upper }

/-- Certified cardinality transfer for `aggregate` (including `GROUPING SETS` and global aggregates). -/
def aggregateCardBound (spec : Grouping) (b : CardBound) : CardBound :=
  let sets := spec.sets.getD [List.range spec.keys.length]
  sets.foldl (fun acc indices =>
    let part :=
      if indices.isEmpty then CardBound.exact 1
      else { lower := min 1 b.lower, upper := b.upper }
    CardBound.add acc part) (CardBound.exact 0)

/-- Right-side cap applied by optional `fetch` in `correlate` / `join`. -/
def capNat (fetch : Option Nat) (n : Nat) : Nat :=
  fetch.elim n (min · n)

def capOpt (fetch : Option Nat) (u : Option Nat) : Option Nat :=
  match fetch with
  | none => u
  | some f => some (u.elim f (min f))

/-- Certified cardinality transfer for `join` and `correlate`. -/
def joinCardBound (k : JoinKind) (p : Pred) (fetch : Option Nat)
    (l r : CardBound) : CardBound :=
  let st := p.staticStatus
  let rCapLo := capNat fetch r.lower
  let rCapHi := capOpt fetch r.upper
  match k with
  | .inner =>
    if st.isUnsat then CardBound.exact 0
    else if st.isTrue then
      { lower := l.lower * rCapLo, upper := CardBound.optMul l.upper rCapHi }
    else
      { lower := 0, upper := CardBound.optMul l.upper rCapHi }
  | .semi =>
    if st.isUnsat || fetch == some 0 || r.upper == some 0 then CardBound.exact 0
    else if st.isTrue && r.lower > 0 then l
    else { lower := 0, upper := l.upper }
  | .anti =>
    if st.isUnsat || fetch == some 0 || r.upper == some 0 then l
    else if st.isTrue && r.lower > 0 then CardBound.exact 0
    else { lower := 0, upper := l.upper }
  | .left _ =>
    if st.isUnsat || fetch == some 0 || r.upper == some 0 then l
    else if st.isTrue then
      { lower := l.lower * max 1 rCapLo
        upper := CardBound.optMul l.upper (rCapHi.map (max 1)) }
    else
      { lower := l.lower
        upper := CardBound.optMul l.upper (rCapHi.map (max 1)) }
  | .right _ =>
    if st.isUnsat || l.upper == some 0 then r
    else if st.isTrue && l.lower > 0 then
      { lower := l.lower * rCapLo, upper := CardBound.optMul l.upper rCapHi }
    else match fetch with
      | none =>
        { lower := r.lower
          upper := CardBound.optMax r.upper (CardBound.optMul l.upper r.upper) }
      | some _ =>
        { lower := 0
          upper := CardBound.optAdd (CardBound.optMul l.upper rCapHi) r.upper }
  | .full _ _ =>
    if st.isUnsat then CardBound.add l r
    else if l.upper == some 0 then r
    else if r.upper == some 0 then l
    else if st.isTrue && l.lower > 0 then
      { lower := l.lower * max 1 rCapLo
        upper := CardBound.optMul l.upper (rCapHi.map (max 1)) }
    else match fetch with
      | none =>
        { lower := max l.lower r.lower
          upper := CardBound.optMax (CardBound.optAdd l.upper r.upper)
            (CardBound.optMul l.upper r.upper) }
      | some _ =>
        { lower := l.lower
          upper := CardBound.optAdd (CardBound.optMul l.upper (rCapHi.map (max 1))) r.upper }

/-- Certified cardinality transfer for `asofJoin`. -/
def asofCardBound (spec : AsOf) (l r : CardBound) : CardBound :=
  if spec.rightWidth.isSome then l
  else if r.upper == some 0 || spec.condition.staticStatus.isUnsat then CardBound.exact 0
  else { lower := 0, upper := l.upper }

/-- Certified cardinality transfer for `repeatUnion` (conservative fallback on unbounded links). -/
def repeatUnionCardBound (spec : Iteration) (l r : CardBound) : CardBound :=
  let lo := if spec.all then l.lower else min 1 l.lower
  let hi :=
    if l.upper == some 0 then some 0
    else if spec.limit == 0 || r.upper == some 0 || spec.condition.staticStatus.isUnsat then l.upper
    else match l.upper, r.upper with
      | some s, some rk => some (repeatUpper s s rk spec.limit)
      | _, _ => none
  { lower := lo, upper := hi }

/-- Certified cardinality transfer for `tableModify`. -/
def tableModifyCardBound (op : Modification) (old input : CardBound) : CardBound :=
  match op with
  | .insert => CardBound.add old input
  | .delete => minusCardBound true old input
  | .update _ _ => old

/-- Complete certified cardinality transfer function for all `Node` constructors. -/
def Node.cardBound (tb : TableBounds) : Transfer CardBound := fun get n =>
  match n with
  | .scan name => tb name
  | .values _ rows => CardBound.exact rows.length
  | .tableFunctionScan fn => CardBound.exact fn.size
  | .filter p i => filterCardBound p (get i)
  | .project _ i => get i
  | .calc p _ i => filterCardBound p (get i)
  | .join k p i j => joinCardBound k p none (get i) (get j)
  | .correlate k p fetch i j => joinCardBound k p fetch (get i) (get j)
  | .aggregate spec i => aggregateCardBound spec (get i)
  | .sort _ off fetch i => sortCardBound off fetch (get i)
  | .window _ i => get i
  | .union all i j => unionCardBound all (get i) (get j)
  | .intersect all i j => intersectCardBound all (get i) (get j)
  | .minus all i j => minusCardBound all (get i) (get j)
  | .exchange _ i | .sortExchange _ _ i | .tableSpool i => get i
  | .uncollect _ _ i =>
    if (get i).upper == some 0 then CardBound.exact 0 else CardBound.unknown
  | .snapshot _ _ _ i => { lower := 0, upper := (get i).upper }
  | .repeatUnion spec i j => repeatUnionCardBound spec (get i) (get j)
  | .matchRows ps i => if ps.isEmpty then .exact 0 else {upper := (get i).upper}
  | .asofJoin spec i j => asofCardBound spec (get i) (get j)
  | .tableModify name op i => tableModifyCardBound op (tb name) (get i)

end SummonDB.DAG
