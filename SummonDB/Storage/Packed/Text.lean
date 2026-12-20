import SummonDB.Storage.Packed.Numeric
import SummonDB.Storage.Search

namespace SummonDB.Storage.PackedIndex
open SearchQuery

inductive TextMode where
  | auto | dictionary | front | terms | striped | trie | dfa | teddy
  | imprints | templates | log | symbols
  deriving Repr, DecidableEq

def textAt (c : Nat) (r : Row) : Option String :=
  match r.atCol c with
  | .scalar (.text s) => some s
  | _ => none

private def common : List Char → List Char → Nat
  | a :: xs, b :: ys => if a == b then common xs ys + 1 else 0
  | _, _ => 0

structure FrontEntry where
  shared : Nat
  tail : List Char

private theorem sharedPrefix (a b : List Char) :
    a.take (common a b) = b.take (common a b) := by
  induction a generalizing b with
  | nil => rfl
  | cons x xs ih =>
    cases b with
    | nil => rfl
    | cons y ys =>
      by_cases h : x = y
      · subst y
        simp [common, ih]
      · simp [common, h]

private def encodeFrom (prev : List Char) : List String → List FrontEntry
  | [] => []
  | word :: tail =>
    let chars := word.toList
    let k := common prev chars
    ⟨k, chars.drop k⟩ :: encodeFrom chars tail

private def decodeFrom (prev : List Char) : List FrontEntry → List String
  | [] => []
  | e :: tail =>
    let chars := prev.take e.shared ++ e.tail
    String.mk chars :: decodeFrom chars tail

/-- Restart the front code at the beginning of every dictionary page. -/
def frontEncode := encodeFrom []
def frontDecode := decodeFrom []

theorem frontRoundTrip (words : List String) :
    frontDecode (frontEncode words) = words := by
  suffices h : ∀ prev, decodeFrom prev (encodeFrom prev words) = words from h []
  induction words with
  | nil => intro _; rfl
  | cons word tail ih =>
    intro prev
    simp only [encodeFrom, decodeFrom, sharedPrefix prev word.toList, List.take_append_drop]
    have wordEq : String.mk word.toList = word := by cases word; rfl
    rw [ih, wordEq]

/-- Elias-Fano over a strictly increasing stripe-local posting list. The
high part stores a set bit at the quotient plus the occurrence number. -/
structure Stripe where
  width : Nat
  low : Nat
  high : Nat
  extent : Nat

def Stripe.build (ids : List Nat) : Stripe :=
  let last := ids.getLast?.getD 0
  let width := Nat.log2 ((last+1) / max 1 ids.length)
  let high := ids.zipIdx.foldl (fun m x => setBit m ((x.1 >>> width) + x.2)) 0
  let low := pack width (ids.map (fun i => i &&& ((1 <<< width)-1)))
  ⟨width, low, high, (last >>> width) + ids.length⟩

def Stripe.ids (s : Stripe) : List Nat :=
  let positions := (List.range s.extent).filter (fun i => s.high.testBit i)
  positions.zipIdx.map fun e => ((e.1 - e.2) <<< s.width) ||| unpack s.width s.low e.2

private abbrev Lexicon := Std.HashMap String (List Nat)

private def inverted (c : Nat) (rows : Table) : Lexicon :=
  rows.zipIdx.foldr (fun entry dict =>
    match textAt c entry.1 with
    | none => dict
    | some s =>
      ((s.splitOn " ").eraseDups).foldl (fun m word =>
        m.insert word (entry.2 :: m.getD word [])) dict) ∅

/-- One dictionary traversal serves every term. Count each document once
per query term, even when that word occurs repeatedly in the document. -/
private def tokenStripe (striped : Bool) (c : Nat) (terms : List String)
    (all : Bool) (rows : Table) : List Hit :=
  let dict := inverted c rows
  let data := rows.toArray
  let counts := terms.foldl (fun (a : Array Nat) word =>
    let ids := dict.getD word []
    let hits := if striped then (Stripe.build ids).ids else ids
    hits.foldl (fun acc i => acc.modify i (· + 1)) a) (Array.replicate rows.length 0)
  counts.toList.zipIdx.filterMap fun e =>
    let accept := if all then e.1 == terms.length else e.1 != 0
    if accept && (textAt c (data[e.2]?.getD [])).isSome then some (-(e.1 : ℚ), e.2)
    else none

def tokens (striped : Bool) (c : Nat) (terms : List String) (all : Bool)
    (rows : Table) : List Hit :=
  if !striped then tokenStripe false c terms all rows else
    (groups 255 rows).zipIdx.flatMap fun e =>
      (tokenStripe true c terms all e.1).map fun h => (h.1, h.2 + e.2 * 256)

/-- A deterministic prefix automaton. States are assigned once during
compilation. All alternatives share the transition table. -/
structure Acceptor where
  edges : Std.HashMap (Nat × Char) Nat := ∅
  finalStates : Std.HashMap Nat Bool := ∅
  nextId : Nat := 1

private def extend (acc : Acceptor × Nat) (ch : Char) : Acceptor × Nat :=
  let (dfa, state) := acc
  let key := (state,ch)
  match dfa.edges.get? key with
  | some k => (dfa,k)
  | none =>
    ({dfa with edges := dfa.edges.insert key dfa.nextId, nextId := dfa.nextId+1},dfa.nextId)

def Acceptor.compile (patterns : List String) : Acceptor :=
  patterns.foldl (fun dfa pat =>
    let (out,state) := pat.toList.foldl extend (dfa,0)
    {out with finalStates := out.finalStates.insert state true}) {}

def Acceptor.accept (a : Acceptor) (s : String) : Bool :=
  let rec loop (state : Nat) : List Char → Bool
    | [] => a.finalStates.contains state
    | ch :: cs =>
      if a.finalStates.contains state then true else
        match a.edges.get? (state,ch) with
        | none => false
        | some next => loop next cs
  loop 0 s.toList

/-- Character-position dictionaries encode a word as a packed tuple of
codes. Prefix checks touch just the low bits of the tuple. -/
private def templateTest (words patterns : List String) : String → Bool :=
  let width := words.foldl (fun n s => max n s.length) 0
  let dicts := (List.range width).map fun i =>
    (words.filterMap fun s => s.toList[i]?).eraseDups
  let bits := Nat.log2 (words.length+1)+1
  let encode := fun s : String =>
    pack bits (s.toList.zipIdx.map fun e =>
      let dict := dicts[e.2]?.getD []
      dict.idxOf e.1 + 1)
  let probes := patterns.map fun p => (p.length,encode p)
  fun s =>
    let code := encode s
    probes.any fun p =>
      p.1 ≤ s.length && (code &&& ((1 <<< (bits*p.1))-1)) == p.2

private def gramMask (s : String) : Nat :=
  (Shortlist.digrams s).foldl (fun m pair => setBit m ((hash pair).toNat % 128)) 0

private def imprintTest (patterns : List String) : String → Bool :=
  let required := patterns.map gramMask
  fun s =>
    let mask := gramMask s
    required.any fun p => (mask &&& p) == p

/-- A machine-word mask of pattern IDs per low nibble and character slot.
Only candidate lanes that survive all three tables reach exact verification. -/
private def teddyTest (patterns : List String) : String → Bool :=
  let alternatives := patterns.take 64
  let masks := (List.range 3).map fun pos =>
    (List.range 16).map fun nibble =>
      alternatives.zipIdx.foldl (fun (mask : UInt64) e =>
        let ok := e.1.toList[pos]?.all (fun ch => ch.toNat % 16 == nibble)
        if ok then mask ||| ((1 : UInt64) <<< e.2.toUInt64) else mask) 0
  fun s =>
    if patterns.length > 64 || alternatives.any String.isEmpty then true else
      let chars := s.toList.toArray
      (List.range chars.size).any fun i =>
        let hits := masks.zipIdx.foldl (fun (lanes : UInt64) e =>
          let nibble := (chars[i+e.2]?.map Char.toNat).getD 0 % 16
          lanes &&& (e.1[nibble]?.getD 0)) 0xffffffffffffffff
        hits != 0

/-- A static symbol table of recurring character pairs, with an escape
stream for uncovered characters. An infix test folds over encoded symbols,
keeping only the suffix needed for a match spanning a code boundary. -/
private def symbolFilter (words patterns : List String) : String → Bool :=
  let dict := ((words.flatMap Shortlist.digrams).eraseDups.take 255)
  let rec encode : List Char → List (UInt8 × Option Char)
    | [] => []
    | [x] => [(255,some x)]
    | x :: y :: rest =>
      let code := dict.idxOf (x,y)
      if code < dict.length then (code.toUInt8,none) :: encode rest
      else (255,some x) :: encode (y :: rest)
  let keep := patterns.foldl (fun n p => max n p.length) 0
  let matchChunk := fun (s : List Char × Bool) (token : UInt8 × Option Char) =>
    if s.2 then s else
      let chunk := match token.2 with
        | some ch => [ch]
        | none =>
          match dict[token.1.toNat]? with
          | some (a,b) => [a,b]
          | none => []
      let chars := s.1 ++ chunk
      let text := String.mk chars
      let hit := patterns.any fun p => p.isEmpty || (text.splitOn p).length > 1
      (chars.drop (chars.length - keep), hit)
  fun word => patterns.any String.isEmpty || ((encode word.toList).foldl matchChunk ([],false)).2

/-- Numeric log arguments are stored separately. Each distinct static
template gets a single token check, reused for all its argument vectors. -/
private def logScores (words terms : List String) (all : Bool) : Std.HashMap String ℚ :=
  let parts := words.map fun word =>
    let fields := word.splitOn " "
    let shape := fields.map fun s => if s.toInt?.isSome then none else some s
    (word, shape, fields.filter (fun s => s.toInt?.isSome))
  let shapes := (parts.map fun p => p.2.1).eraseDups
  let base : Std.HashMap (List (Option String)) Nat := shapes.foldl (fun m shape =>
    m.insert shape (terms.countP fun term => shape.contains (some term))) ∅
  parts.foldl (fun result p =>
    let hits := base.getD p.2.1 0 + terms.countP p.2.2.contains
    if (if all then hits == terms.length else hits != 0) then result.insert p.1 (-(hits : ℚ))
    else result) ∅

private def dictionary (mode : TextMode) (m : SearchMetric) (c : Nat) (rows : Table) :
    List Hit :=
  let dict := (rows.filterMap (textAt c)).eraseDups
  let words := if mode == .front then
      (groups 31 (dict.mergeSort (fun a b => a ≤ b))).flatMap (fun page => frontDecode (frontEncode page))
    else dict
  let selected : String → Bool := match m with
    | .prefixes _ patterns =>
      if mode == .templates then templateTest words patterns
      else (Acceptor.compile patterns).accept
    | .contains _ patterns =>
      if mode == .teddy then teddyTest patterns
      else if mode == .symbols then symbolFilter words patterns
      else imprintTest patterns
    | _ => fun _ => true
  let score := fun word : String =>
    let row := List.replicate c Cell.null ++ [Cell.text word]
    if selected word then m.score row else none
  let scores : Std.HashMap String ℚ := match m with
    | .tokens _ terms all =>
      if mode == .log then logScores words terms all else
        words.foldl (fun map word =>
          match score word with
          | some value => map.insert word value
          | none => map) ∅
    | _ =>
      words.foldl (fun map word =>
        match score word with
        | some value => map.insert word value
        | none => map) ∅
  rows.zipIdx.filterMap fun e => do
    let word ← textAt c e.1
    let value ← scores.get? word
    return (value,e.2)

def textHits (mode : TextMode) (metric : SearchMetric) (rows : Table) : Option (List Hit) :=
  match metric with
  | .tokens c terms all =>
    if mode == .terms || mode == .striped || mode == .auto then
      some (tokens (mode == .striped) c terms all rows)
    else some (dictionary mode metric c rows)
  | .prefixes c _ | .contains c _ => some (dictionary mode metric c rows)
  | _ => none

end SummonDB.Storage.PackedIndex
