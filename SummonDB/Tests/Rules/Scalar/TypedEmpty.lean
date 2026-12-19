import SummonDB.Rules.Predicate.TypedEmpty
import SummonDB.Rules.Predicate.Normalize
import SummonDB.Rules.Predicate.Trivial
import SummonDB.Verification.Scheduling

namespace SummonDB.Tests.Rules.Scalar.TypedEmpty

open SummonDB.DAG

/-! ## Fixtures -/

private def c0 : Expr := .col 0
private def c1 : Expr := .col 1
private def c2 : Expr := .col 2
private def c3 : Expr := .col 3

private def leftSchema : Schema := [.number, .scalar .text]
private def rightSchema : Schema := [.scalar .boolean, .number]
private def richSchema : Schema :=
  [.number, .array .text, .record [("k", .text)], .map .text .number]
private def emptySchema : Schema := []

private def sources : Schemas
  | "l" => some leftSchema
  | "r" => some rightSchema
  | "rich" => some richSchema
  | "empty" => some leftSchema
  | "zero" => some emptySchema
  | _ => none

private def db : DB
  | "l" => [
      [1, .text "a"],
      [1, .text "a"],
      [.null, .text "b"],
      [5, .null]
    ]
  | "r" => [
      [.scalar (.bool true), 10],
      [.scalar (.bool false), .null],
      [.null, 20]
    ]
  | "rich" => [
      [7, .array [.text "x"], .record [("k", .text "v")], .map [(.text "m", .num 1)]]
    ]
  | "empty" => []
  | "zero" => [[], []]
  | _ => []

private def pass : Pass := typedEmpty sources

/-! ## 1. Direct Root Reductions: Filter, Calc, Inner Join, Semi Join (False & Unknown) -/

private def filterFalse : Graph := [.filter (.const false) 0, .scan "l"]
private def filterUnknown : Graph := [.filter .unknown 0, .scan "l"]

private def calcExprs : List Expr := [c1, .add c0 (.lit 1), c0]
private def calcOutSchema : Schema := [.scalar .text, .number, .number]
private def calcFalse : Graph := [.calc (.const false) calcExprs 0, .scan "l"]
private def calcUnknown : Graph := [.calc .unknown calcExprs 0, .scan "l"]

private def innerFalse : Graph := [.join .inner (.const false) 0 1, .scan "l", .scan "r"]
private def innerUnknown : Graph := [.join .inner .unknown 0 1, .scan "l", .scan "r"]
private def semiFalse : Graph := [.join .semi (.const false) 0 1, .scan "l", .scan "r"]
private def semiUnknown : Graph := [.join .semi .unknown 0 1, .scan "l", .scan "r"]

-- Filter false & unknown preserve actual schema `[.number, .scalar .text]`
#guard validate sources filterFalse == some leftSchema
#guard step pass filterFalse == [.values leftSchema [], .values [] []]
#guard validate sources (step pass filterFalse) == some leftSchema
#guard eval db (step pass filterFalse) == eval db filterFalse

#guard validate sources filterUnknown == some leftSchema
#guard step pass filterUnknown == [.values leftSchema [], .values [] []]
#guard validate sources (step pass filterUnknown) == some leftSchema
#guard eval db (step pass filterUnknown) == eval db filterUnknown

-- Contrast with untyped `trivial`: `trivial` erases schema to `[]`
#guard validate sources (step trivial filterFalse) == some []
#guard validate sources (step trivial filterFalse) != validate sources filterFalse

-- Calc false & unknown preserve projected output schema (distinct from input schema)
#guard validate sources calcFalse == some calcOutSchema
#guard step pass calcFalse == [.values calcOutSchema [], .values [] []]
#guard validate sources (step pass calcFalse) == some calcOutSchema
#guard eval db (step pass calcFalse) == eval db calcFalse

#guard validate sources calcUnknown == some calcOutSchema
#guard step pass calcUnknown == [.values calcOutSchema [], .values [] []]
#guard validate sources (step pass calcUnknown) == some calcOutSchema
#guard eval db (step pass calcUnknown) == eval db calcUnknown

-- Inner join false & unknown preserve concatenated schema `leftSchema ++ rightSchema`
#guard validate sources innerFalse == some (leftSchema ++ rightSchema)
#guard step pass innerFalse == [.values (leftSchema ++ rightSchema) [], .values [] [], .values [] []]
#guard validate sources (step pass innerFalse) == some (leftSchema ++ rightSchema)
#guard eval db (step pass innerFalse) == eval db innerFalse

#guard validate sources innerUnknown == some (leftSchema ++ rightSchema)
#guard step pass innerUnknown == [.values (leftSchema ++ rightSchema) [], .values [] [], .values [] []]
#guard validate sources (step pass innerUnknown) == some (leftSchema ++ rightSchema)
#guard eval db (step pass innerUnknown) == eval db innerUnknown

-- Contrast with untyped `joinReduce`: `joinReduce` erases schema to `[]`
#guard validate sources (step joinReduce innerUnknown) == some []
#guard validate sources (step joinReduce innerUnknown) != validate sources innerUnknown

-- Semi join false & unknown preserve ONLY `leftSchema` (not `leftSchema ++ rightSchema`)
#guard validate sources semiFalse == some leftSchema
#guard step pass semiFalse == [.values leftSchema [], .values [] [], .values [] []]
#guard validate sources (step pass semiFalse) == some leftSchema
#guard eval db (step pass semiFalse) == eval db semiFalse

#guard validate sources semiUnknown == some leftSchema
#guard step pass semiUnknown == [.values leftSchema [], .values [] [], .values [] []]
#guard validate sources (step pass semiUnknown) == some leftSchema
#guard eval db (step pass semiUnknown) == eval db semiUnknown

/-! ## 2. Interior Nodes Shared by Multiple Consumers -/

-- 2a. Shared interior false filter consumed by two different branches of a union
private def sharedInteriorFilter : Graph := [
  .union true 0 1,                        -- [0] reads [1] and [2]
  .filter (.gt c0 (.lit 0)) 1,            -- [1] reads [3]
  .project [c0, c1] 0,                    -- [2] reads [3]
  .filter (.const false) 0,               -- [3] shared interior node, reads [4]
  .scan "l"                               -- [4]
]

#guard validate sources sharedInteriorFilter == some leftSchema
#guard step pass sharedInteriorFilter == [
  .union true 0 1,
  .filter (.gt c0 (.lit 0)) 1,
  .project [c0, c1] 0,
  .values leftSchema [],
  .values [] []
]
#guard validate sources (step pass sharedInteriorFilter) == some leftSchema
#guard eval db (step pass sharedInteriorFilter) == eval db sharedInteriorFilter
-- Contrast: untyped `trivial` breaks downstream `filter`/`project` validation
#guard validate sources (step trivial sharedInteriorFilter) == none

-- 2b. Shared interior unknown calc consumed by two distinct downstream operators
private def sharedInteriorCalc : Graph := [
  .union true 0 1,                        -- [0] reads [1] and [2]
  .filter (.gt c1 (.lit 0)) 1,            -- [1] reads [3] (col 1 is number from calc!)
  .project [c0, c2, c1] 0,                -- [2] reads [3] (swaps cols 1 & 2, both number)
  .calc .unknown calcExprs 0,             -- [3] shared interior calc, schema [text, num, num]
  .scan "l"                               -- [4]
]

#guard validate sources sharedInteriorCalc == some calcOutSchema
#guard (step pass sharedInteriorCalc)[3]? == some (.values calcOutSchema [])
#guard (step pass sharedInteriorCalc)[4]? == some (.values [] [])
#guard validate sources (step pass sharedInteriorCalc) == some calcOutSchema
#guard eval db (step pass sharedInteriorCalc) == eval db sharedInteriorCalc

-- 2c. Shared interior unknown inner join consumed by two consumers reading left & right columns
private def sharedInteriorInner : Graph := [
  .union true 0 1,                        -- [0] reads [1] and [2]
  .project [c1, c3] 1,                    -- [1] reads [3] (col 1 text from l, col 3 num from r)
  .calc (.gt c3 (.lit 5)) [c1, c0] 0,     -- [2] reads [3] (col 3 num from r, col 1 text, col 0 num)
  .join .inner .unknown 0 1,              -- [3] shared interior inner join
  .scan "l",                              -- [4]
  .scan "r"                               -- [5]
]

#guard validate sources sharedInteriorInner == some [.scalar .text, .number]
#guard (step pass sharedInteriorInner)[3]? == some (.values (leftSchema ++ rightSchema) [])
#guard (step pass sharedInteriorInner)[4]? == some (.values [] [])
#guard (step pass sharedInteriorInner)[5]? == some (.values [] [])
#guard validate sources (step pass sharedInteriorInner) == some [.scalar .text, .number]
#guard eval db (step pass sharedInteriorInner) == eval db sharedInteriorInner
-- Contrast: untyped `joinReduce` breaks schema validation of both consumers
#guard validate sources (step joinReduce sharedInteriorInner) == none

-- 2d. Shared interior false semi join consumed by two consumers
private def sharedInteriorSemi : Graph := [
  .union true 0 1,                        -- [0] reads [1] and [2]
  .filter (.gt c0 (.lit 0)) 1,            -- [1] reads [3]
  .project [c0, c1] 0,                    -- [2] reads [3]
  .join .semi (.const false) 0 1,         -- [3] shared interior semi join (leftSchema only)
  .scan "l",                              -- [4]
  .scan "r"                               -- [5]
]

#guard validate sources sharedInteriorSemi == some leftSchema
#guard (step pass sharedInteriorSemi)[3]? == some (.values leftSchema [])
#guard validate sources (step pass sharedInteriorSemi) == some leftSchema
#guard eval db (step pass sharedInteriorSemi) == eval db sharedInteriorSemi
#guard validate sources (step joinReduce sharedInteriorSemi) == none

-- 2e. Shared producer read by one emptied consumer AND one live unaffected consumer
private def sharedProducerLiveAndEmpty : Graph := [
  .union true 0 1,                        -- [0] reads [1] and [2]
  .filter (.const false) 1,               -- [1] reads [3] (emptied!)
  .filter (.gt c0 (.lit 0)) 0,            -- [2] reads [3] (live consumer!)
  .scan "l"                               -- [3] shared scan, must stay live!
]

#guard validate sources sharedProducerLiveAndEmpty == some leftSchema
#guard step pass sharedProducerLiveAndEmpty == [
  .union true 0 1,
  .values leftSchema [],
  .filter (.gt c0 (.lit 0)) 0,
  .scan "l"
]
#guard validate sources (step pass sharedProducerLiveAndEmpty) == some leftSchema
-- Live consumer still observes duplicates `[1, "a"]`, `[1, "a"]` and `[5, null]`!
#guard eval db (step pass sharedProducerLiveAndEmpty) ==
  [[1, .text "a"], [1, .text "a"], [5, .null]]
#guard eval db (step pass sharedProducerLiveAndEmpty) == eval db sharedProducerLiveAndEmpty
-- Contrast: untyped `trivial` breaks `union` validation because `[] != leftSchema`
#guard validate sources (step trivial sharedProducerLiveAndEmpty) == none

/-! ## 3. MultiRoot: Distinct Schemas, Shared Interior Nodes, Repeated/Empty/Trimmed Roots -/

private def multiGraph : Graph := [
  .project [c1, c3] 2,                    -- [0] reads [3] (inner join) -> [text, num]
  .filter (.gt c0 (.lit 0)) 1,            -- [1] reads [3] (inner join) -> left ++ right
  .calc .unknown [c1] 2,                  -- [2] reads [5] (scan "l") -> [text]
  .join .inner (.const false) 1 2,        -- [3] reads [5] ("l") and [6] ("r") -> left ++ right
  .filter (.gt c0 (.lit 0)) 0,            -- [4] reads [5] ("l") -> left (live consumer!)
  .scan "l",                              -- [5]
  .scan "r"                               -- [6]
]

private def multiPlan : MultiRoot := ⟨multiGraph, [0, 1, 2, 4, 0]⟩
private def multiExpectedSchemas : List Schema :=
  [[.scalar .text, .number], leftSchema ++ rightSchema, [.scalar .text], leftSchema,
    [.scalar .text, .number]]

#guard multiPlan.validate sources == some multiExpectedSchemas
#guard (MultiRoot.step pass multiPlan).validate sources == some multiExpectedSchemas
#guard (MultiRoot.step pass multiPlan).graph[2]? == some (.values [.scalar .text] [])
#guard (MultiRoot.step pass multiPlan).graph[3]? == some (.values (leftSchema ++ rightSchema) [])
#guard (MultiRoot.step pass multiPlan).graph[5]? == some (.scan "l")
#guard (MultiRoot.step pass multiPlan).graph[6]? == some (.values [] [])
#guard (MultiRoot.step pass multiPlan).eval db == multiPlan.eval db
#guard (MultiRoot.step pass multiPlan).eval db ==
  [[], [], [], [[1, .text "a"], [1, .text "a"], [5, .null]], []]

-- Empty root list
private def emptyRootPlan : MultiRoot := ⟨multiGraph, []⟩
#guard emptyRootPlan.validate sources == some []
#guard (MultiRoot.step pass emptyRootPlan).validate sources == some []
#guard (MultiRoot.step pass emptyRootPlan).eval db == []

-- Non-zero single root (exercises `MultiRoot.trim`)
private def singleOffsetRootPlan : MultiRoot := ⟨multiGraph, [2]⟩
#guard singleOffsetRootPlan.validate sources == some [[.scalar .text]]
#guard (MultiRoot.step pass singleOffsetRootPlan).validate sources == some [[.scalar .text]]
#guard (MultiRoot.step pass singleOffsetRootPlan).eval db == [[]]

/-! ## 4. Negative, Safety & Counterexample Cases (Must NOT Become Empty) -/

-- `const true` filter and calc keep all rows (including duplicates and NULLs)
private def filterTrue : Graph := [.filter (.const true) 0, .scan "l"]
private def calcTrue : Graph := [.calc (.const true) calcExprs 0, .scan "l"]
#guard step pass filterTrue == filterTrue
#guard step pass calcTrue == calcTrue
#guard eval db (step pass filterTrue) == db "l"

-- Anti join with false / unknown returns ALL left rows (NOT empty!)
private def antiFalse : Graph := [.join .anti (.const false) 0 1, .scan "l", .scan "r"]
private def antiUnknown : Graph := [.join .anti .unknown 0 1, .scan "l", .scan "r"]
#guard step pass antiFalse == antiFalse
#guard step pass antiUnknown == antiUnknown
#guard eval db antiFalse == db "l"
#guard eval db antiUnknown == db "l"

-- Outer joins with false / unknown return NULL-padded rows (NOT empty!)
private def leftOuterFalse : Graph := [.join (.left 2) (.const false) 0 1, .scan "l", .scan "r"]
private def leftOuterUnknown : Graph := [.join (.left 2) .unknown 0 1, .scan "l", .scan "r"]
private def rightOuterFalse : Graph := [.join (.right 2) (.const false) 0 1, .scan "l", .scan "r"]
private def fullOuterFalse : Graph := [.join (.full 2 2) (.const false) 0 1, .scan "l", .scan "r"]

#guard step pass leftOuterFalse == leftOuterFalse
#guard step pass leftOuterUnknown == leftOuterUnknown
#guard step pass rightOuterFalse == rightOuterFalse
#guard step pass fullOuterFalse == fullOuterFalse
#guard !(eval db leftOuterFalse).isEmpty
#guard !(eval db rightOuterFalse).isEmpty
#guard !(eval db fullOuterFalse).isEmpty

-- Satisfiable filter, inner join, and semi join remain untouched
private def liveFilter : Graph := [.filter (.gt c0 (.lit 1)) 0, .scan "l"]
private def liveInner : Graph := [.join .inner (.gt c3 c0) 0 1, .scan "l", .scan "r"]
private def liveSemi : Graph := [.join .semi (.gt c3 c0) 0 1, .scan "l", .scan "r"]
#guard step pass liveFilter == liveFilter
#guard step pass liveInner == liveInner
#guard step pass liveSemi == liveSemi

-- Missing source schema: safe fallback keeps node unchanged
private def missingSource : Graph := [.filter (.const false) 0, .scan "missing"]
#guard validate sources missingSource == none
#guard pass.apply missingSource == missingSource
#guard step pass missingSource == missingSource

-- Ill-typed calc: safe fallback keeps node unchanged and does NOT fabricate a schema
private def illTypedCalc : Graph := [.calc (.const false) [.col 99] 0, .scan "l"]
#guard validate sources illTypedCalc == none
#guard pass.apply illTypedCalc == illTypedCalc
#guard validate sources (step pass illTypedCalc) == none

-- Invalid dangling reference: stays invalid and unchanged
private def invalidFilter : Graph := [.filter (.const false) 5]
#guard !valid invalidFilter
#guard pass.apply invalidFilter == invalidFilter
#guard !valid (step pass invalidFilter)

/-! ## 5. Edge Schemas, Empty Tables, Rich Types, Cascading Empty, `typedEmptyAt` & HEP -/

-- Rich/complex types (`array`, `record`, `map`)
private def richFilterFalse : Graph := [.filter (.const false) 0, .scan "rich"]
#guard validate sources richFilterFalse == some richSchema
#guard step pass richFilterFalse == [.values richSchema [], .values [] []]
#guard validate sources (step pass richFilterFalse) == some richSchema

-- Empty input table
private def emptyInputFilter : Graph := [.filter .unknown 0, .scan "empty"]
#guard validate sources (step pass emptyInputFilter) == some leftSchema
#guard eval db (step pass emptyInputFilter) == []

-- Zero-column schema & zero-column calc
private def zeroColFilter : Graph := [.filter (.const false) 0, .scan "zero"]
private def zeroColCalc : Graph := [.calc .unknown [] 0, .scan "l"]
#guard validate sources zeroColFilter == some []
#guard step pass zeroColFilter == [.values [] [], .values [] []]
#guard validate sources (step pass zeroColFilter) == some []
#guard validate sources zeroColCalc == some []
#guard step pass zeroColCalc == [.values [] [], .values [] []]
#guard validate sources (step pass zeroColCalc) == some []

-- Cascading false/unknown stack: filter over calc over inner join
private def cascadeEmpty : Graph := [
  .filter (.const false) 0,
  .calc .unknown [c1, c3] 0,
  .join .inner (.const false) 0 1,
  .scan "l",
  .scan "r"
]
#guard validate sources cascadeEmpty == some [.scalar .text, .number]
#guard step pass cascadeEmpty ==
  [.values [.scalar .text, .number] [], .values [] [], .values [] [], .values [] [], .values [] []]
#guard validate sources (step pass cascadeEmpty) == some [.scalar .text, .number]

-- Targeted single-node `typedEmptyAt`: only rewrites chosen producer id
private def twoEmptyBranches : Graph := [
  .union true 0 1,                        -- id 3
  .filter (.const false) 1,               -- id 2
  .filter .unknown 0,                     -- id 1
  .scan "l"                               -- id 0
]
#guard validate sources twoEmptyBranches == some leftSchema
#guard step (typedEmptyAt sources 1) twoEmptyBranches == [
  .union true 0 1,
  .filter (.const false) 1,
  .values leftSchema [],
  .scan "l"
]
#guard validate sources (step (typedEmptyAt sources 1) twoEmptyBranches) == some leftSchema
#guard eval db (step (typedEmptyAt sources 1) twoEmptyBranches) == eval db twoEmptyBranches

-- HEP fixed-point convergence & composition with `scalarNormalize`
#guard (hepRun [pass] multiPlan 10).reason == .fixedPoint
#guard (hepRun [pass] multiPlan 10).rounds == 2

private def contraFilter : Graph := [
  .filter (.and (.gt c0 (.lit 5)) (.gt (.lit 3) c0)) 0,
  .scan "l"
]
private def nullEqInner : Graph := [
  .join .inner (.eq c0 (.lit .null)) 0 1,
  .scan "l",
  .scan "r"
]
private def contraCalc : Graph := [
  .calc (.and (.eq c0 (.lit 1)) (.eq c0 (.lit 2))) calcExprs 0,
  .scan "l"
]

#guard hepGraph [scalarNormalize, pass] contraFilter 10 == [.values leftSchema [], .values [] []]
#guard validate sources (hepGraph [scalarNormalize, pass] contraFilter 10) == some leftSchema
#guard eval db (hepGraph [scalarNormalize, pass] contraFilter 10) == eval db contraFilter

#guard hepGraph [scalarNormalize, pass] nullEqInner 10 ==
  [.values (leftSchema ++ rightSchema) [], .values [] [], .values [] []]
#guard validate sources (hepGraph [scalarNormalize, pass] nullEqInner 10) ==
  some (leftSchema ++ rightSchema)
#guard eval db (hepGraph [scalarNormalize, pass] nullEqInner 10) == eval db nullEqInner

#guard hepGraph [scalarNormalize, pass] contraCalc 10 == [.values calcOutSchema [], .values [] []]
#guard validate sources (hepGraph [scalarNormalize, pass] contraCalc 10) == some calcOutSchema
#guard eval db (hepGraph [scalarNormalize, pass] contraCalc 10) == eval db contraCalc

/-! ## 6. Universally Quantified Theorem Examples -/

example (src : Schemas) (d : DB) (g : Graph) :
    eval d (step (typedEmpty src) g) = eval d g :=
  step_typedEmpty_sound src d g

example (src : Schemas) (g : Graph) (s : Schema) (h : validate src g = some s) :
    validate src (step (typedEmpty src) g) = some s :=
  step_typedEmpty_validate src g s h

example (src : Schemas) (g : Graph) :
    tabulate (Node.schema src) ((typedEmptyLocal src).visit g) =
      tabulate (Node.schema src) g :=
  typedEmpty_tabulate src g

example (src : Schemas) (m : MultiRoot) (ss : List Schema)
    (h : m.validate src = some ss) :
    (MultiRoot.step (typedEmpty src) m).validate src = some ss :=
  typedEmpty_multiRoot_step_validate src m ss h

example (src : Schemas) (m : MultiRoot) (d : DB) :
    (MultiRoot.step (typedEmpty src) m).eval d = m.eval d :=
  typedEmpty_multiRoot_step_sound src m d

example (src : Schemas) (m : MultiRoot) :
    (typedEmpty src).run ((typedEmpty src).run m) = (typedEmpty src).run m :=
  typedEmpty_run_idem src m

example (src : Schemas) (id : Nat) (m : MultiRoot) (ss : List Schema)
    (h : m.validate src = some ss) :
    (MultiRoot.step (typedEmptyAt src id) m).validate src = some ss :=
  typedEmptyAt_multiRoot_step_validate src id m ss h

end SummonDB.Tests.Rules.Scalar.TypedEmpty
