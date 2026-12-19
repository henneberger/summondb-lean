# SummonDB

A Lean 4.19 library for optimizing logical plans. Run `lake build` to check the proofs and the executable regression cases in [Tests.lean](SummonDB/Tests.lean). Mathlib is pinned to v4.19.0.

## Example

```lean
import SummonDB
open SummonDB

def input : Plan :=
  .filter (.gt (.col 0) (.lit 6))
    (.project [.mul (.col 0) (.lit 2)] (.scan "items"))
def stats : Stats := { rows := fun _ => 100, selectivity := fun _ => 1000 }

#eval perfect (model stats) schedule input
#eval bounded (model stats) schedule input 8
#eval hep schedule input 1

example (db : DB) :
    (perfect (model stats) schedule input).eval db = input.eval db :=
  perfect_sound _ _ _ db
```

The filter initially reads the projected column. Pushdown substitutes the multiplication into the predicate. At 10% selectivity this saves enough projection work to reduce estimated cost from 800 to 640. At 90% the repeated multiplication raises cost to 960, so the original wins.

## Dynamic programming and shared plans

Use `optimizeDP` for tree inputs and `DAG.optimize` for shared inputs. Both use [the dynamic program](SummonDB/DP.lean). Each stage adds the result of applying one pass to every surviving plan and retains the skip choices. A hash set merges structurally equal plans at that stage. The next pass processes each distinct state once. This keys the search by the complete plan so later consumers can affect the value of sharing.

- Exact mode retains all distinct states. `dp_matches_perfect` proves equality of minimum estimated cost with mask enumeration for tree plans. `DAG.optimal` proves minimality over all subsequences of the supplied DAG passes. Different equal-cost plans can win ties.
- Supplying `some k` selects beam search. It keeps at most k states after each pass and compares the final result with the original. Width zero returns the input. Beam width limits retained states per stage. The separate `bounded` API below limits mask count. Beam search can discard a temporarily expensive plan that would win later.
- Worst-case exact search remains exponential. In [DAGTests.lean](SummonDB/DAGTests.lean), 24 repeated pushdowns yield two distinct final states from 16,777,216 possible masks.

### DAG example

```lean
import SummonDB
open SummonDB

def graph : DAG.Graph :=
  [.unionAll 0 1, .filter (.gt (.col 0) (.lit 6)) 0,
   .project [.mul (.col 0) (.lit 2)] 0, .scan "items"]
def score : DAG.Graph → Nat :=
  DAG.cost { rows := fun _ => 100, selectivity := fun _ => 1000 } {}

#eval DAG.valid graph
#eval DAG.optimize score graph
#eval DAG.optimize score graph (DAG.perNode graph) (some 8)
#eval DAG.eval (fun _ => [[1], [4]]) graph
```

[Graph instructions](SummonDB/DAG.lean) are listed output first. Operand 0 refers to the next list entry, operand 1 to the entry after that, and so on. Every edge goes toward an older producer. In the example, the filter and union both read the same projection. Validate external inputs with `DAG.valid`. Out-of-range reads return an empty table under the total semantics. `DAG.optimize_valid` proves that optimization preserves valid references.

Execution materializes each instruction once and uses a list of cached results. The cost model sums local work once per slot. It assumes free reads of materialized tables and ignores memory pressure. The reference expansion `DAG.expand` can be exponential and is used only for comparison. `DAG.expand_correct` connects the two semantics.

[Graph passes](SummonDB/DAGRules.lean) can replace identical computations with aliases, simplify expressions, fuse filters into filters or joins and push predicates through projections. A backward pass replaces unused slots with zero-cost empty instructions, preserving offsets. [The optimizer](SummonDB/DAGSearch.lean) supports a whole-graph schedule and `DAG.perNode` for independent pushdown decisions. `DAG.optimize_sound` and `DAG.optimize_le` guarantee result preservation and cost no higher than the input for either mode.

## Tree schedule enumeration

| Entry point | Search space | Proven result |
| --- | --- | --- |
| `hep rs t n` | Execute the ordered program for n rounds | `hep_sound` preserves results |
| `bounded c rs t b` | Original plus at most b additional masks | `bounded_optimal` minimizes cost over this prefix, `bounded_mono` proves extra budget cannot raise cost |
| `perfect c rs t` | All subsequences of the supplied program | `perfect_optimal` minimizes cost over every reachable plan |

Each mask bit enables one whole pass, low bit first. The default eight bottom-up passes give 256 masks, possibly with duplicate outputs. Ties keep the earliest mask. Search generates candidates on demand. The budget counts masks, so it gives no wall-clock guarantee. Exhaustive work grows exponentially with program length. Extend or repeat the program to change the search space. Arbitrary equivalent plans and independent choices at individual tree nodes are outside this guarantee.

[Search.lean](SummonDB/Search.lean) defines reachability independently of mask enumeration and proves coverage in both directions. The selection proofs work for any natural-valued cost function. The correctness proofs hold even with inaccurate statistics. They establish equality of result lists for every database, including order and duplicate multiplicity.

## Semantics and extension points

- [IR.lean](SummonDB/IR.lean) defines scans, empty relations, projections, filters, UNION ALL and inner joins. Joins concatenate rows in left-major order. Rows contain unbounded integers. Columns are zero-based and missing columns evaluate to zero. Predicates are two-valued. There is no SQL NULL or schema checker.
- [Simplify.lean](SummonDB/Simplify.lean) proves constant folding, arithmetic identities, Boolean simplification and projection substitution.
- [Rules.lean](SummonDB/Rules.lean) implements filter pushdown through projections and unions, filter fusion including joins, filter swapping, simplification and pruning. Each new `Rule` must provide a proof of `Equivalent (apply t) t`. Use `Rule.bottomUp` to lift it to a tree pass.
- [Cost.lean](SummonDB/Cost.lean) uses scan cardinalities, predicate selectivity in basis points (default 5000), expression size and configurable operator weights. `Stats.collect db` supplies actual scan lengths. Selectivity estimates are global per predicate. Join cost assumes all pairs are examined. Cost units are estimates with no runtime calibration.
- [Aggregate.lean](SummonDB/Aggregate.lean) implements global COUNT(*), SUM and AVG as a separate root over an integer plan. COUNT and SUM return zero for empty input. AVG uses exact Mathlib rationals and returns `none` on empty input. Search costs the relational input only. `AggregatePlan.sound` lifts any input equivalence through the aggregate root.
