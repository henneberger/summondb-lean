import SummonDB.Rewrite.Registry.Core

namespace SummonDB.DAG

/-!
## Interleaved MSTVF execution attachment (`phys.interleaved-mstvf`)

An MSTVF is represented by a `tableFunctionScan`. Interleaved execution materializes the
opaque function once, before downstream joins, aggregations, and memory grants are planned.
The existing `tableSpool` node is that materialization boundary: its execution is the
identity on its input, exposing the function's exact rows (including NULLs, duplicates,
order, and schema) to every downstream consumer without any literal stand-in.

For an MSTVF scan whose independent materialization is safe (`fn.size ≤ cap`), the local
rewrite replaces the scan node with `tableSpool 0`. In the rebuilt suffix, reference `0`
addresses the original scan immediately before it, so the spool exposes the scan's exact
table. `Expansion.rebuild` maps all downstream consumers and every ordered output root to
this materialized node; shared scans materialize once and repeated/ordered roots read the
same table. Scans above the cap are the valid near-miss and remain unchanged.

This is an ordinary registered `Expansion` over the existing DAG primitives; no architecture
change, literal table, or alternative optimizer is introduced. -/

/-- Interleaved execution expansion for `phys.interleaved-mstvf`. -/
def interleaved (cap : Nat) : Expansion where
  apply _ n := match n with
    | .tableFunctionScan fn =>
      if fn.size ≤ cap then .keep (.tableSpool 0) else .keep n
    | _ => .keep n
  sound db g n := by
    cases n with
    | tableFunctionScan fn =>
      unfold interleaved
      split
      · change read (tables db [Node.tableSpool 0]) 0 =
          (Node.tableFunctionScan fn).exec db (read (tables db g))
        simp [Node.exec, tables_cons, read]
      · rfl
    | _ => rfl

/-- Registered catalog rule for `phys.interleaved-mstvf`. -/
def interleavedRule : Rule :=
  .ofExpansion ⟨"phys.interleaved-mstvf", "access", [.explore], 14,
    fun | .tableFunctionScan _ => true | _ => false⟩ (interleaved 4096)

end SummonDB.DAG
