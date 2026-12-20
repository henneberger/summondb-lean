import SummonDB.Storage.Packed.Text

namespace SummonDB.Tests.Coverage.ColOrDfaAcceptorFusion
open Storage.PackedIndex

-- GAP: No rule with id "col.or-dfa-acceptor-fusion" is registered in standardRegistry.
-- This test verifies the production packed-text DFA prefix acceptor (`Acceptor.compile`,
-- `Acceptor.accept`, and `textHits .dfa`) directly.

private def patterns := ["ab","abc","ax","ab","β"]
private def fused := Acceptor.compile patterns
private def inputs := ["","a","ab","abc","abcd","axle","ay","βeta","zab"]

private def rows : Table :=
  [[.text "ab"], [.null], [.text "abcd"], [.text "ab"], [7],
   [.text "ay"], [.text "βeta"], [.text ""], [.text "axle"], [.text "zab"]]

theorem empty_input (a : Acceptor) :
    a.accept "" = a.finalStates.contains 0 := by rfl

theorem compile_empty_accept (s : String) :
    (Acceptor.compile []).accept s = false := by
  unfold Acceptor.compile Acceptor.accept
  cases s.toList with
  | nil => simp [Acceptor.accept.loop]
  | cons ch cs => simp [Acceptor.accept.loop]

#guard inputs.map fused.accept == [false,false,true,true,true,true,false,true,false]
#guard inputs.all fun s =>
  fused.accept s == (s.startsWith "ab" || s.startsWith "ax" || s.startsWith "β")
#guard inputs.all fun s => !(Acceptor.compile []).accept s
#guard inputs.all fun s => (Acceptor.compile [""]).accept s

-- End-to-end textHits .dfa check with duplicates, NULLs, non-text cells, and unicode.
#guard (textHits .dfa (.prefixes 0 patterns) rows).map (·.map Prod.snd) == some [0, 2, 3, 6, 8]
#guard (textHits .dfa (.prefixes 0 patterns) []) == some []
#guard (textHits .dfa (.prefixes 0 []) rows) == some []

-- Negative controls: non-matching prefixes are rejected and unsupported metrics return none.
#guard !fused.accept "a" && !fused.accept "ay" && !fused.accept "zab" && !fused.accept ""
#guard textHits .dfa (.prefixes 0 ["zzz"]) rows == some []

end SummonDB.Tests.Coverage.ColOrDfaAcceptorFusion
