import SummonDB.Semantics.Aggregates
import SummonDB.IR.Windows.Core

namespace SummonDB

private def bounded {α : Type} [LE α] [DecidableLE α] (lo hi : Option α) (x : α) :=
  lo.all (fun a => decide (a ≤ x)) && hi.all (fun b => decide (x ≤ b))

def Frame.rowsAt (keys : List SortKey) (rows : Table) (r : Row) (i : Nat) : Frame → Table
  | .rows lo hi => rows.zipIdx.filterMap fun (x,j) =>
    if bounded lo hi ((j : Int) - i) then some x else none
  | .range lo hi =>
    rows.filter fun x =>
      match keys with
      | [] => true
      | k :: _ =>
        let ord := compareRows x r keys
        let withinPeers := (lo.isNone || ord != .lt) && (hi.isNone || ord != .gt)
        if !lo.any (· != 0) && !hi.any (· != 0) then withinPeers else
        match (Row.atCol x k.col).number?, (Row.atCol r k.col).number? with
        | some a, some b => bounded lo hi (if k.descending then b-a else a-b)
        | _, _ => withinPeers

def WindowFn.run (keys : List SortKey) (rows : Table) (r : Row) (i : Nat) : WindowFn → Cell
  | .rowNumber => .num (i+1)
  | .rank => .num ((rows.takeWhile (fun a => compareRows a r keys == .lt)).length + 1)
  | .denseRank =>
    let prev := rows.takeWhile (fun a => compareRows a r keys == .lt)
    .num ((distinctBy (fun a b => compareRows a b keys == .eq) prev).length + 1)
  | .lead c d v => (rows[i+d]?.map (fun x => Row.atCol x c)).getD v
  | .lag c d v => if d > i then v else (rows[i-d]?.map (fun x => Row.atCol x c)).getD v
  | .aggregate call frame => call.run (frame.rowsAt keys rows r i)

def Window.run (w : Window) (t : Table) : Table :=
  let key := fun r => w.partitionBy.map (Row.atCol r)
  (t.map key).eraseDups.flatMap fun k =>
    let rows := orderRows w.order (t.filter fun r => key r == k)
    rows.zipIdx.map fun (r,i) => r ++ w.functions.map (WindowFn.run w.order rows r i)

end SummonDB
