import SummonDB.Portfolio.Iceberg

open SummonDB.Portfolio.Iceberg SummonDB.Portfolio.Fold

-- The optimizer can join customers to suppliers first. The selective
-- spanning tree alone would price just six million rows for this cycle.
private def pin (name : String) (rows : Nat) (keys : List (String × Nat)) : Pin :=
  ⟨name,name,"snapshot","schema",#[],rows,keys,none⟩

private def pins := [
  pin "buyers" 150000 [("id",150000),("region",25)],
  pin "items" 6000000 [("order_id",1500000),("vendor",10000)],
  pin "purchases" 1500000 [("id",1500000),("buyer",100000)],
  pin "vendors" 10000 [("id",10000),("region",25)]]

private def chain : Candidate :=
  {fact := "buyers", deps := ["items","purchases","vendors"], keys := ["region"],
   readers := [], build := "", edges := [
     ((0,"id"),(2,"buyer")), ((2,"id"),(1,"order_id")), ((1,"vendor"),(3,"id"))]}

private def cyclePlan := {chain with edges := ((0,"region"),(3,"region")) :: chain.edges}
private def scratch (c : Candidate) :=
  workingRows pins c (fun n => ((pins.find? (·.name == n)).map Pin.records).getD 0) * 48

#guard scratch chain < 4000000000
#guard scratch cyclePlan > 4000000000
