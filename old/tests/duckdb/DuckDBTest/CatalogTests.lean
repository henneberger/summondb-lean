import DuckDBTest.Inventory
import SummonDB.Semantics.Builtin

open SummonDB DuckDBTest.IR

#guard signatures.length == 3331
#guard Catalog.fixed.length == 2225 && Catalog.deferred.length == 734
#guard Catalog.typeCount == 95 && Catalog.canonical? "bool" == some "BOOLEAN"
#guard (lookup .scalar "LENGTH").length == 3
#guard (lookup .window "rank").length > 0
#guard (lookup .table "range").length > 0

#guard (Catalog.signature? .scalar "length" ["VARCHAR"]).map (·.result) == some "BIGINT"
#guard (Catalog.signature? .scalar "length" ["ANY[]"]).isNone
#guard (Catalog.lookup .scalar "length").any fun e => !e.verified && e.args == ["ANY[]"]
#guard Builtin.eval .charLength (.text "é🌿") .null == 2
#guard Builtin.eval .charLength .null .null == .null
#guard Builtin.eval lower (.text "AÉΣ") .null == .text "aéσ"
#guard Builtin.eval upper (.text "aéσ") .null == .text "AÉΣ"
#guard Builtin.eval lower .null .null == .null
#guard Catalog.stable .aggregate "sum" "HUGEINT" ["INTEGER"]
#guard !Catalog.stable .aggregate "sum" "BIGINT" ["INTEGER"]
#guard !Catalog.stable .scalar "random" "DOUBLE" []
#guard !Catalog.stable .aggregate "avg" "DECIMAL" ["DECIMAL"]
