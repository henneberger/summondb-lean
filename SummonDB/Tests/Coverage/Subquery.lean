import SummonDB.Tests.Integration.Relational

namespace SummonDB.Tests.Integration

def subqueryTopics : List (String × String × String) :=
  [("subq.count-gt-zero-to-exists", "subq.count-gt-zero-to-exists",
      "Replace a global COUNT(*) > 0 semijoin condition by existence of a source row"),
   ("subq.sj-table-pullout", "subq.sj-table-pullout",
      "Substitute a singleton VALUES relation into a semijoin condition")]

end SummonDB.Tests.Integration
