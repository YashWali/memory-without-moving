/-
OEIS A404023, term 12: block sizes {1,2,3,4}.
21 cells are not enough.
-/
import A404023.Term12.Cert

namespace A404023

open Allocator

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem lose12_ok : checkLoseText 12 [1, 2, 3, 4] 21 1366706 lose12 = true := by native_decide

end A404023
