/-
OEIS A404022, term 12: block sizes {1,2,3}.
19 cells are not enough.
-/
import A404022.Term12.Cert

namespace A404022

open Allocator

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem lose12_ok : checkLoseText 12 [1, 2, 3] 19 486388 lose12 = true := by native_decide

end A404022
