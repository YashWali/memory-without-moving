/-
OEIS A404023, term 13: block sizes {1,2,3,4}.
23 cells are not enough.
-/
import A404023.Term13.Cert

namespace A404023

open Allocator

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem lose13_ok : checkLoseText 13 [1, 2, 3, 4] 23 6016673 lose13 = true := by native_decide

end A404023
