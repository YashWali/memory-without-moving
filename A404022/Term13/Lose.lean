/-
OEIS A404022, term 13: block sizes {1,2,3}.
21 cells are not enough.
-/
import A404022.Term13.Cert

namespace A404022

open Allocator

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem lose13_ok : checkLoseText 13 [1, 2, 3] 21 1360427 lose13 = true := by native_decide

end A404022
