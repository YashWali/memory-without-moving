/-
OEIS A404022, term 14: block sizes {1,2,3}.
22 cells are not enough.
-/
import A404022.Term14.Cert

namespace A404022

open Allocator

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem lose14_ok : checkLoseText 14 [1, 2, 3] 22 10325892 lose14 = true := by native_decide

end A404022
