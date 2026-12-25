/-
OEIS A404022, term 12: block sizes {1,2,3}.
20 cells are enough: part 4 of 4 of the check.
-/
import A404022.Term12.Cert

namespace A404022

open Allocator

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem win12_part3 : checkWinPart 12 [1, 2, 3] 20 winSet12 4 3 = true := by native_decide

end A404022
