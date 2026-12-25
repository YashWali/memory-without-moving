/-
OEIS A404023, term 12: block sizes {1,2,3,4}.
22 cells are enough: part 1 of 4 of the check.
-/
import A404023.Term12.Cert

namespace A404023

open Allocator

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem win12_part0 : checkWinPart 12 [1, 2, 3, 4] 22 winSet12 4 0 = true := by native_decide

end A404023
