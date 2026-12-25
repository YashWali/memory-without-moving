/-
OEIS A404022, term 14: block sizes {1,2,3}.
23 cells are enough: part 2 of 4 of the check.
-/
import A404022.Term14.Cert

namespace A404022

open Allocator

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem win14_part1 : checkWinPart 14 [1, 2, 3] 23 winSet14 4 1 = true := by native_decide

end A404022
