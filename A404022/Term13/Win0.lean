/-
OEIS A404022, term 13: block sizes {1,2,3}.
22 cells are enough: part 1 of 4 of the check.
-/
import A404022.Term13.Cert

namespace A404022

open Allocator

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem win13_part0 : checkWinPart 13 [1, 2, 3] 22 winSet13 4 0 = true := by native_decide

end A404022
