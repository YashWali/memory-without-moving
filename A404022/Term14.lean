/-
OEIS A404022, term 14: block sizes {1,2,3}.
The check is split over the files in Term14/.
-/
import A404022.Term14.Lose
import A404022.Term14.Win0
import A404022.Term14.Win1
import A404022.Term14.Win2
import A404022.Term14.Win3

namespace A404022

open Allocator

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- a(14) = 23. Uses `native_decide` five times. -/
theorem a14 : IsN 14 [1, 2, 3] 23 :=
  isN_of_text_certs lose14_ok (checkWin_of_four win14_part0 win14_part1 win14_part2 win14_part3)

end A404022
