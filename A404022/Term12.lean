/-
OEIS A404022, term 12: block sizes {1,2,3}.
The check is split over the files in Term12/.
-/
import A404022.Term12.Lose
import A404022.Term12.Win0
import A404022.Term12.Win1
import A404022.Term12.Win2
import A404022.Term12.Win3

namespace A404022

open Allocator

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- a(12) = 20. Uses `native_decide` five times. -/
theorem a12 : IsN 12 [1, 2, 3] 20 :=
  isN_of_text_certs lose12_ok (checkWin_of_four win12_part0 win12_part1 win12_part2 win12_part3)

end A404022
