/-
OEIS A404023, term 13: block sizes {1,2,3,4}.
The check is split over the files in Term13/.
-/
import A404023.Term13.Lose
import A404023.Term13.Win0
import A404023.Term13.Win1
import A404023.Term13.Win2
import A404023.Term13.Win3

namespace A404023

open Allocator

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- a(13) = 24. Uses `native_decide` five times. -/
theorem a13 : IsN 13 [1, 2, 3, 4] 24 :=
  isN_of_text_certs lose13_ok (checkWin_of_four win13_part0 win13_part1 win13_part2 win13_part3)

end A404023
