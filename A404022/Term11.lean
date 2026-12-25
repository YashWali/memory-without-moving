/-
OEIS A404022, term 11: block sizes {1,2,3}.
-/
import Allocator.Certificates

namespace A404022

open Allocator

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def win11 : String := include_str "../certs/A404022/n11_L18.win"

def lose11 : String := include_str "../certs/A404022/n11_L17.lose"

/-- a(11) = 18. Uses `native_decide` twice. -/
theorem a11 : IsN 11 [1, 2, 3] 18 :=
  isN_of_text_certs (N := 17) (cap := 162300) (txt := lose11) (D := winData [1, 2, 3] 18 11 win11)
    (by native_decide) (by native_decide)

end A404022
