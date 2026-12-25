/-
OEIS A404023, term 11: block sizes {1,2,3,4}.
-/
import Allocator.Certificates

namespace A404023

open Allocator

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def win11 : String := include_str "../certs/A404023/n11_L20.win"

def lose11 : String := include_str "../certs/A404023/n11_L19.lose"

/-- a(11) = 20. Uses `native_decide` twice. -/
theorem a11 : IsN 11 [1, 2, 3, 4] 20 :=
  isN_of_text_certs (N := 19) (cap := 255642) (txt := lose11) (D := winData [1, 2, 3, 4] 20 11 win11)
    (by native_decide) (by native_decide)

end A404023
