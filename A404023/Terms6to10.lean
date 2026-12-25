/-
OEIS A404023, terms 6 to 10: block sizes {1,2,3,4}.
-/
import Allocator.Certificates

namespace A404023

open Allocator

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def win6 : String := include_str "../certs/A404023/n6_L9.win"

def lose6 : String := include_str "../certs/A404023/n6_L8.lose"

/-- a(6) = 9. Uses `native_decide` twice. -/
theorem a6 : IsN 6 [1, 2, 3, 4] 9 :=
  isN_of_text_certs (N := 8) (cap := 138) (txt := lose6) (D := winData [1, 2, 3, 4] 9 6 win6)
    (by native_decide) (by native_decide)

def win7 : String := include_str "../certs/A404023/n7_L12.win"

def lose7 : String := include_str "../certs/A404023/n7_L11.lose"

/-- a(7) = 12. Uses `native_decide` twice. -/
theorem a7 : IsN 7 [1, 2, 3, 4] 12 :=
  isN_of_text_certs (N := 11) (cap := 802) (txt := lose7) (D := winData [1, 2, 3, 4] 12 7 win7)
    (by native_decide) (by native_decide)

def win8 : String := include_str "../certs/A404023/n8_L14.win"

def lose8 : String := include_str "../certs/A404023/n8_L13.lose"

/-- a(8) = 14. Uses `native_decide` twice. -/
theorem a8 : IsN 8 [1, 2, 3, 4] 14 :=
  isN_of_text_certs (N := 13) (cap := 3905) (txt := lose8) (D := winData [1, 2, 3, 4] 14 8 win8)
    (by native_decide) (by native_decide)

def win9 : String := include_str "../certs/A404023/n9_L15.win"

def lose9 : String := include_str "../certs/A404023/n9_L14.lose"

/-- a(9) = 15. Uses `native_decide` twice. -/
theorem a9 : IsN 9 [1, 2, 3, 4] 15 :=
  isN_of_text_certs (N := 14) (cap := 17567) (txt := lose9) (D := winData [1, 2, 3, 4] 15 9 win9)
    (by native_decide) (by native_decide)

def win10 : String := include_str "../certs/A404023/n10_L18.win"

def lose10 : String := include_str "../certs/A404023/n10_L17.lose"

/-- a(10) = 18. Uses `native_decide` twice. -/
theorem a10 : IsN 10 [1, 2, 3, 4] 18 :=
  isN_of_text_certs (N := 17) (cap := 57938) (txt := lose10) (D := winData [1, 2, 3, 4] 18 10 win10)
    (by native_decide) (by native_decide)

end A404023
