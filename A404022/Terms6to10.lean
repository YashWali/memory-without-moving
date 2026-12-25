/-
OEIS A404022, terms 6 to 10: block sizes {1,2,3}.
-/
import Allocator.Certificates

namespace A404022

open Allocator

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def win6 : String := include_str "../certs/A404022/n6_L9.win"

def lose6 : String := include_str "../certs/A404022/n6_L8.lose"

/-- a(6) = 9. Uses `native_decide` twice. -/
theorem a6 : IsN 6 [1, 2, 3] 9 :=
  isN_of_text_certs (N := 8) (cap := 195) (txt := lose6) (D := winData [1, 2, 3] 9 6 win6)
    (by native_decide) (by native_decide)

def win7 : String := include_str "../certs/A404022/n7_L11.win"

def lose7 : String := include_str "../certs/A404022/n7_L10.lose"

/-- a(7) = 11. Uses `native_decide` twice. -/
theorem a7 : IsN 7 [1, 2, 3] 11 :=
  isN_of_text_certs (N := 10) (cap := 588) (txt := lose7) (D := winData [1, 2, 3] 11 7 win7)
    (by native_decide) (by native_decide)

def win8 : String := include_str "../certs/A404022/n8_L13.win"

def lose8 : String := include_str "../certs/A404022/n8_L12.lose"

/-- a(8) = 13. Uses `native_decide` twice. -/
theorem a8 : IsN 8 [1, 2, 3] 13 :=
  isN_of_text_certs (N := 12) (cap := 2602) (txt := lose8) (D := winData [1, 2, 3] 13 8 win8)
    (by native_decide) (by native_decide)

def win9 : String := include_str "../certs/A404022/n9_L14.win"

def lose9 : String := include_str "../certs/A404022/n9_L13.lose"

/-- a(9) = 14. Uses `native_decide` twice. -/
theorem a9 : IsN 9 [1, 2, 3] 14 :=
  isN_of_text_certs (N := 13) (cap := 11959) (txt := lose9) (D := winData [1, 2, 3] 14 9 win9)
    (by native_decide) (by native_decide)

def win10 : String := include_str "../certs/A404022/n10_L16.win"

def lose10 : String := include_str "../certs/A404022/n10_L15.lose"

/-- a(10) = 16. Uses `native_decide` twice. -/
theorem a10 : IsN 10 [1, 2, 3] 16 :=
  isN_of_text_certs (N := 15) (cap := 46719) (txt := lose10) (D := winData [1, 2, 3] 16 10 win10)
    (by native_decide) (by native_decide)

end A404022
