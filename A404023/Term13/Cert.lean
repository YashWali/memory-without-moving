/-
OEIS A404023, term 13: block sizes {1,2,3,4}.
The certificate texts.
-/
import Allocator.Certificates

namespace A404023

open Allocator

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def win13 : String := include_str "../../certs/A404023/n13_L24.win"

def lose13 : String := include_str "../../certs/A404023/n13_L23.lose"

/-- The set of boards described by the .win file. -/
def winSet13 : WinData := winData [1, 2, 3, 4] 24 13 win13

end A404023
