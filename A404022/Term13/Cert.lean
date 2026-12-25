/-
OEIS A404022, term 13: block sizes {1,2,3}.
The certificate texts.
-/
import Allocator.Certificates

namespace A404022

open Allocator

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def win13 : String := include_str "../../certs/A404022/n13_L22.win"

def lose13 : String := include_str "../../certs/A404022/n13_L21.lose"

/-- The set of boards described by the .win file. -/
def winSet13 : WinData := winData [1, 2, 3] 22 13 win13

end A404022
