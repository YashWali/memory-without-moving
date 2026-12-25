/-
OEIS A404022, term 14: block sizes {1,2,3}.
The certificate texts.
-/
import Allocator.Certificates

namespace A404022

open Allocator

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def win14 : String := include_str "../../certs/A404022/n14_L23.win"

def lose14 : String := include_str "../../certs/A404022/n14_L22.lose"

/-- The set of boards described by the .win file. -/
def winSet14 : WinData := winData [1, 2, 3] 23 14 win14

end A404022
