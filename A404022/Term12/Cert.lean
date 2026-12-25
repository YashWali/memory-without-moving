/-
OEIS A404022, term 12: block sizes {1,2,3}.
The certificate texts.
-/
import Allocator.Certificates

namespace A404022

open Allocator

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def win12 : String := include_str "../../certs/A404022/n12_L20.win"

def lose12 : String := include_str "../../certs/A404022/n12_L19.lose"

/-- The set of boards described by the .win file. -/
def winSet12 : WinData := winData [1, 2, 3] 20 12 win12

end A404022
