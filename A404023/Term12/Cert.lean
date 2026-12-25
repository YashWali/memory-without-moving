/-
OEIS A404023, term 12: block sizes {1,2,3,4}.
The certificate texts.
-/
import Allocator.Certificates

namespace A404023

open Allocator

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def win12 : String := include_str "../../certs/A404023/n12_L22.win"

def lose12 : String := include_str "../../certs/A404023/n12_L21.lose"

/-- The set of boards described by the .win file. -/
def winSet12 : WinData := winData [1, 2, 3, 4] 22 12 win12

end A404023
