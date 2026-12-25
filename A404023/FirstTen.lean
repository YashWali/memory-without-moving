import A404023.Terms1to5
import A404023.Terms6to10

namespace A404023

open Allocator

/-- A404023(n) for n = 1..10: 1, 2, 4, 6, 8, 9, 12, 14, 15, 18. -/
theorem first_ten :
    IsN 1 [1, 2, 3, 4] 1 ∧
    IsN 2 [1, 2, 3, 4] 2 ∧
    IsN 3 [1, 2, 3, 4] 4 ∧
    IsN 4 [1, 2, 3, 4] 6 ∧
    IsN 5 [1, 2, 3, 4] 8 ∧
    IsN 6 [1, 2, 3, 4] 9 ∧
    IsN 7 [1, 2, 3, 4] 12 ∧
    IsN 8 [1, 2, 3, 4] 14 ∧
    IsN 9 [1, 2, 3, 4] 15 ∧
    IsN 10 [1, 2, 3, 4] 18 :=
  ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩

end A404023
