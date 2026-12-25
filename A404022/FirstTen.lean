import A404022.Terms1to5
import A404022.Terms6to10

namespace A404022

open Allocator

/-- A404022(n) for n = 1..10: 1, 2, 4, 6, 7, 9, 11, 13, 14, 16. -/
theorem first_ten :
    IsN 1 [1, 2, 3] 1 ∧
    IsN 2 [1, 2, 3] 2 ∧
    IsN 3 [1, 2, 3] 4 ∧
    IsN 4 [1, 2, 3] 6 ∧
    IsN 5 [1, 2, 3] 7 ∧
    IsN 6 [1, 2, 3] 9 ∧
    IsN 7 [1, 2, 3] 11 ∧
    IsN 8 [1, 2, 3] 13 ∧
    IsN 9 [1, 2, 3] 14 ∧
    IsN 10 [1, 2, 3] 16 :=
  ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩

end A404022
