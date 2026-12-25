/-
OEIS A404022: all 14 terms. Run scripts/unpack.sh before building this file.
-/
import A404022.FirstTen
import A404022.Term11
import A404022.Term12
import A404022.Term13
import A404022.Term14

namespace A404022

open Allocator

/-- A404022(n) for n = 1..14: 1, 2, 4, 6, 7, 9, 11, 13, 14, 16, 18, 20, 22, 23. -/
theorem all_terms :
    IsN 1 [1, 2, 3] 1 ∧
    IsN 2 [1, 2, 3] 2 ∧
    IsN 3 [1, 2, 3] 4 ∧
    IsN 4 [1, 2, 3] 6 ∧
    IsN 5 [1, 2, 3] 7 ∧
    IsN 6 [1, 2, 3] 9 ∧
    IsN 7 [1, 2, 3] 11 ∧
    IsN 8 [1, 2, 3] 13 ∧
    IsN 9 [1, 2, 3] 14 ∧
    IsN 10 [1, 2, 3] 16 ∧
    IsN 11 [1, 2, 3] 18 ∧
    IsN 12 [1, 2, 3] 20 ∧
    IsN 13 [1, 2, 3] 22 ∧
    IsN 14 [1, 2, 3] 23 :=
  ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩

#print axioms all_terms

end A404022
