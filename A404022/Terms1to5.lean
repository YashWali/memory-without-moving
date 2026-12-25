/-
OEIS A404022, terms 1 to 5: block sizes {1,2,3}.
-/
import Allocator.Certificates

namespace A404022

open Allocator

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def win1 : Nat := 3

def lose1 : List (Board × Move) := [
  ([], .rq 1)]

/-- a(1) = 1. Checked by the Lean kernel. -/
theorem a1 : IsN 1 [1, 2, 3] 1 :=
  isN_of_certs (N := 0) (ops := listOps) (D := winDataNat [1, 2, 3] 1 1 win1) (lines := lose1)
    (by decide +kernel) (by decide +kernel)

def win2 : Nat := 31

def lose2 : List (Board × Move) := [
  ([.free], .rq 2)]

/-- a(2) = 2. Checked by the Lean kernel. -/
theorem a2 : IsN 2 [1, 2, 3] 2 :=
  isN_of_certs (N := 1) (ops := listOps) (D := winDataNat [1, 2, 3] 2 2 win2) (lines := lose2)
    (by decide +kernel) (by decide +kernel)

def win3 : Nat := 67105979

def lose3 : List (Board × Move) := [
  ([.free, .blk 1, .free], .rq 2),
  ([.free, .blk 1, .blk 1], .fr 2),
  ([.blk 1, .blk 1, .blk 1], .fr 0),
  ([.blk 1, .free, .blk 1], .rq 1),
  ([.free, .free, .blk 1], .rq 1),
  ([.free, .free, .free], .rq 1)]

/-- a(3) = 4. Checked by the Lean kernel. -/
theorem a3 : IsN 3 [1, 2, 3] 4 :=
  isN_of_certs (N := 3) (ops := listOps) (D := winDataNat [1, 2, 3] 4 3 win3) (lines := lose3)
    (by decide +kernel) (by decide +kernel)

def win4 : Nat := 21778071481795127682212731599743779516793

def lose4 : List (Board × Move) := [
  ([.free, .free, .blk 1, .free, .free], .rq 3),
  ([.free, .free, .blk 1, .free, .blk 1], .fr 4),
  ([.free, .free, .blk 1, .blk 1, .free], .fr 3),
  ([.free, .free, .blk 1, .blk 1, .blk 1], .fr 3),
  ([.free, .blk 1, .free, .blk 1, .free], .rq 2),
  ([.free, .blk 1, .free, .blk 1, .blk 1], .fr 4),
  ([.free, .blk 1, .blk 1, .free, .blk 1], .fr 1),
  ([.blk 1, .free, .blk 1, .free, .blk 1], .fr 0),
  ([.blk 1, .free, .blk 1, .blk 1, .blk 1], .fr 0),
  ([.blk 1, .blk 1, .free, .blk 1, .blk 1], .fr 0),
  ([.blk 1, .free, .free, .blk 1, .blk 1], .rq 1),
  ([.free, .free, .free, .blk 1, .blk 1], .rq 1),
  ([.free, .blk 1, .free, .free, .blk 1], .rq 1),
  ([.blk 1, .free, .free, .free, .blk 1], .rq 1),
  ([.free, .free, .free, .free, .blk 1], .rq 1),
  ([.free, .free, .free, .blk 1, .free], .rq 1),
  ([.free, .free, .free, .free, .free], .rq 1)]

/-- a(4) = 6. Checked by the Lean kernel. -/
theorem a4 : IsN 4 [1, 2, 3] 6 :=
  isN_of_certs (N := 5) (ops := listOps) (D := winDataNat [1, 2, 3] 6 4 win4) (lines := lose4)
    (by decide +kernel) (by decide +kernel)

def win5 : Nat := 19701003097697715552611955055064132885278139400496779817841515009033498530424018246249259412338072527486925908475871

def lose5 : List (Board × Move) := [
  ([.free, .free, .blk 1, .free, .free, .blk 1], .rq 3),
  ([.free, .free, .blk 1, .free, .blk 1, .free], .rq 3),
  ([.free, .free, .blk 1, .free, .blk 1, .blk 1], .fr 4),
  ([.free, .free, .blk 1, .blk 1, .free, .free], .rq 3),
  ([.free, .free, .blk 1, .blk 1, .free, .blk 1], .fr 3),
  ([.free, .free, .blk 1, .blk 1, .blk 1, .blk 1], .fr 3),
  ([.free, .free, .blk 1, .blk 1, .blk 2], .fr 4),
  ([.free, .free, .blk 1, .blk 2, .blk 1], .fr 3),
  ([.free, .free, .blk 2, .free, .free], .rq 3),
  ([.free, .free, .blk 2, .free, .blk 1], .fr 5),
  ([.free, .free, .blk 2, .blk 1, .free], .fr 4),
  ([.free, .free, .blk 2, .blk 2], .fr 4),
  ([.free, .blk 1, .free, .free, .blk 1, .free], .rq 3),
  ([.free, .blk 1, .free, .free, .blk 1, .blk 1], .fr 5),
  ([.free, .blk 1, .free, .blk 1, .free, .blk 1], .fr 5),
  ([.free, .blk 1, .free, .blk 1, .blk 1, .blk 1], .fr 3),
  ([.free, .blk 1, .free, .blk 1, .blk 2], .fr 4),
  ([.free, .blk 1, .free, .blk 2, .free], .rq 2),
  ([.free, .blk 1, .free, .blk 2, .blk 1], .fr 5),
  ([.free, .blk 1, .blk 2, .free, .blk 1], .fr 1),
  ([.free, .blk 1, .blk 2, .blk 2], .fr 1),
  ([.blk 1, .free, .free, .blk 1, .free, .blk 1], .fr 5),
  ([.blk 1, .free, .free, .blk 1, .blk 1, .blk 1], .fr 4),
  ([.blk 1, .free, .free, .blk 1, .blk 2], .fr 4),
  ([.blk 1, .free, .blk 1, .blk 2, .blk 1], .fr 0),
  ([.blk 1, .free, .blk 2, .free, .blk 1], .fr 0),
  ([.blk 1, .blk 1, .free, .blk 2, .blk 1], .fr 0),
  ([.free, .free, .free, .blk 1, .blk 1, .blk 1], .rq 1),
  ([.free, .free, .free, .blk 1, .blk 2], .rq 1),
  ([.free, .blk 1, .free, .free, .free, .blk 1], .rq 2),
  ([.free, .blk 1, .free, .free, .blk 2], .rq 2),
  ([.free, .blk 2, .blk 1, .blk 2], .fr 1),
  ([.blk 1, .free, .free, .blk 2, .blk 1], .rq 1),
  ([.blk 2, .free, .blk 1, .blk 2], .fr 0),
  ([.free, .free, .free, .free, .blk 1, .free], .rq 2),
  ([.free, .free, .free, .free, .blk 1, .blk 1], .fr 5),
  ([.free, .free, .free, .blk 1, .free, .blk 1], .rq 1),
  ([.free, .free, .blk 1, .free, .blk 2], .rq 2),
  ([.free, .free, .blk 1, .blk 2, .free], .rq 2),
  ([.blk 1, .free, .free, .free, .free, .blk 1], .rq 2),
  ([.free, .free, .free, .free, .free, .blk 1], .rq 1),
  ([.free, .free, .free, .blk 1, .free, .free], .rq 2),
  ([.free, .free, .free, .free, .free, .free], .rq 1)]

/-- a(5) = 7. Checked by the Lean kernel. -/
theorem a5 : IsN 5 [1, 2, 3] 7 :=
  isN_of_certs (N := 6) (ops := listOps) (D := winDataNat [1, 2, 3] 7 5 win5) (lines := lose5)
    (by decide +kernel) (by decide +kernel)

end A404022
