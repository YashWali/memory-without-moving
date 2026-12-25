/-
OEIS A404023, terms 1 to 5: block sizes {1,2,3,4}.
-/
import Allocator.Certificates

namespace A404023

open Allocator

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def win1 : Nat := 3

def lose1 : List (Board × Move) := [
  ([], .rq 1)]

/-- a(1) = 1. Checked by the Lean kernel. -/
theorem a1 : IsN 1 [1, 2, 3, 4] 1 :=
  isN_of_certs (N := 0) (ops := listOps) (D := winDataNat [1, 2, 3, 4] 1 1 win1) (lines := lose1)
    (by decide +kernel) (by decide +kernel)

def win2 : Nat := 31

def lose2 : List (Board × Move) := [
  ([.free], .rq 2)]

/-- a(2) = 2. Checked by the Lean kernel. -/
theorem a2 : IsN 2 [1, 2, 3, 4] 2 :=
  isN_of_certs (N := 1) (ops := listOps) (D := winDataNat [1, 2, 3, 4] 2 2 win2) (lines := lose2)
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
theorem a3 : IsN 3 [1, 2, 3, 4] 4 :=
  isN_of_certs (N := 3) (ops := listOps) (D := winDataNat [1, 2, 3, 4] 4 3 win3) (lines := lose3)
    (by decide +kernel) (by decide +kernel)

def win4 : Nat := 174224571858940757375465304124072107270899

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
theorem a4 : IsN 4 [1, 2, 3, 4] 6 :=
  isN_of_certs (N := 5) (ops := listOps) (D := winDataNat [1, 2, 3, 4] 6 4 win4) (lines := lose4)
    (by decide +kernel) (by decide +kernel)

def win5 : Nat := 2824013958708217496949108837648314320033120218332446721699727618039936948101286841435102516230639527834634883245701184237395868955029971603165613122082385878479059814175415263497333799845762669634050601532233347247998449

def lose5 : List (Board × Move) := [
  ([.free, .free, .free, .blk 1, .free, .free, .free], .rq 4),
  ([.free, .free, .free, .blk 1, .free, .free, .blk 1], .fr 6),
  ([.free, .free, .free, .blk 1, .free, .blk 1, .free], .fr 5),
  ([.free, .free, .free, .blk 1, .free, .blk 1, .blk 1], .fr 5),
  ([.free, .free, .free, .blk 1, .blk 1, .free, .free], .fr 4),
  ([.free, .free, .free, .blk 1, .blk 1, .free, .blk 1], .fr 4),
  ([.free, .free, .free, .blk 1, .blk 1, .blk 1, .free], .fr 4),
  ([.free, .free, .free, .blk 1, .blk 1, .blk 1, .blk 1], .fr 4),
  ([.free, .free, .blk 1, .free, .free, .blk 1, .free], .rq 3),
  ([.free, .free, .blk 1, .free, .free, .blk 1, .blk 1], .fr 6),
  ([.free, .free, .blk 1, .free, .blk 1, .free, .free], .rq 3),
  ([.free, .free, .blk 1, .free, .blk 1, .free, .blk 1], .fr 6),
  ([.free, .free, .blk 1, .free, .blk 1, .blk 1, .free], .fr 4),
  ([.free, .free, .blk 1, .free, .blk 1, .blk 1, .blk 1], .fr 4),
  ([.free, .free, .blk 1, .blk 1, .free, .free, .blk 1], .fr 2),
  ([.free, .blk 1, .free, .free, .blk 1, .free, .blk 1], .fr 6),
  ([.free, .blk 1, .free, .free, .blk 1, .blk 1, .free], .fr 5),
  ([.free, .blk 1, .free, .free, .blk 1, .blk 1, .blk 1], .fr 5),
  ([.free, .blk 1, .free, .blk 1, .free, .free, .blk 1], .fr 1),
  ([.free, .blk 1, .free, .blk 1, .free, .blk 1, .free], .fr 1),
  ([.free, .blk 1, .free, .blk 1, .free, .blk 1, .blk 1], .fr 1),
  ([.free, .blk 1, .blk 1, .free, .free, .blk 1, .blk 1], .fr 1),
  ([.free, .blk 1, .blk 1, .free, .blk 1, .free, .blk 1], .fr 1),
  ([.free, .blk 1, .blk 1, .blk 1, .free, .free, .blk 1], .fr 1),
  ([.blk 1, .free, .free, .blk 1, .free, .free, .blk 1], .fr 0),
  ([.blk 1, .free, .free, .blk 1, .free, .blk 1, .blk 1], .fr 0),
  ([.blk 1, .free, .free, .blk 1, .blk 1, .free, .blk 1], .fr 0),
  ([.blk 1, .free, .free, .blk 1, .blk 1, .blk 1, .blk 1], .fr 0),
  ([.blk 1, .free, .blk 1, .free, .free, .blk 1, .blk 1], .fr 0),
  ([.blk 1, .free, .blk 1, .free, .blk 1, .free, .blk 1], .fr 0),
  ([.blk 1, .free, .blk 1, .free, .blk 1, .blk 1, .blk 1], .fr 0),
  ([.blk 1, .blk 1, .free, .free, .blk 1, .blk 1, .blk 1], .fr 0),
  ([.blk 1, .blk 1, .free, .blk 1, .free, .blk 1, .blk 1], .fr 0),
  ([.blk 1, .free, .free, .free, .blk 1, .blk 1, .blk 1], .rq 1),
  ([.blk 1, .blk 1, .free, .free, .free, .blk 1, .blk 1], .rq 1),
  ([.free, .free, .free, .free, .blk 1, .blk 1, .blk 1], .rq 1),
  ([.free, .blk 1, .free, .free, .free, .blk 1, .blk 1], .rq 1),
  ([.free, .blk 1, .blk 1, .free, .free, .free, .blk 1], .rq 1),
  ([.blk 1, .free, .free, .free, .free, .blk 1, .blk 1], .rq 1),
  ([.blk 1, .free, .free, .free, .blk 1, .free, .blk 1], .rq 1),
  ([.free, .free, .free, .free, .free, .blk 1, .blk 1], .rq 1),
  ([.free, .free, .free, .free, .blk 1, .free, .blk 1], .rq 1),
  ([.free, .free, .free, .free, .blk 1, .blk 1, .free], .rq 1),
  ([.free, .free, .blk 1, .free, .free, .free, .blk 1], .rq 1),
  ([.free, .blk 1, .free, .free, .free, .free, .blk 1], .rq 1),
  ([.free, .blk 1, .free, .free, .free, .blk 1, .free], .rq 1),
  ([.blk 1, .free, .free, .free, .free, .free, .blk 1], .rq 1),
  ([.free, .free, .free, .free, .free, .free, .blk 1], .rq 1),
  ([.free, .free, .free, .free, .free, .blk 1, .free], .rq 1),
  ([.free, .free, .free, .free, .blk 1, .free, .free], .rq 1),
  ([.free, .free, .free, .free, .free, .free, .free], .rq 1)]

/-- a(5) = 8. Checked by the Lean kernel. -/
theorem a5 : IsN 5 [1, 2, 3, 4] 8 :=
  isN_of_certs (N := 7) (ops := listOps) (D := winDataNat [1, 2, 3, 4] 8 5 win5) (lines := lose5)
    (by decide +kernel) (by decide +kernel)

end A404023
