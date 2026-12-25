/-
Controls: the checkers accept the real n = 10 certificates and reject wrong claims and altered
certificates. Each `#guard` fails the build if its test doesn't come out true.
-/
import A404022.Terms6to10
import A404023.Terms6to10

open Allocator

set_option maxHeartbeats 0

namespace Controls

def win := winData [1, 2, 3] 16 10 A404022.win10
def lose := A404022.lose10

/-- The .lose text with its lines (after the header) changed by `f`. -/
def edit (f : List String → List String) : String :=
  let ls := (lose.splitOn "\n").filter (· ≠ "")
  "\n".intercalate (ls.head! :: f ls.tail!) ++ "\n"

def check (txt : String) : Bool := checkLoseText 10 [1, 2, 3] 15 46719 txt

/-- The win set with one board taken out. -/
def without (b : Board) : WinData := { win with bit := fun x => win.bit x && x != win.rank b }

/-- Replace the move on line `i`. -/
def setMove (i : Nat) (m : String) (ls : List String) : List String :=
  ls.set i (String.ofList (ls[i]!.toList.takeWhile (· ≠ ' ')) ++ " " ++ m)

-- the real certificates pass
#guard checkWin 10 [1, 2, 3] 16 win
#guard check lose
#guard check (edit id)
#guard checkWin 10 [1, 2, 3, 4] 18 (winData [1, 2, 3, 4] 18 10 A404023.win10)
#guard checkLoseText 10 [1, 2, 3, 4] 17 4096 A404023.lose10

-- wrong claims
#guard !checkWin 10 [1, 2, 3] 15 (winData [1, 2, 3] 15 10 A404022.win10)  -- one cell fewer
#guard !checkWin 11 [1, 2, 3] 16 win                                      -- n raised
#guard !checkWin 10 [1, 2, 3, 4] 16 win                                   -- size 4 added
#guard !checkLoseText 10 [1, 2, 3] 16 46719 lose                          -- one cell more
#guard !checkLoseText 9 [1, 2, 3] 15 46719 lose                           -- n lowered
#guard !checkLoseText 10 [1, 2] 15 46719 lose                             -- size 3 dropped

-- altered certificates
#guard !checkWin 10 [1, 2, 3] 16 (without (emptyBoard 16))
#guard !checkWin 10 [1, 2, 3] 16 (without (.blk 3 :: List.replicate 13 .free))
#guard (List.range 4).all (checkWinPart 10 [1, 2, 3] 16 win 4)
#guard !(List.range 4).all (checkWinPart 10 [1, 2, 3] 16 (without (.blk 3 :: List.replicate 13 .free)) 4)
#guard !check (edit List.reverse)
#guard !check (edit (·.eraseIdx 100))
#guard !check (edit (setMove 100 "R9"))
#guard !check (edit (·.take 40000))
#guard !check ""

end Controls
