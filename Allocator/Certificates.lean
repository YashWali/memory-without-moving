/-
Reading the certificate files: parsers, the ranking of boards, bit decoding, and the finite-set
implementations. This code is untrusted. The soundness theorems of Checker.lean hold for whatever these
functions return, so a bug here can make a check fail but can't make a false statement pass. The set
implementations carry the two lemmas the soundness proof needs, proved here.

File formats:
  *.win  : a header line, then a bitmap, 6 bits per character: character j is '0' + v (v < 64), and
           board number x is in the set when bit (x mod 6) of character (x / 6) is 1.
           Boards are numbered by the ranking below, which reads a board from right to left and tries
           larger blocks first, then a free cell.
  *.lose : a header line, then lines "[board] F<p>" (free the block that starts at cell p) or
           "[board] R<s>" (request a block of size s). In a board, '.' is a free cell and a digit d is a
           cell of a block of size d.
-/
import Allocator.Checker
import Std.Data.HashSet

namespace Allocator

/-! ### Finite sets -/

/-- Association list of boards (kernel-reducible; used by `decide`). -/
def listOps : SetOps (List Board) where
  empty := []
  insert t b := b :: t
  contains t b := t.contains b
  contains_empty b := by simp
  contains_insert t a b h := by
    simp only [List.contains_cons, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with h | h
    · exact Or.inl h.symm
    · exact Or.inr h

/-! ### Compact keys: a board as one Nat (used by the streaming LOSE check)

`boardKey (x :: r) = (2 * boardKey r + 1) * 2 ^ x.code`, `boardKey [] = 0`. Every positive number is
2^c * (odd) in exactly one way, so the key determines the first item and the key of the rest:
`boardKey` is injective (`boardKey_inj`, proved below). For the boards of the table (L ≤ 24 cells,
blocks of the size sets) the key has at most L + 2 * (number of blocks) ≤ 52 bits, so it is a scalar
(unboxed) Nat at runtime: about 40 bytes per board in the hash set instead of ~0.7 KB for a list. -/

/-- `k * 2 ^ c` by repeated doubling (the runtime's `<<<` and `^` take a slow out-of-line path). -/
def dbl : Nat → Nat → Nat
  | 0, k => k
  | c + 1, k => dbl c (k + k)

theorem dbl_eq (c k : Nat) : dbl c k = k * 2 ^ c := by
  induction c generalizing k with
  | zero => simp [dbl]
  | succ c ih => rw [dbl, ih, Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_two, Nat.add_mul]

def boardKey : Board → Nat
  | [] => 0
  | x :: r => dbl x.code (2 * boardKey r + 1)

theorem item_code_inj {x y : Item} (h : x.code = y.code) : x = y := by
  cases x <;> cases y <;> simp_all [Item.code]

/-- (2a+1) * 2^c determines a and c. -/
theorem odd_mul_pow_inj {a b c d : Nat} (h : (2 * a + 1) * 2 ^ c = (2 * b + 1) * 2 ^ d) :
    a = b ∧ c = d := by
  induction c generalizing d with
  | zero =>
    cases d with
    | zero => simp at h; omega
    | succ d => rw [Nat.pow_succ, ← Nat.mul_assoc] at h; simp at h; omega
  | succ c ih =>
    cases d with
    | zero => rw [Nat.pow_succ, ← Nat.mul_assoc] at h; simp at h; omega
    | succ d =>
      rw [Nat.pow_succ, Nat.pow_succ, ← Nat.mul_assoc, ← Nat.mul_assoc] at h
      have := ih (Nat.eq_of_mul_eq_mul_right (by decide) h)
      exact ⟨this.1, by omega⟩

theorem boardKey_inj : ∀ {a b : Board}, boardKey a = boardKey b → a = b
  | [], [], _ => rfl
  | [], y :: s, h => by
    simp only [boardKey, dbl_eq] at h
    exact absurd h.symm (Nat.ne_of_gt (Nat.mul_pos (by omega) (Nat.two_pow_pos _)))
  | x :: r, [], h => by
    simp only [boardKey, dbl_eq] at h
    exact absurd h (Nat.ne_of_gt (Nat.mul_pos (by omega) (Nat.two_pow_pos _)))
  | x :: r, y :: s, h => by
    simp only [boardKey, dbl_eq] at h
    obtain ⟨h1, h2⟩ := odd_mul_pow_inj h
    rw [item_code_inj h2, boardKey_inj h1]

/-- A board key in the hash set. Equality is equality of the Nat (derived); the hash is the splitmix64
finalizer, because the identity hash of `Nat` clusters these structured keys into few buckets. The
hash needs no proof: the set lemma only uses that `==` is equality (LawfulBEq). A one-field structure,
so at runtime it is the Nat itself. -/
structure BKey where
  k : Nat
  deriving DecidableEq

instance : Hashable BKey where
  hash x :=
    let z := UInt64.ofNat x.k
    let z := (z ^^^ (z >>> 30)) * 0xbf58476d1ce4e5b9
    let z := (z ^^^ (z >>> 27)) * 0x94d049bb133111eb
    z ^^^ (z >>> 31)

/-- Hash set of board keys (streaming LOSE check, `native_decide`); `cap` presizes the table. -/
def keyOps (cap : Nat) : SetOps (Std.HashSet BKey) where
  empty := Std.HashSet.emptyWithCapacity cap
  insert t b := t.insert ⟨boardKey b⟩
  contains t b := t.contains ⟨boardKey b⟩
  contains_empty b := by simp
  contains_insert t a b h := by
    rw [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq] at h
    exact h.imp (fun e => boardKey_inj (BKey.mk.inj e)) id

/-! ### Reading bytes of a String in place (no copy of the certificate text) -/

/-- Byte `i` of the UTF-8 encoding of `s`, 0 past the end. -/
@[inline] def byteAt (s : String) (i : Nat) : UInt8 :=
  if h : i < s.utf8ByteSize then s.getUTF8Byte ⟨i⟩ (by simpa [String.Pos.Raw.lt_iff] using h) else 0

/-! ### The ranking of boards -/

/-- t[r][b] = number of boards on r cells with live ≤ b (0 outside the table). -/
def tget (t : Array (Array Nat)) (r b : Nat) : Nat := (t.getD r #[]).getD b 0

/-- Sum of tg (r-k) (bud-k) over allowed sizes k ≤ min r bud with `pred k`. -/
def contrib (tg : Nat → Nat → Nat) (Sd : List Nat) (r bud : Nat) (pred : Nat → Bool) : Nat :=
  Sd.foldl (fun acc k => if pred k && 1 ≤ k && k ≤ r && k ≤ bud then acc + tg (r - k) (bud - k) else acc) 0

def mkTable (Sd : List Nat) (L n : Nat) : Array (Array Nat) :=
  (List.range L).foldl
    (fun t r0 =>
      let r := r0 + 1
      t.push ((List.range (n + 1)).toArray.map fun b => tget t (r - 1) b + contrib (tget t) Sd r b (fun _ => true)))
    #[Array.replicate (n + 1) 1]

/-- The same table as a list of rows, built by structural recursion (kernel-reducible). -/
def lget (t : List (List Nat)) (r b : Nat) : Nat := (t.getD r []).getD b 0

def mkTableListGo (Sd : List Nat) (n : Nat) (t : List (List Nat)) : Nat → Nat → List (List Nat)
  | 0, _ => t
  | k + 1, r =>
    mkTableListGo Sd n (t ++ [(List.range (n + 1)).map fun b => lget t (r - 1) b + contrib (lget t) Sd r b (fun _ => true)])
      k (r + 1)

def mkTableList (Sd : List Nat) (L n : Nat) : List (List Nat) :=
  mkTableListGo Sd n [List.replicate (n + 1) 1] L 1

/-- Rank of a board read from its right end (items given right to left). -/
def crankGo (tg : Nat → Nat → Nat) (Sd : List Nat) : List Item → Nat → Nat → Nat → Nat
  | [], _, _, acc => acc
  | .free :: rest, r, bud, acc => crankGo tg Sd rest (r - 1) bud (acc + contrib tg Sd r bud (fun _ => true))
  | .blk d :: rest, r, bud, acc => crankGo tg Sd rest (r - d) (bud - d) (acc + contrib tg Sd r bud (fun k => d < k))

/-- Choose the element ending at the right end: `(some k, i')` = a block of size k, `(none, i')` = free. -/
def pick (tg : Nat → Nat → Nat) (r bud : Nat) : Nat → List Nat → Option Nat × Nat
  | i, [] => (none, i)
  | i, k :: ks =>
    if 1 ≤ k && k ≤ r && k ≤ bud then
      let cc := tg (r - k) (bud - k)
      if i < cc then (some k, i) else pick tg r bud (i - cc) ks
    else pick tg r bud i ks

def unrankGo (tg : Nat → Nat → Nat) (Sd : List Nat) : Nat → Nat → Nat → Nat → Board → Board
  | 0, _, _, _, acc => acc
  | fuel + 1, r, bud, i, acc =>
    if r = 0 then acc else
    match pick tg r bud i Sd with
    | (some k, i') => unrankGo tg Sd fuel (r - k) (bud - k) i' (.blk k :: acc)
    | (none, i') => unrankGo tg Sd fuel (r - 1) bud i' (.free :: acc)

/-- Sizes in decreasing order (insertion sort; structural, so kernel-reducible). -/
def insDesc (k : Nat) : List Nat → List Nat
  | [] => [k]
  | x :: xs => if x ≤ k then k :: x :: xs else x :: insDesc k xs

def sortDesc : List Nat → List Nat
  | [] => []
  | x :: xs => insDesc x (sortDesc xs)

/-! ### WIN files -/

def findByte (a : String) (v : UInt8) (i : Nat) : Nat → Nat
  | 0 => i
  | f + 1 => if i < a.utf8ByteSize then (if byteAt a i == v then i else findByte a v (i + 1) f) else i

def bitOf (a : String) (off x : Nat) : Bool :=
  let v := byteAt a (off + x / 6)
  if v < 48 then false else ((v - 48) >>> (x % 6).toUInt8) &&& 1 == 1

/-- Flat tables for a faster ranking (same values as `tget`/`contrib` on `mkTable`): `t` = the table,
`cAll` = contrib over all sizes, `cGt` = contrib over sizes > d (d = 0..max S), each indexed by
(r, budget) with rows of width `w` = n + 1. -/
structure RankTab where
  w : Nat
  rows : Nat
  t : Array Nat
  cAll : Array Nat
  cGt : Array Nat

def RankTab.tg (T : RankTab) (r b : Nat) : Nat := if b < T.w then T.t.getD (r * T.w + b) 0 else 0

def mkRankTab (Sd : List Nat) (L n : Nat) : RankTab :=
  let t := mkTable Sd L n
  let w := n + 1
  let cells := (List.range ((L + 1) * w)).map fun j => (j / w, j % w)
  let dmax := Sd.foldl max 0
  { w := w, rows := L + 1
    t := (cells.map fun (r, b) => tget t r b).toArray
    cAll := (cells.map fun (r, b) => contrib (tget t) Sd r b (fun _ => true)).toArray
    cGt := ((List.range (dmax + 1)).flatMap fun d =>
      cells.map fun (r, b) => contrib (tget t) Sd r b (fun k => d < k)).toArray }

/-- `crankGo` with table lookups instead of a fold over the sizes at every item. -/
def crankF (T : RankTab) : List Item → Nat → Nat → Nat → Nat
  | [], _, _, acc => acc
  | .free :: rest, r, bud, acc =>
    crankF T rest (r - 1) bud (acc + (if bud < T.w then T.cAll.getD (r * T.w + bud) 0 else 0))
  | .blk d :: rest, r, bud, acc =>
    crankF T rest (r - d) (bud - d)
      (acc + (if bud < T.w && r < T.rows then T.cGt.getD ((d * T.rows + r) * T.w + bud) 0 else 0))

/-- `unrankGo` with direct table lookups and no intermediate pairs: `ks` = sizes still to try at
the current right end (all tried: a free cell). Same result as `unrankGo T.tg Sd`. -/
def unrankF (T : RankTab) (Sd : List Nat) (f : Nat) (ks : List Nat) (r bud i : Nat) (acc : Board) : Board :=
  match f, ks with
  | 0, _ => acc
  | f + 1, [] => if r = 0 then acc else unrankF T Sd f Sd (r - 1) bud i (.free :: acc)
  | f + 1, k :: ks =>
    if r = 0 then acc
    else if 1 ≤ k && k ≤ r && k ≤ bud then
      let cc := T.tg (r - k) (bud - k)
      if i < cc then unrankF T Sd f Sd (r - k) (bud - k) i (.blk k :: acc)
      else unrankF T Sd (f + 1) ks r bud (i - cc) acc
    else unrankF T Sd (f + 1) ks r bud i acc
termination_by (f, ks.length)

/-- The WIN set described by a .win file, for board length L, live bound n, sizes S. -/
def winData (S : List Nat) (L n : Nat) (txt : String) : WinData :=
  let Sd := sortDesc S
  let T := mkRankTab Sd L n
  let off := findByte txt 10 0 txt.utf8ByteSize + 1
  { tot := T.tg L n
    bit := bitOf txt off
    rank := fun b => crankF T b.reverse L n 0
    unrank := fun i => unrankF T Sd (L + 1) Sd L n i [] }

/-- The WIN set given directly by a bitmap number (bit x of `bits`); kernel-friendly. -/
def winDataNat (S : List Nat) (L n : Nat) (bits : Nat) : WinData :=
  let Sd := sortDesc S
  let t := mkTableList Sd L n
  { tot := lget t L n
    bit := fun x => bits.testBit x
    rank := fun b => crankGo (lget t) Sd b.reverse L n 0
    unrank := fun i => unrankGo (lget t) Sd (L + 1) L n i [] }

/-! ### LOSE files, streamed (the parser feeds `checkLoseStream` one line at a time) -/

/-- Position after the next newline at or after `i` (or the end). -/
def skipLine (s : String) : Nat → Nat → Nat
  | 0, i => i
  | f + 1, i => if i < s.utf8ByteSize then (if byteAt s i == 10 then i + 1 else skipLine s f (i + 1)) else i

/-- The board of a line, read up to the space: '.' = free cell, digit d = a block of size d whose d
cells are skipped, other bytes (the brackets) ignored. Items are accumulated
right to left in `acc`; returns the board and the position of the space. -/
def readBoard (s : String) : Nat → Nat → Board → Board × Nat
  | 0, i, acc => (acc.reverse, i)
  | f + 1, i, acc =>
    if i < s.utf8ByteSize then
      let c := byteAt s i
      if c == 32 then (acc.reverse, i)
      else if c == 46 then readBoard s f (i + 1) (.free :: acc)
      else if 49 ≤ c && c ≤ 57 then readBoard s f (i + (c.toNat - 48)) (.blk (c.toNat - 48) :: acc)
      else readBoard s f (i + 1) acc
    else (acc.reverse, i)

/-- Decimal number up to the end of the line; returns it and the next line's start. -/
def readNum (s : String) : Nat → Nat → Nat → Nat × Nat
  | 0, i, a => (a, i)
  | f + 1, i, a =>
    if i < s.utf8ByteSize then
      let c := byteAt s i
      if c == 10 then (a, i + 1) else readNum s f (i + 1) (10 * a + (c.toNat - 48))
    else (a, i)

/-- The line starting at byte `i`: "[board] F<p>" or "[board] R<s>". -/
def nextLose (s : String) (i : Nat) : Option ((Board × Move) × Nat) :=
  if i < s.utf8ByteSize then
    let (b, j) := readBoard s s.utf8ByteSize i []
    let tag := byteAt s (j + 1)
    let (v, e) := readNum s s.utf8ByteSize (j + 2) 0
    if tag == 70 then some ((b, .fr v), e)
    else if tag == 82 then some ((b, .rq v), e)
    else none
  else none

/-- The streaming LOSE check of a .lose text (header line skipped), with board keys in a hash set
presized for `cap` boards. Every line consumes at least one byte, so `size + 1` steps suffice. -/
def checkLoseText (n : Nat) (S : List Nat) (L cap : Nat) (txt : String) : Bool :=
  checkLoseStream n S L (keyOps cap) (nextLose txt) (txt.utf8ByteSize + 1)
    (skipLine txt txt.utf8ByteSize 0)

/-- The native cases: the LOSE text check first (fast; its hash set is freed before the long WIN loop),
then the WIN check. -/
theorem isN_of_text_certs {n : Nat} {S : List Nat} {N : Nat} {D : WinData} {cap : Nat} {txt : String}
    (hl : checkLoseText n S N cap txt = true) (hw : checkWin n S (N + 1) D = true) :
    IsN n S (N + 1) :=
  isN_of_certs_stream hw hl

end Allocator
