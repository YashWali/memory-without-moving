/-
Executable certificate checkers and their soundness theorems, on the board model of Game.lean:
  * WIN: a set W of boards given by an (untrusted) bitmap over an (untrusted) ranking. Membership of a
    board w is `rank w < tot ∧ bit (rank w) ∧ unrank (rank w) = w` (the round trip makes a wrong ranking
    harmless). The check: the empty board is in W, and for every index i < tot with its bit set, the
    board unrank i has every free inside W and every legal request has some placement inside W.
    Soundness (`checkWin_sound`): acceptance implies `Survives n S L`.
  * LOSE: lines (board, move) read in order; every outcome of the move (the freed board, or every
    placement of the requested size) must equal a board on an EARLIER line or its mirror image; the
    empty board must appear. Soundness (`checkLose_sound`): acceptance implies
    `Forces n S (emptyBoard L)`. `checkLoseStream` is the same check fed one line at a time by an
    arbitrary producer (the native cases: a parser walking the certificate text), with the same
    soundness (`checkLoseStream_sound`) for every producer.
Nothing about the ranking, the bitmap, the parser or the set data structure has to be correct for
the soundness theorems; only these definitions are run by `decide` / `native_decide`.
-/
import Allocator.Game

namespace Allocator

/-! ### Enumerating moves -/

/-- All boards reachable by one free. -/
def frees : Board → List Board
  | [] => []
  | .free :: r => (frees r).map (Item.free :: ·)
  | .blk k :: r => (List.replicate k .free ++ r) :: (frees r).map (Item.blk k :: ·)

theorem frees_complete {b b' : Board} (h : FreeStep b b') : b' ∈ frees b := by
  cases h with
  | mk pre post k =>
    induction pre with
    | nil => simp [frees]
    | cons x pre ih =>
      cases x with
      | free => simp only [List.cons_append, frees, List.mem_map]; exact ⟨_, ih, rfl⟩
      | blk j => simp only [List.cons_append, frees, List.mem_cons, List.mem_map]; exact Or.inr ⟨_, ih, rfl⟩

/-- `s` free cells at the front of `b`. -/
def startsFree : Nat → Board → Bool
  | 0, _ => true
  | _ + 1, [] => false
  | s + 1, .free :: r => startsFree s r
  | _ + 1, .blk _ :: _ => false

theorem startsFree_eq {s : Nat} {b : Board} (h : startsFree s b = true) :
    b = List.replicate s .free ++ b.drop s := by
  induction s generalizing b with
  | zero => simp
  | succ s ih =>
    match b, h with
    | .free :: r, h =>
      simp only [startsFree] at h
      simp only [List.replicate_succ, List.cons_append, List.drop_succ_cons]
      exact congrArg _ (ih h)

theorem startsFree_rep (s : Nat) (post : Board) :
    startsFree s (List.replicate s .free ++ post) = true := by
  induction s with
  | zero => simp [startsFree]
  | succ s ih => simpa [List.replicate_succ, startsFree] using ih

/-- The placement of a block of size `s` at the front of `b`, if there is room. -/
def here (s : Nat) (b : Board) : List Board :=
  if startsFree s b then [Item.blk s :: b.drop s] else []

/-- All placements of a block of size `s`. -/
def places (s : Nat) : Board → List Board
  | [] => here s []
  | x :: r => here s (x :: r) ++ (places s r).map (x :: ·)

theorem here_sub {s : Nat} {b w : Board} (h : w ∈ here s b) : w ∈ places s b := by
  cases b with
  | nil => exact h
  | cons x r => simp only [places, List.mem_append]; exact Or.inl h

theorem places_complete {s : Nat} {b b' : Board} (h : Place s b b') : b' ∈ places s b := by
  cases h with
  | mk pre post =>
    induction pre with
    | nil =>
      apply here_sub
      simp [here, startsFree_rep]
    | cons x pre ih =>
      simp only [List.cons_append, places, List.mem_append, List.mem_map]
      exact Or.inr ⟨_, by simpa using ih, by simp⟩

theorem here_sound {s : Nat} {b w : Board} (h : w ∈ here s b) : Place s b w := by
  unfold here at h
  split at h
  · rename_i hs
    simp only [List.mem_singleton] at h
    subst h
    have := Place.mk (s := s) [] (b.drop s)
    simp only [List.nil_append] at this
    rw [← startsFree_eq hs] at this
    exact this
  · simp at h

theorem places_sound {s : Nat} {b w : Board} (h : w ∈ places s b) : Place s b w := by
  induction b generalizing w with
  | nil => exact here_sound h
  | cons x r ih =>
    simp only [places, List.mem_append, List.mem_map] at h
    rcases h with h | ⟨w', hw', rfl⟩
    · exact here_sound h
    · cases ih hw' with
      | mk pre post =>
        have := Place.mk (s := s) (x :: pre) post
        simpa using this

/-- Free the block whose leftmost cell is cell `p` (cells counted from 0); the move `F<p>` of a .lose file. -/
def freeAt : Board → Nat → Option Board
  | [], _ => none
  | .free :: _, 0 => none
  | .blk k :: r, 0 => some (List.replicate k .free ++ r)
  | x :: r, p + 1 =>
    if x.width ≤ p + 1 then (freeAt r (p + 1 - x.width)).map (x :: ·) else none

theorem freeAt_sound {b b' : Board} {p : Nat} (h : freeAt b p = some b') : FreeStep b b' := by
  induction b generalizing p b' with
  | nil => simp [freeAt] at h
  | cons x r ih =>
    cases p with
    | zero =>
      cases x with
      | free => simp [freeAt] at h
      | blk k =>
        simp only [freeAt, Option.some.injEq] at h
        subst h
        simpa using FreeStep.mk [] r k
    | succ p =>
      simp only [freeAt] at h
      split at h
      · simp only [Option.map_eq_some_iff] at h
        obtain ⟨c, hc, rfl⟩ := h
        cases ih hc with
        | mk pre post k => simpa using FreeStep.mk (x :: pre) post k
      · simp at h

/-! ### Mirror symmetry -/

theorem freeStep_reverse {b b' : Board} (h : FreeStep b b') : FreeStep b.reverse b'.reverse := by
  cases h with
  | mk pre post k => simpa [List.reverse_append, List.append_assoc] using FreeStep.mk post.reverse pre.reverse k

theorem place_reverse {s : Nat} {b b' : Board} (h : Place s b b') : Place s b.reverse b'.reverse := by
  cases h with
  | mk pre post => simpa [List.reverse_append, List.append_assoc] using Place.mk (s := s) post.reverse pre.reverse

theorem live_reverse (b : Board) : live b.reverse = live b := by
  simp [live, List.map_reverse, List.sum_reverse]

theorem forces_reverse {n : Nat} {S : List Nat} {b : Board} (h : Forces n S b) :
    Forces n S b.reverse := by
  induction h with
  | free hs _ ih => exact Forces.free (freeStep_reverse hs) ih
  | req s hs hl _ ih =>
    refine Forces.req s hs (by rw [live_reverse]; exact hl) (fun b' hp => ?_)
    have hp' := place_reverse hp
    rw [List.reverse_reverse] at hp'
    simpa using ih _ hp'

/-! ### WIN certificates -/

/-- Untrusted data describing a WIN set: a bitmap `bit` over indices `< tot`, and a ranking. -/
structure WinData where
  tot : Nat
  bit : Nat → Bool
  rank : Board → Nat
  unrank : Nat → Board

/-- Membership in the WIN set. -/
def WinData.mem (D : WinData) (w : Board) : Bool :=
  decide (D.rank w < D.tot) && D.bit (D.rank w) && (D.unrank (D.rank w) == w)

/-- Closure at one board: every free stays in W; every legal request has a placement in W. -/
def closedAt (n : Nat) (S : List Nat) (D : WinData) (c : Board) : Bool :=
  (frees c).all D.mem &&
    S.all (fun s => !decide (live c + s ≤ n) || (places s c).any D.mem)

/-- `f i` for every `i < k`. -/
def allBelow (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | k + 1 => f k && allBelow f k

theorem allBelow_spec {f : Nat → Bool} {k : Nat} (h : allBelow f k = true) :
    ∀ i, i < k → f i = true := by
  induction k with
  | zero => intro i hi; omega
  | succ k ih =>
    simp only [allBelow, Bool.and_eq_true] at h
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · exact ih h.2 i hi
    · exact h.1

def checkWin (n : Nat) (S : List Nat) (L : Nat) (D : WinData) : Bool :=
  D.mem (emptyBoard L) && allBelow (fun i => !D.bit i || closedAt n S D (D.unrank i)) D.tot

theorem checkWin_sound {n : Nat} {S : List Nat} {L : Nat} {D : WinData}
    (h : checkWin n S L D = true) : Survives n S L := by
  simp only [checkWin, Bool.and_eq_true] at h
  obtain ⟨h0, hall⟩ := h
  refine ⟨fun w => D.mem w = true, h0, fun c hc => ?_⟩
  -- c is the board at index rank c, whose closure was checked
  have hc' := hc
  simp only [WinData.mem, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc'
  obtain ⟨⟨hlt, hbit⟩, hun⟩ := hc'
  have hcl := allBelow_spec hall _ hlt
  simp only [hbit, Bool.not_true, Bool.false_or, hun] at hcl
  simp only [closedAt, Bool.and_eq_true, List.all_eq_true] at hcl
  obtain ⟨hfr, hrq⟩ := hcl
  refine ⟨fun b' hf => hfr _ (frees_complete hf), fun s hs hl => ?_⟩
  have := hrq s hs
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, List.any_eq_true] at this
  rcases this with hno | ⟨w, hw, hm⟩
  · exact absurd hl hno
  · exact ⟨w, places_sound hw, hm⟩

/-! ### The WIN check in independent parts

Part `j` of `P` checks the boards whose index leaves remainder `j` on division by `P`. The parts don't
depend on each other. The large terms keep them in separate files, which Lake builds in parallel. Together they are the whole check. -/

def checkWinPart (n : Nat) (S : List Nat) (L : Nat) (D : WinData) (P j : Nat) : Bool :=
  D.mem (emptyBoard L) &&
    allBelow (fun i => i % P != j || (!D.bit i || closedAt n S D (D.unrank i))) D.tot

theorem allBelow_of {f : Nat → Bool} {k : Nat} (h : ∀ i, i < k → f i = true) :
    allBelow f k = true := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [allBelow, Bool.and_eq_true]
    exact ⟨h k (Nat.lt_succ_self k), ih fun i hi => h i (Nat.lt_succ_of_lt hi)⟩

theorem checkWin_of_parts {n : Nat} {S : List Nat} {L : Nat} {D : WinData} {P : Nat} (hP : 0 < P)
    (h : ∀ j, j < P → checkWinPart n S L D P j = true) : checkWin n S L D = true := by
  have h0 := h 0 hP
  simp only [checkWinPart, Bool.and_eq_true] at h0
  simp only [checkWin, Bool.and_eq_true]
  refine ⟨h0.1, allBelow_of fun i hi => ?_⟩
  have hj := h (i % P) (Nat.mod_lt i hP)
  simp only [checkWinPart, Bool.and_eq_true] at hj
  simpa using allBelow_spec hj.2 i hi

/-- The same with the four parts written out. -/
theorem checkWin_of_four {n : Nat} {S : List Nat} {L : Nat} {D : WinData}
    (h0 : checkWinPart n S L D 4 0 = true) (h1 : checkWinPart n S L D 4 1 = true)
    (h2 : checkWinPart n S L D 4 2 = true) (h3 : checkWinPart n S L D 4 3 = true) :
    checkWin n S L D = true :=
  checkWin_of_parts (by decide) fun j hj =>
    match j, hj with
    | 0, _ => h0
    | 1, _ => h1
    | 2, _ => h2
    | 3, _ => h3

/-! ### LOSE certificates -/

inductive Move where
  | fr (p : Nat)   -- free the block starting at cell p
  | rq (s : Nat)   -- request a block of size s
  deriving Repr

/-- A finite-set interface (untrusted implementation, two specification lemmas). -/
structure SetOps (σ : Type) where
  empty : σ
  insert : σ → Board → σ
  contains : σ → Board → Bool
  contains_empty : ∀ b, contains empty b = false
  contains_insert : ∀ t a b, contains (insert t a) b = true → a = b ∨ contains t b = true

/-- Lexicographic order on boards (any order would do: only `canon_cases` is used in proofs). -/
def Item.code : Item → Nat
  | .free => 0
  | .blk k => k + 1

def lexLe : Board → Board → Bool
  | [], _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys => x.code < y.code || (x.code == y.code && lexLe xs ys)

/-- Mirror-class representative: the board or its mirror image. -/
def canon (w : Board) : Board := if lexLe w w.reverse then w else w.reverse

theorem canon_cases (w : Board) : canon w = w ∨ canon w = w.reverse := by
  unfold canon; split
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem forces_canon_iff {n : Nat} {S : List Nat} {w : Board} : Forces n S (canon w) ↔ Forces n S w := by
  rcases canon_cases w with h | h <;> rw [h]
  constructor
  · intro hf; simpa using forces_reverse hf
  · exact forces_reverse

/-- One LOSE line: the move is legal on `c`, and every outcome is, up to mirror image, in the set `t`
of earlier boards (which stores mirror-class representatives). -/
def lineOk {σ : Type} (n : Nat) (S : List Nat) (ops : SetOps σ) (t : σ) (c : Board) : Move → Bool
  | .fr p => match freeAt c p with
    | some w => ops.contains t (canon w)
    | none => false
  | .rq s => S.contains s && decide (live c + s ≤ n) && (places s c).all (fun w => ops.contains t (canon w))

/-- Run through the lines; the set grows by each line's board (its mirror-class representative). -/
def checkLines {σ : Type} (n : Nat) (S : List Nat) (ops : SetOps σ) : σ → List (Board × Move) → Option σ
  | t, [] => some t
  | t, (c, m) :: rest =>
    if lineOk n S ops t c m then checkLines n S ops (ops.insert t (canon c)) rest
    else none

def checkLose {σ : Type} (n : Nat) (S : List Nat) (L : Nat) (ops : SetOps σ)
    (lines : List (Board × Move)) : Bool :=
  match checkLines n S ops ops.empty lines with
  | some t => ops.contains t (canon (emptyBoard L))
  | none => false

theorem lineOk_sound {σ : Type} {n : Nat} {S : List Nat} {ops : SetOps σ} {t : σ} {c : Board}
    {m : Move} (ht : ∀ b, ops.contains t b = true → Forces n S b) (h : lineOk n S ops t c m = true) :
    Forces n S c := by
  cases m with
  | fr p =>
    simp only [lineOk] at h
    split at h
    · rename_i w hw
      exact Forces.free (freeAt_sound hw) (forces_canon_iff.1 (ht _ h))
    · simp at h
  | rq s =>
    simp only [lineOk, Bool.and_eq_true, List.contains_iff_mem, decide_eq_true_eq,
      List.all_eq_true] at h
    obtain ⟨⟨hs, hl⟩, hall⟩ := h
    exact Forces.req s hs hl (fun b' hp => forces_canon_iff.1 (ht _ (hall b' (places_complete hp))))

theorem checkLines_sound {σ : Type} {n : Nat} {S : List Nat} {ops : SetOps σ} :
    ∀ (lines : List (Board × Move)) (t t' : σ), (∀ b, ops.contains t b = true → Forces n S b) →
      checkLines n S ops t lines = some t' → ∀ b, ops.contains t' b = true → Forces n S b := by
  intro lines
  induction lines with
  | nil => intro t t' ht h; simp only [checkLines, Option.some.injEq] at h; subst h; exact ht
  | cons cm rest ih =>
    obtain ⟨c, m⟩ := cm
    intro t t' ht h
    simp only [checkLines] at h
    split at h
    · rename_i hok
      have hc := lineOk_sound ht hok
      refine ih _ t' (fun b hb => ?_) h
      rcases ops.contains_insert _ _ _ hb with rfl | hb
      · exact forces_canon_iff.2 hc
      exact ht b hb
    · simp at h

theorem checkLose_sound {σ : Type} {n : Nat} {S : List Nat} {L : Nat} {ops : SetOps σ}
    {lines : List (Board × Move)} (h : checkLose n S L ops lines = true) :
    Forces n S (emptyBoard L) := by
  unfold checkLose at h
  split at h
  · rename_i t ht
    exact forces_canon_iff.1
      (checkLines_sound lines ops.empty t (fun b hb => by simp [ops.contains_empty] at hb) ht _ h)
  · simp at h

/-! ### Streaming LOSE certificates

The same check as `checkLose`, but the (board, move) items come one at a time from a producer `next`
(an untrusted parser walking the certificate text), so no list of lines is ever built. `next` maps a
state (e.g. a position in the text) to the next item and the next state, or `none` at the end.
Soundness holds for ANY `next`: each accepted step keeps "every board in the set is forced". -/

/-- Read at most `fuel` items from `next`; each must pass `lineOk` against the boards before it. -/
def loseRun {σ β : Type} (n : Nat) (S : List Nat) (ops : SetOps σ)
    (next : β → Option ((Board × Move) × β)) : Nat → β → σ → Option σ
  | 0, _, _ => none
  | f + 1, p, t =>
    match next p with
    | none => some t
    | some ((c, m), p') =>
      if lineOk n S ops t c m then loseRun n S ops next f p' (ops.insert t (canon c)) else none

def checkLoseStream {σ β : Type} (n : Nat) (S : List Nat) (L : Nat) (ops : SetOps σ)
    (next : β → Option ((Board × Move) × β)) (fuel : Nat) (start : β) : Bool :=
  match loseRun n S ops next fuel start ops.empty with
  | some t => ops.contains t (canon (emptyBoard L))
  | none => false

theorem loseRun_sound {σ β : Type} {n : Nat} {S : List Nat} {ops : SetOps σ}
    {next : β → Option ((Board × Move) × β)} :
    ∀ (fuel : Nat) (p : β) (t t' : σ), (∀ b, ops.contains t b = true → Forces n S b) →
      loseRun n S ops next fuel p t = some t' → ∀ b, ops.contains t' b = true → Forces n S b := by
  intro fuel
  induction fuel with
  | zero => intro p t t' _ h; simp [loseRun] at h
  | succ f ih =>
    intro p t t' ht h
    simp only [loseRun] at h
    split at h
    · simp only [Option.some.injEq] at h; subst h; exact ht
    · rename_i c m p' _
      split at h
      · rename_i hok
        have hc := lineOk_sound ht hok
        refine ih p' _ t' (fun b hb => ?_) h
        rcases ops.contains_insert _ _ _ hb with rfl | hb
        · exact forces_canon_iff.2 hc
        exact ht b hb
      · simp at h

theorem checkLoseStream_sound {σ β : Type} {n : Nat} {S : List Nat} {L : Nat} {ops : SetOps σ}
    {next : β → Option ((Board × Move) × β)} {fuel : Nat} {start : β}
    (h : checkLoseStream n S L ops next fuel start = true) : Forces n S (emptyBoard L) := by
  unfold checkLoseStream at h
  split at h
  · rename_i t ht
    exact forces_canon_iff.1
      (loseRun_sound fuel start ops.empty t (fun b hb => by simp [ops.contains_empty] at hb) ht _ h)
  · simp at h

/-! ### Pinning N(n,S) -/

theorem isN_of_certs {n : Nat} {S : List Nat} {N : Nat} {σ : Type} {ops : SetOps σ}
    {D : WinData} {lines : List (Board × Move)}
    (hw : checkWin n S (N + 1) D = true) (hl : checkLose n S N ops lines = true) :
    IsN n S (N + 1) :=
  isN_of_survives_forces (checkWin_sound hw) (checkLose_sound hl)

theorem isN_of_certs_stream {n : Nat} {S : List Nat} {N : Nat} {σ β : Type} {ops : SetOps σ}
    {D : WinData} {next : β → Option ((Board × Move) × β)} {fuel : Nat} {start : β}
    (hw : checkWin n S (N + 1) D = true) (hl : checkLoseStream n S N ops next fuel start = true) :
    IsN n S (N + 1) :=
  isN_of_survives_forces (checkWin_sound hw) (checkLoseStream_sound hl)

end Allocator
