/-
The memory allocation game behind OEIS A404022 (block sizes 1, 2, 3) and A404023 (block sizes 1, 2, 3, 4).

Board: a row of L cells, read as a sequence of items, each a free cell or a live block of k cells
(two adjacent blocks stay distinct, so a block is one item). Each round the adversary either frees a
live block, or requests a block of size s in S, allowed only if live + s <= n; the allocator must then
occupy s contiguous free cells with a new block. Blocks never move. The allocator loses when a legal
request has no free interval of length s. N(n,S) = least L on which the allocator can play forever.

This file is the specification, the one to read. It has no computation in it. `IsN n S N` near the end
says that N(n,S) = N.
-/

namespace Allocator

/-- One item of a board: a free cell, or a live block of width `k` (k contiguous cells). -/
inductive Item where
  | free : Item
  | blk (k : Nat) : Item
  deriving DecidableEq, Hashable, Repr

/-- A board, left to right. Its length in cells is `width`. -/
abbrev Board := List Item

def Item.width : Item → Nat
  | .free => 1
  | .blk k => k

def Item.live : Item → Nat
  | .free => 0
  | .blk k => k

/-- Number of cells of a board. -/
def width (b : Board) : Nat := (b.map Item.width).sum

/-- Live size: total cells in blocks. -/
def live (b : Board) : Nat := (b.map Item.live).sum

/-- The empty board on `L` cells. -/
def emptyBoard (L : Nat) : Board := List.replicate L .free

/-- Adversary move "free a live block": a block of width k becomes k free cells. -/
inductive FreeStep : Board → Board → Prop
  | mk (pre post : Board) (k : Nat) :
      FreeStep (pre ++ .blk k :: post) (pre ++ List.replicate k .free ++ post)

/-- Allocator answer to a request of size s: s contiguous free cells become one block of width s. -/
inductive Place (s : Nat) : Board → Board → Prop
  | mk (pre post : Board) :
      Place s (pre ++ List.replicate s .free ++ post) (pre ++ .blk s :: post)

/-- `W` is a safe set for the allocator: every free stays in `W`, and every legal request
(s ∈ S, live + s ≤ n) has a placement that stays in `W`. -/
def Closed (n : Nat) (S : List Nat) (W : Board → Prop) : Prop :=
  ∀ b, W b → (∀ b', FreeStep b b' → W b') ∧
    (∀ s, s ∈ S → live b + s ≤ n → ∃ b', Place s b b' ∧ W b')

/-- The allocator survives forever on `L` cells: some safe set contains the empty board. -/
def Survives (n : Nat) (S : List Nat) (L : Nat) : Prop :=
  ∃ W : Board → Prop, W (emptyBoard L) ∧ Closed n S W

/-- The adversary forces a failure from board `b` in finitely many rounds, against every allocator
reply: either free some block and force from there, or make a legal request all of whose placements
(possibly none) are forced. A request with no placement is an immediate failure of the allocator. -/
inductive Forces (n : Nat) (S : List Nat) : Board → Prop
  | free {b b' : Board} : FreeStep b b' → Forces n S b' → Forces n S b
  | req {b : Board} (s : Nat) : s ∈ S → live b + s ≤ n →
      (∀ b', Place s b b' → Forces n S b') → Forces n S b

/-! ### Strategies (an equivalent reading of `Survives`) -/

/-- A positional allocator strategy: the board it produces for request `s` on board `b`. -/
def Strategy := Board → Nat → Board

/-- Boards reachable on `L` cells when the adversary plays anything legal and the allocator plays `σ`. -/
inductive Reach (n : Nat) (S : List Nat) (σ : Strategy) (L : Nat) : Board → Prop
  | start : Reach n S σ L (emptyBoard L)
  | free {b b'} : Reach n S σ L b → FreeStep b b' → Reach n S σ L b'
  | req {b} (s : Nat) : Reach n S σ L b → s ∈ S → live b + s ≤ n → Reach n S σ L (σ b s)

/-- `σ` never fails on `L` cells: on every reachable board, every legal request gets a valid placement. -/
def NeverFails (n : Nat) (S : List Nat) (L : Nat) (σ : Strategy) : Prop :=
  ∀ b, Reach n S σ L b → ∀ s, s ∈ S → live b + s ≤ n → Place s b (σ b s)

theorem survives_iff_strategy {n : Nat} {S : List Nat} {L : Nat} :
    Survives n S L ↔ ∃ σ : Strategy, NeverFails n S L σ := by
  classical
  constructor
  · rintro ⟨W, h0, hc⟩
    let σ : Strategy := fun b s =>
      if h : ∃ b', Place s b b' ∧ W b' then Classical.choose h else b
    have hreach : ∀ b, Reach n S σ L b → W b := by
      intro b hb
      induction hb with
      | start => exact h0
      | free _ hf ih => exact (hc _ ih).1 _ hf
      | req s _ hs hl ih =>
        have h := (hc _ ih).2 s hs hl
        simp only [σ]; rw [dite_eq_left_of_eq_true (eq_true h)]
        exact (Classical.choose_spec h).2
    refine ⟨σ, fun b hb s hs hl => ?_⟩
    have h := (hc _ (hreach b hb)).2 s hs hl
    simp only [σ]; rw [dite_eq_left_of_eq_true (eq_true h)]
    exact (Classical.choose_spec h).1
  · rintro ⟨σ, hσ⟩
    refine ⟨Reach n S σ L, Reach.start, fun b hb => ⟨fun b' hf => Reach.free hb hf, ?_⟩⟩
    intro s hs hl
    exact ⟨σ b s, hσ b hb s hs hl, Reach.req s hb hs hl⟩

/-! ### Forcing excludes surviving, and conversely (determinacy) -/

theorem not_mem_of_forces {n : Nat} {S : List Nat} {W : Board → Prop} (hc : Closed n S W)
    {b : Board} (hf : Forces n S b) : ¬ W b := by
  induction hf with
  | free hs _ ih => exact fun hw => ih ((hc _ hw).1 _ hs)
  | req s hs hl _ ih =>
    intro hw
    obtain ⟨b', hp, hw'⟩ := (hc _ hw).2 s hs hl
    exact ih b' hp hw'

theorem not_survives_of_forces {n : Nat} {S : List Nat} {L : Nat}
    (h : Forces n S (emptyBoard L)) : ¬ Survives n S L := by
  rintro ⟨W, h0, hc⟩
  exact not_mem_of_forces hc h h0

/-- Every positional allocator strategy fails against a forcing adversary. (Forces covers every
allocator reply at every step, so it also beats history-dependent allocators.) -/
theorem strategy_fails_of_forces {n : Nat} {S : List Nat} {L : Nat}
    (h : Forces n S (emptyBoard L)) (σ : Strategy) : ¬ NeverFails n S L σ :=
  fun hσ => not_survives_of_forces h (survives_iff_strategy.2 ⟨σ, hσ⟩)

theorem survives_iff_not_forces {n : Nat} {S : List Nat} {L : Nat} :
    Survives n S L ↔ ¬ Forces n S (emptyBoard L) := by
  classical
  refine ⟨fun h hf => not_survives_of_forces hf h, fun h => ?_⟩
  refine ⟨fun b => ¬ Forces n S b, h, fun b hb => ⟨fun b' hs hf => hb (Forces.free hs hf), ?_⟩⟩
  intro s hs hl
  apply Classical.byContradiction
  intro hno
  apply hb
  refine Forces.req s hs hl (fun b' hp => ?_)
  apply Classical.byContradiction
  intro hnf
  exact hno ⟨b', hp, hnf⟩

/-! ### Monotonicity in L: a board that works still works with an extra cell -/

private theorem freeStep_snoc {b c : Board} (h : FreeStep (b ++ [.free]) c) :
    ∃ c', FreeStep b c' ∧ c = c' ++ [.free] := by
  generalize hbb : b ++ [Item.free] = bb at h
  cases h with
  | mk pre post k =>
    have heq := hbb
    rcases List.eq_nil_or_concat post with hp | ⟨post', y, hp⟩
    · subst hp
      simp at heq
    · subst hp
      have := List.append_inj' (s₁ := b) (t₁ := [Item.free]) (s₂ := pre ++ Item.blk k :: post')
        (t₂ := [y]) (by simpa using heq) rfl
      obtain ⟨hb, hy⟩ := this
      simp at hy
      subst hb; subst hy
      exact ⟨pre ++ List.replicate k .free ++ post', FreeStep.mk pre post' k, by simp⟩

private theorem live_snoc (b : Board) : live (b ++ [.free]) = live b := by
  simp [live, Item.live]

private theorem place_snoc {s : Nat} {b c : Board} (h : Place s b c) :
    Place s (b ++ [.free]) (c ++ [.free]) := by
  cases h with
  | mk pre post =>
    have := Place.mk (s := s) pre (post ++ [.free])
    simpa [List.append_assoc] using this

theorem survives_succ {n : Nat} {S : List Nat} {L : Nat} (h : Survives n S L) :
    Survives n S (L + 1) := by
  obtain ⟨W, h0, hc⟩ := h
  refine ⟨fun c => ∃ b, W b ∧ c = b ++ [.free], ⟨emptyBoard L, h0, ?_⟩, ?_⟩
  · simp [emptyBoard, List.replicate_succ']
  · rintro c ⟨b, hb, rfl⟩
    refine ⟨fun c' hf => ?_, fun s hs hl => ?_⟩
    · obtain ⟨c'', hf', rfl⟩ := freeStep_snoc hf
      exact ⟨c'', (hc b hb).1 _ hf', rfl⟩
    · rw [live_snoc] at hl
      obtain ⟨b', hp, hw⟩ := (hc b hb).2 s hs hl
      exact ⟨b' ++ [.free], place_snoc hp, b', hw, rfl⟩

theorem survives_mono {n : Nat} {S : List Nat} {L L' : Nat} (h : Survives n S L) (hle : L ≤ L') :
    Survives n S L' := by
  induction hle with
  | refl => exact h
  | step _ ih => exact survives_succ ih

/-! ### The value N(n,S) -/

/-- `IsN n S N` : N(n,S) = N, i.e. N is the least board length on which the allocator survives. -/
def IsN (n : Nat) (S : List Nat) (N : Nat) : Prop :=
  Survives n S N ∧ ∀ L, L < N → ¬ Survives n S L

theorem IsN.unique {n : Nat} {S : List Nat} {a b : Nat} (ha : IsN n S a) (hb : IsN n S b) :
    a = b := by
  rcases Nat.lt_trichotomy a b with h | h | h
  · exact absurd ha.1 (hb.2 a h)
  · exact h
  · exact absurd hb.1 (ha.2 b h)

/-- A survival proof at N+1 and a forcing proof at N pin N(n,S) = N+1 (via monotonicity). -/
theorem isN_of_survives_forces {n : Nat} {S : List Nat} {N : Nat}
    (hw : Survives n S (N + 1)) (hl : Forces n S (emptyBoard N)) : IsN n S (N + 1) := by
  refine ⟨hw, fun L hL h => not_survives_of_forces hl (survives_mono h (by omega))⟩

theorem isN_zero {n : Nat} {S : List Nat} (hw : Survives n S 0) : IsN n S 0 :=
  ⟨hw, fun _ h => absurd h (Nat.not_lt_zero _)⟩

end Allocator
