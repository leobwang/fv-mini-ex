/- M228 | Stop-and-wait delivers everything under bounded loss | 15-20 min | networks, protocol, liveness, bounded fairness, recursive run, inductive invariant, monotonicity, split, split_ifs, List.IsPrefix, omega, mathlib
GOAL
  A sender sends the elements of the list `input` one at a time, and repeats each until its ack (acknowledgement)
  arrives. If every `K + 1` consecutive rounds contain one in which neither packet is lost, prove that after
  `n * (K + 1)` rounds the receiver has the first `n` elements (all of them, if `n ≥ input.length`), and no wrong one.
BANNED: grind, try?

GUIDE
  Entries R1–R17: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below with a hole has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M228

/- MODEL: stop-and-wait in synchronous rounds, one sender, one receiver.
  · Time is the round number `t = 0, 1, 2, …`. An ORACLE fixes in advance what the channel loses:
    `dOK t` is `true` when a data packet sent in round `t` arrives, and `aOK t` is the same for the ack.
    The theorems hold for every oracle that satisfies `Fair`.
  · One round. The sender sends `(i, input[i])`; past the end of `input` nothing happens any more.
    If the packet arrives, the receiver appends the element when its number `i` is the next position
    it needs, `out.length`, and it sends an ack in both cases (a repeated packet is acked again).
    If the ack arrives too, the sender moves on to `i + 1`.
  · `input[i]?` is `some m` when the element at position `i` is `m`, and `none` past the end.
  · A packet is delivered in its own round or lost: no duplication by the channel, no reordering, no
    corruption. Neither endpoint crashes. A lost ack makes the sender repeat an element that the
    receiver already has, so `out.length` is `i` or `i + 1`.
  · `l₁ <+: l₂` says that `l₁` is a prefix of `l₂`. The last theorem, `delivers`, is `input.take n <+: out` and
    `out <+: input` after `n * (K + 1)` rounds. For `n = input.length` this gives `out = input`.
  · Safety ("nothing wrong is delivered") needs no assumption on the losses. Liveness ("everything is
    delivered, and by when") is false if the channel loses everything: it needs `Fair`.
-/

-- BEGIN SPEC
structure St (α : Type) where
  i : ℕ          -- sender: position of the element it is sending
  out : List α   -- receiver: the elements delivered so far

def init {α : Type} : St α := ⟨0, []⟩

-- One round, with number `t`.
def round {α : Type} (input : List α) (dOK aOK : ℕ → Bool) (t : ℕ) (s : St α) : St α :=
  match input[s.i]? with
  | none => s
  | some m =>
    if dOK t then
      { i := if aOK t then s.i + 1 else s.i
        out := if s.out.length = s.i then s.out ++ [m] else s.out }
    else s

-- The state after `t` rounds.
def run {α : Type} (input : List α) (dOK aOK : ℕ → Bool) : ℕ → St α
  | 0 => init
  | t + 1 => round input dOK aOK t (run input dOK aOK t)

-- Bounded loss: among any `K + 1` consecutive rounds, both packets arrive in at least one, `u`.
def Fair (K : ℕ) (dOK aOK : ℕ → Bool) : Prop :=
  ∀ t, ∃ u, t ≤ u ∧ u ≤ t + K ∧ dOK u ∧ aOK u

-- The frozen inductive invariant: `out` is correct, and has `i` or `i + 1` elements.
def Inv {α : Type} (input : List α) (s : St α) : Prop :=
  s.out <+: input ∧ s.i ≤ s.out.length ∧ s.out.length ≤ s.i + 1
-- END SPEC

/- SKELETON · inv_round
  In all three theorems with a hole, replace the `sorry` after `-- END SPEC` by `by` and indented tactics.
  1. Name the three parts of `hs`, then open `round` and split its `match`:         R1, R2, R3
     checkpoint, two goals:   ⊢ Inv input s                        (nothing left to send)
                              hm : input[s.i]? = some m ⊢ Inv input (if dOK t = true then … else s)
                              (Lean first prints `m✝` and `heq✝`; R3 names them)
  2. In the second goal, BEFORE splitting further, prove the prefix fact once, with `have`:
       hpre : s.out.length = s.i → s.out ++ [m] <+: input
       proof: `intro hlen`, then                 R4 (at hp ⊢) → R5 → R6 → rw [hlen, hm, ← hlen, ← hp]
     checkpoint, before R7   ⊢ s.out ++ [m] = s.out ++ (some m).toList
  3. One goal per combination of the three conditions:                                      R8
     checkpoint, five goals; the first is
       hd : dOK t = true, ha : aOK t = true, hlen : s.out.length = s.i
         ⊢ Inv input { i := s.i + 1, out := s.out ++ [m] }
     In each: unfold `Inv` and rewrite the length (R9), then give the three parts (R10):
     `hp` or `hpre hlen` for the prefix, and arithmetic for the two inequalities.
-/
-- BEGIN SPEC
theorem inv_round {α : Type} {input : List α} {dOK aOK : ℕ → Bool} {t : ℕ} {s : St α}
    (hs : Inv input s) : Inv input (round input dOK aOK t s) :=
-- END SPEC
  by
    obtain ⟨hp, hlo, hhi⟩ := hs
    unfold round
    split
    · exact ⟨hp, hlo, hhi⟩
    · rename_i m hm
      have hpre : s.out.length = s.i → s.out ++ [m] <+: input := by
        intro hlen
        rw [List.prefix_iff_eq_take] at hp ⊢
        rw [List.length_append, List.length_singleton, List.take_add_one, hlen, hm, ← hlen, ← hp]
        rfl
      split_ifs with hd ha hlen hlen
      · simp only [Inv, List.length_append, List.length_singleton]
        exact ⟨hpre hlen, by omega, by omega⟩
      · -- WHY: a repeated packet, whose earlier ack was lost; `hlo` and `hhi` give `s.out.length = s.i + 1`
        simp only [Inv]
        exact ⟨hp, by omega, by omega⟩
      · simp only [Inv, List.length_append, List.length_singleton]
        exact ⟨hpre hlen, by omega, by omega⟩
      · exact ⟨hp, hlo, hhi⟩
      · exact ⟨hp, hlo, hhi⟩

/- GIVEN (proved for you, not part of the spec). The sender never goes back.
  You need only the statement, in `window` and `delivers`.
  It is induction on `b`, starting at `a`; the last round leaves `i` as it is or adds 1. `le_rfl` proves `x ≤ x`.
-/
theorem i_mono {α : Type} {input : List α} {dOK aOK : ℕ → Bool} {a b : ℕ} (hab : a ≤ b) :
    (run input dOK aOK a).i ≤ (run input dOK aOK b).i := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih =>
    refine le_trans ih ?_
    simp only [run]
    unfold round
    split
    · exact le_rfl
    · split_ifs <;> simp

/- SKELETON · window
  While something is left to send, `K + 1` rounds are enough for one step of progress.
  1. Get a good round `u` between `t` and `t + K`:                                         R11
     checkpoint   htu : t ≤ u, huK : u ≤ t + K, hd : dOK u = true, ha : aOK u = true
  2. The rounds before and after `u` lose nothing. Two facts from `i_mono`:                R12
       h1 : (run input dOK aOK t).i ≤ (run input dOK aOK u).i
       h2 : (run input dOK aOK (u + 1)).i ≤ (run input dOK aOK (t + (K + 1))).i
  3. Is something still left to send in round `u`?                                         R13
       by_cases hlen : (run input dOK aOK u).i < input.length
     yes: round `u` itself is the progress; then `omega`:                                  R14
       h3 : (run input dOK aOK (u + 1)).i = (run input dOK aOK u).i + 1
     no:  the progress came before `u`; then `omega`:                                      R12
       h3 : (run input dOK aOK u).i ≤ (run input dOK aOK (u + 1)).i
-/
-- BEGIN SPEC
theorem window {α : Type} {input : List α} {K : ℕ} {dOK aOK : ℕ → Bool}
    (hf : Fair K dOK aOK) (t : ℕ) (hlt : (run input dOK aOK t).i < input.length) :
    (run input dOK aOK t).i + 1 ≤ (run input dOK aOK (t + (K + 1))).i :=
-- END SPEC
  by
    obtain ⟨u, htu, huK, hd, ha⟩ := hf t
    have h1 : (run input dOK aOK t).i ≤ (run input dOK aOK u).i := i_mono htu
    have h2 : (run input dOK aOK (u + 1)).i ≤ (run input dOK aOK (t + (K + 1))).i :=
      i_mono (by omega)
    by_cases hlen : (run input dOK aOK u).i < input.length
    · have h3 : (run input dOK aOK (u + 1)).i = (run input dOK aOK u).i + 1 := by
        simp [run, round, hd, ha, hlen]
      omega
    · -- WHY: everything was sent before round `u`, so `i` had already gone up since round `t`
      have h3 : (run input dOK aOK u).i ≤ (run input dOK aOK (u + 1)).i := i_mono (by omega)
      omega

/- SKELETON · delivers
  1. Safety, for every round, by ordinary induction on `t`:
       hinv : ∀ t, Inv input (run input dOK aOK t)
       zero: `simp` with the definitions `run`, `init`, `Inv`          succ: `inv_round`
  2. Progress, by induction on `n`:
       hi : min n input.length ≤ (run input dOK aOK (n * (K + 1))).i
       zero: `simp`      succ: first R15, so that the goal is about one more window:
     checkpoint   ih : min n input.length ≤ (run input dOK aOK (n * (K + 1))).i
                  ⊢ min (n + 1) input.length ≤ (run input dOK aOK (n * (K + 1) + (K + 1))).i
       Is something left to send after `n * (K + 1)` rounds (R13)?
         yes: `window`, then `omega`       no: `i_mono` over the window (R12), then `omega`
  3. Take `hinv (n * (K + 1))` apart (R1). Its first part is the second claim. For the first
     claim, `input.take n` and `out` are both prefixes of `input`, so compare lengths:     R16
     checkpoint   ⊢ (List.take n input).length ≤ (run input dOK aOK (n * (K + 1))).out.length
     then                                                                       R17, `omega`
-/
-- BEGIN SPEC
theorem delivers {α : Type} {input : List α} {K : ℕ} {dOK aOK : ℕ → Bool}
    (hf : Fair K dOK aOK) (n : ℕ) :
    input.take n <+: (run input dOK aOK (n * (K + 1))).out ∧
      (run input dOK aOK (n * (K + 1))).out <+: input :=
-- END SPEC
  by
    have hinv : ∀ t, Inv input (run input dOK aOK t) := by
      intro t
      induction t with
      | zero => simp [run, init, Inv]
      | succ t ih => exact inv_round ih
    have hi : min n input.length ≤ (run input dOK aOK (n * (K + 1))).i := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Nat.add_one_mul]
        by_cases hlt : (run input dOK aOK (n * (K + 1))).i < input.length
        · have hw := window hf (n * (K + 1)) hlt
          omega
        · have hm : (run input dOK aOK (n * (K + 1))).i
              ≤ (run input dOK aOK (n * (K + 1) + (K + 1))).i := i_mono (by omega)
          omega
    obtain ⟨hp, hlo, hhi⟩ := hinv (n * (K + 1))
    refine ⟨List.prefix_of_prefix_length_le (List.take_prefix n input) hp ?_, hp⟩
    rw [List.length_take]
    omega

end M228

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Safety and progress are separate. `Inv` never mentions the losses, so `inv_round` treats every
    combination of `dOK t` and `aOK t`. Progress is counted by `i` alone: it never goes down
    (`i_mono`), and it goes up in a good round (`window`). `Inv` turns "`i` is large" into "`out` is long".
H2. inv_round: the element is appended only when `s.out.length = s.i`, and then `hm` says that it is the
    right one (R4–R7). window: the good round `u` splits the window in three parts, `t … u`, `u … u + 1` and
    `u + 1 … t + (K + 1)` (W2). delivers: the claim `min n input.length ≤ i` goes up by one per window (W3);
    without the `min` it is false once the whole input is sent.
H3. inv_round: `split_ifs with hd ha hlen hlen`, then in the first goal
    `simp only [Inv, List.length_append, List.length_singleton]` and `exact ⟨hpre hlen, by omega, by omega⟩`.
    window: `obtain ⟨u, htu, huK, hd, ha⟩ := hf t`, and h3 is `by simp [run, round, hd, ha, hlen]`.
    delivers: `refine ⟨List.prefix_of_prefix_length_le (List.take_prefix n input) hp ?_, hp⟩`, then
    `rw [List.length_take]` and `omega`.
-/
