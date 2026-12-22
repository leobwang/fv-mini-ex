/- M309 | Round robin: waiting is bounded by (n-1)·q | 15-20 min | induction, Finset.sum_range_succ, Nat.mod, existential witness, omega, scheduling, mathlib
GOAL
  Round robin shares one processor among `n` processes, numbered 0 … n-1, by giving them turns in a fixed circle.
  Turns are numbered 0, 1, 2, …; turn `k` belongs to process `k % n` and lasts `len k` time slots. A turn never lasts
  longer than the quantum `q`, the longest time a process may keep the processor in one go. `len k = 0` means that
  the process is blocked (it has nothing to run) and its turn is skipped. Turns follow each other without a gap, so
  turn `k` starts at time `S len k`, the total length of the turns before it.
  Prove that a waiting process is served soon: (1) `m` turns take at most `m * q` slots; (2) if turn `k` is not a turn
  of process `i`, one of the next `n - 1` turns is; (3) if some other process runs at time `t`, a turn of process `i`
  starts at the latest at time `t + (n - 1) * q`.
  Model: discrete time, one processor, switching between processes costs nothing.

GUIDE
  Entries R1–R15: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M309

-- BEGIN SPEC
/-- the time at which turn `k` starts: the lengths of the turns `0 … k - 1` added up -/
def S (len : ℕ → ℕ) (k : ℕ) : ℕ := ∑ j ∈ Finset.range k, len j

/-- turn `k` is running at time `t`: it has started, and the next turn has not -/
def running (len : ℕ → ℕ) (k t : ℕ) : Prop := S len k ≤ t ∧ t < S len (k + 1)
-- END SPEC

/- SKELETON · start_le
  1. Induction on the number of turns `m`:                                       R1
  2. Case 0: no turn passes, and plain `simp` closes it.                         simp
  3. Case m + 1: one more turn, turn `k + m`.
     3a. A fact `hs`: its length is added to the start time.                     R2 → R3 → R4
           hs : S len (k + (m + 1)) = S len (k + m) + len (k + m)
     3b. A fact `hl`: that one length is at most `q`.                            R5
     3c. Multiply out `(m + 1) * q`. The state is then
           ih : S len (k + m) ≤ S len k + m * q
           hs : S len (k + (m + 1)) = S len (k + m) + len (k + m)
           hl : len (k + m) ≤ q
           ⊢ S len (k + (m + 1)) ≤ S len k + (m * q + q)
         and the rest is arithmetic:                                             R6 → R7
-/
-- BEGIN SPEC
theorem start_le (len : ℕ → ℕ) (q : ℕ) (hq : ∀ k, len k ≤ q) (k m : ℕ) :
    S len (k + m) ≤ S len k + m * q :=
-- END SPEC
  by
    induction m with
    | zero => simp
    | succ m ih =>
      have hs : S len (k + (m + 1)) = S len (k + m) + len (k + m) := by
        unfold S
        rw [← Nat.add_assoc]
        rw [Finset.sum_range_succ]
      have hl := hq (k + m)
      -- WHY: `omega` sees `(m + 1) * q` and `m * q` as two unrelated unknowns until this rewrite.
      rw [Nat.succ_mul]
      omega

/- SKELETON · next_turn
  Find the number of turns `d` on paper first. Take n = 5 and let turn `k` belong to process 3. How many turns
  later is it the turn of process 4? Of process 1? Write both answers with `n`, `i` and `k % n`: the second one has
  to go around the end of the circle.
  1. A fact `hr`: the owner of turn `k` is one of the `n` processes.             R8
           hr : k % n < n
  2. Two cases: `i` comes before or after the owner in the numbering.            R9
           h : i < k % n      or      h : i > k % n
  3. In each case, give your `d`; arithmetic checks the two bounds:              R10
     What is left is `(k + d) % n = i`, with your number in place of `d`:
       replace `k` by `k % n` inside the remainder                               R11
       a fact `hd` by arithmetic: what `k % n + d` is, without any `%`           R7, rw [hd]
       only when you went around the end: remove the extra `n`                   R12
       the remainder of a number below `n`                                       R13
-/
-- BEGIN SPEC
theorem next_turn (n i k : ℕ) (hi : i < n) (hne : i ≠ k % n) :
    ∃ d, 1 ≤ d ∧ d ≤ n - 1 ∧ (k + d) % n = i :=
-- END SPEC
  by
    have hr : k % n < n := Nat.mod_lt k (by omega)
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · refine ⟨i + n - k % n, by omega, by omega, ?_⟩
      rw [← Nat.mod_add_mod]
      have hd : k % n + (i + n - k % n) = i + n := by omega
      rw [hd]
      rw [Nat.add_mod_right]
      rw [Nat.mod_eq_of_lt hi]
    · refine ⟨i - k % n, by omega, by omega, ?_⟩
      rw [← Nat.mod_add_mod]
      have hd : k % n + (i - k % n) = i := by omega
      rw [hd]
      rw [Nat.mod_eq_of_lt hi]

/- SKELETON · bounded_wait
  No induction here: combine the two theorems above.
  1. Split `h` into two facts; the name `running` is no obstacle:                R14
           h0 : S len k0 ≤ t
           h1 : t < S len (k0 + 1)
     To see what `running` says before you split it (optional):                  R2
  2. Ask `next_turn` how many turns later process `i` is served:                 R14
  3. Name that turn, and check the first two claims about it:                    R10
     What is left is the time bound:
           hdn : d ≤ n - 1
           ⊢ S len (k0 + d) ≤ t + (n - 1) * q
  4. A fact `hS`: how long those turns take, from `start_le`.                    R5
  5. A fact `hm`: fewer turns take less time, as an inequality of products.      R15
  6. Arithmetic:                                                                 R7
-/
-- BEGIN SPEC
theorem bounded_wait (n q : ℕ) (len : ℕ → ℕ) (hq : ∀ k, len k ≤ q) (i k0 t : ℕ) (hi : i < n)
    (h : running len k0 t) (hne : i ≠ k0 % n) :
    ∃ k1, k0 < k1 ∧ k1 % n = i ∧ S len k1 ≤ t + (n - 1) * q :=
-- END SPEC
  by
    obtain ⟨h0, h1⟩ := h
    obtain ⟨d, hd1, hdn, hmod⟩ := next_turn n i k0 hi hne
    refine ⟨k0 + d, by omega, hmod, ?_⟩
    -- WHY: counting all `d` turns from the start of turn `k0` is enough, because `S len k0 ≤ t`.
    have hS := start_le len q hq k0 d
    have hm : d * q ≤ (n - 1) * q := Nat.mul_le_mul_right q hdn
    omega

end M309

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Count turns first and slots second. Process `i` is some number `d` of turns away, `d` is at most `n - 1`, and
    each of those turns costs at most `q` slots. The remainder `k % n` tells you where in the circle you are.
H2. `start_le`: induction on `m` (R1); in the step peel off the last turn (R3, R4) and multiply out (R6).
    `next_turn`: split on `i < k % n` or `i > k % n` (R9). If `i` is still ahead, `d` is a difference. If `i` was
    already passed, add one full circle to that difference. Then R10 → R11 → R12 → R13.
    `bounded_wait`: take `d` from `next_turn` (R14), use `start_le` with `d` turns (R5), then R15 and R7.
H3. `start_le`, for `hs`: `unfold S; rw [← Nat.add_assoc, Finset.sum_range_succ]`; then `have hl := hq (k + m)`,
    `rw [Nat.succ_mul]`, `omega`.
    `next_turn`: `d` is `i + n - k % n` when `i < k % n`, and `i - k % n` when `i > k % n`. First case:
    `have hd : k % n + (i + n - k % n) = i + n := by omega`, after `rw [← Nat.mod_add_mod]`.
    `bounded_wait`: `refine ⟨k0 + d, by omega, hmod, ?_⟩`, `have hS := start_le len q hq k0 d`,
    `have hm : d * q ≤ (n - 1) * q := Nat.mul_le_mul_right q hdn`, `omega`.
-/
