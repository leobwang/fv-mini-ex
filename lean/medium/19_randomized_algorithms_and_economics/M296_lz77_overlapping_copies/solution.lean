/- M296 | LZ77 back-references may overlap | 15-20 min | List.foldlM, Option monad, induction generalizing the output, List.replicate, List.flatten, List.getD, LZ77, mathlib
GOAL
  LZ77 compresses a list of symbols (type `α`) into tokens (`Tok α`). `lit a` means "write the symbol
  `a`"; `copy dist len` means "`len` times, write again the symbol found `dist` places before the
  current end of the output". `copyN out dist len` does that copy, one symbol at a time, on the output
  `out` written so far. `step out t` runs one token `t` and returns `some` new output, or `none` when a
  copy is invalid (valid: `1 ≤ dist ≤ out.length`). `decode ts` runs the tokens `ts` from the empty
  output and stops at the first `none`.
  When `len > dist`, a copy overlaps itself: it reads symbols it has just written. Prove what that gives
  for every length: after `lit a`, `copy 1 n` extends the output to a run of `n + 1` copies of `a`
  (`List.replicate m x` is the list of `m` copies of `x`); after `lit a, lit b`, `copy 2 (2 * k)`
  repeats the pair `a b`, `k + 1` times in all (`List.flatten` joins a list of lists into one list).

GUIDE
  Entries R1–R15: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M296

-- BEGIN SPEC
inductive Tok (α : Type) where
  | lit (a : α)
  | copy (dist len : ℕ)

def copyN {α : Type} [Inhabited α] (out : List α) (dist : ℕ) : ℕ → List α
  | 0 => out
  | n + 1 => copyN (out ++ [out.getD (out.length - dist) default]) dist n

def step {α : Type} [Inhabited α] (out : List α) : Tok α → Option (List α)
  | .lit a => some (out ++ [a])
  | .copy dist len => if 1 ≤ dist ∧ dist ≤ out.length then some (copyN out dist len) else none

def decode {α : Type} [Inhabited α] (ts : List (Tok α)) : Option (List α) :=
  ts.foldlM step []
-- END SPEC

-- WHY: `∀ k` stays in the goal, because the recursive call of `copyN` has a longer output.
theorem copyN_one {α : Type} [Inhabited α] (a : α) (n : ℕ) :
    ∀ k, copyN (List.replicate (k + 1) a) 1 n = List.replicate (k + 1 + n) a := by
  induction n with
  | zero =>
    intro k
    rfl
  | succ n ih =>
    intro k
    have h1 : (List.replicate (k + 1) a).getD ((List.replicate (k + 1) a).length - 1) default = a := by
      simp
    rw [copyN, h1]
    rw [← List.replicate_succ', ih]
    have e : k + 1 + 1 + n = k + 1 + (n + 1) := by omega
    rw [e]

/- SKELETON · run_length
  1. First a lemma about `copyN` alone, written above this theorem. `copyN` recurses with a longer
     output, so a statement about the one-symbol output `[a]` does not survive the induction. Say what
     `copy 1 n` does to an output made of `k + 1` copies of `a`, for every `k`.
     Proof, by induction on `n` with the `∀ k` still in the goal:                   R7
       zero: nothing is copied; both sides compute to the same list                rfl
       succ: a fact for the symbol that is read, which is `a`                      R9
             run one round of `copyN`, then use the fact                           R1, rw [fact]
               Checkpoint: `copyN ((…) ++ [a]) 1 n = (…)`
             the longer output is again a run of `a`: use the hypothesis           R10 → R8
             the two lengths are equal                                             R11
  2. The theorem. Unfold `decode`                                                  R1
     the `lit`: take it off the list, run it, pass its output on                   R2 → R1 → R3
       Checkpoint: `List.foldlM step ([] ++ [a]) [Tok.copy 1 n] = some (…)`
     the `copy`: the same, and its `if` takes the valid branch                     R2 → R1 → R4 → R3
       Checkpoint: `List.foldlM step (copyN ([] ++ [a]) 1 n) [] = some (…)`
     no tokens are left                                                            R5
  3. Your lemma, at the `k` for which the output is `[a]`, is the equation under `some`.
     Make the lengths agree, then close                                            R11 → R6
-/
-- BEGIN SPEC
theorem run_length {α : Type} [Inhabited α] (a : α) (n : ℕ) :
    decode [.lit a, .copy 1 n] = some (List.replicate (n + 1) a) :=
-- END SPEC
  by
  have h := copyN_one a n 0
  rw [decode]
  rw [List.foldlM_cons, Option.bind_eq_bind, step, Option.bind_some]
  rw [List.foldlM_cons, Option.bind_eq_bind, step, if_pos (by simp), Option.bind_some]
  rw [List.foldlM_nil]
  have e : n + 1 = 0 + 1 + n := by omega
  rw [e]
  -- WHY: `[] ++ [a]` and `List.replicate (0 + 1) a` compute to the same list, so `exact` accepts `h`.
  exact congrArg some h

theorem copyN_two {α : Type} [Inhabited α] (a b : α) (k : ℕ) :
    ∀ out, copyN (out ++ [a, b]) 2 (2 * k) = out ++ (List.replicate (k + 1) [a, b]).flatten := by
  induction k with
  | zero =>
    intro out
    rfl
  | succ k ih =>
    intro out
    have h1 : (out ++ [a, b]).getD ((out ++ [a, b]).length - 2) default = a := by simp
    -- WHY: the second read already sees the `a` that the first round wrote.
    have h2 : (out ++ [a, b] ++ [a]).getD ((out ++ [a, b] ++ [a]).length - 2) default = b := by simp
    have e : out ++ [a, b] ++ [a] ++ [b] = out ++ [a, b] ++ [a, b] := by simp
    rw [Nat.mul_succ]
    rw [copyN, h1, copyN, h2]
    rw [e, ih]
    rw [List.replicate_succ (n := k + 1), List.flatten_cons]
    rw [List.append_assoc]

/- SKELETON · period_two
  1. Again a lemma about `copyN` first. Two rounds write one more pair `a b`, and what stands before the
     last two symbols never matters. Say what `copy 2 (2 * k)` does to an output that ends in `a, b`,
     for everything that may stand before them.
     Proof, by induction on `k`, again with the `∀` in the goal:                    R7
       zero: as before                                                             rfl
       succ: two facts for the two symbols that are read; the second is read
             from an output that is already one symbol longer                      R9, R9
             `2 * (k + 1)` rounds are two rounds more than `2 * k`                 R12
             run a round and use its fact, twice                                   R1, rw [fact]
               Checkpoint: `copyN (out ++ [a, b] ++ [a] ++ [b]) 2 (2 * k) = (…)`
             regroup the output so that it ends in one pair: the hypothesis        R13 → R8
             on the right, take the first pair out of the `k + 2` pairs            R14
               Checkpoint: `out ++ [a, b] ++ (…) = out ++ ([a, b] ++ (…))`
             regroup                                                               R15
  2. The theorem: unfold, run two `lit` and one `copy` as in `run_length`          R1–R5
       Checkpoint after both `lit`:
         `List.foldlM step ([] ++ [a] ++ [b]) [Tok.copy 2 (2 * k)] = some (…)`
  3. Close with your lemma, with nothing before the pair                           R6
-/
-- BEGIN SPEC
theorem period_two {α : Type} [Inhabited α] (a b : α) (k : ℕ) :
    decode [.lit a, .lit b, .copy 2 (2 * k)] = some ((List.replicate (k + 1) [a, b]).flatten) :=
-- END SPEC
  by
  have h := copyN_two a b k []
  rw [decode]
  rw [List.foldlM_cons, Option.bind_eq_bind, step, Option.bind_some]
  rw [List.foldlM_cons, Option.bind_eq_bind, step, Option.bind_some]
  rw [List.foldlM_cons, Option.bind_eq_bind, step, if_pos (by simp), Option.bind_some]
  rw [List.foldlM_nil]
  exact congrArg some h

end M296

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Run two rounds of `copy 1 n` on paper. After each round the output is longer, but it still has the same
    form. Which statement holds before and after every round? Ask the same about `copy 2 (2 * k)`, looking
    at every second round.
H2. Each theorem is one lemma about `copyN`, plus running the tokens (R1–R6). Each lemma is an induction on
    the length (R7) whose statement begins with `∀`: over the length of the run in the first, over the
    list before the last pair in the second. The hypothesis is then used at a longer output (R8).
H3. `copyN_one : ∀ k, copyN (List.replicate (k + 1) a) 1 n = List.replicate (k + 1 + n) a`; the successor
    case is `rw [copyN, h1, ← List.replicate_succ', ih]` with `h1` the fact from R9, then R11. Use it at
    `k = 0`.
    `copyN_two : ∀ out, copyN (out ++ [a, b]) 2 (2 * k) = out ++ (List.replicate (k + 1) [a, b]).flatten`;
    after `rw [Nat.mul_succ]` the successor case runs `rw [copyN, h1, copyN, h2]`. Use it at `out = []`.
-/
