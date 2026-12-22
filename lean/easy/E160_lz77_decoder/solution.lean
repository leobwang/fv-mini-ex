/- E160 | Running the LZ77 decoder | 2-3 min | rfl, decide, List.foldlM, Option monad, inductive tokens, LZ77, mathlib
GOAL
  LZ77 compresses a list of symbols (type `α`) into tokens (`Tok α`). `lit a` means "write the symbol
  `a`"; `copy dist len` means "`len` times, write again the symbol found `dist` places before the
  current end of the output". `copyN out dist len` does that copy, one symbol at a time, on the output
  `out` written so far. `step out t` runs one token `t` and returns `some` new output, or `none` when a
  copy is invalid (valid: `1 ≤ dist ≤ out.length`). `decode ts` runs the tokens `ts` from the empty
  output and stops at the first `none`. Prove what `decode` returns on two token lists: one whose copy
  is longer than its distance, so it reads symbols it has just written, and one whose copy points
  before the start of the output.

GUIDE
  Entries R1–R7: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace E160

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

/- SKELETON · ex_overlap
  1. On paper, cover the right-hand side and run the tokens: after the two `lit` the output is
     `ab`, and `copy 2 3` writes 3 symbols although only 2 lie behind it. Which are they?
  2. Every token is concrete, so the equation holds by evaluation: one step.                 R1 or R2
  Optional, to watch the decoder run:
     unfold `decode`                                                                         R3
     for each `lit`: take the token off the list, run it, pass its output on                 R4, R3, R5
       Checkpoint after both: `List.foldlM step ([] ++ ['a'] ++ ['b']) [Tok.copy 2 3] = …`
     the `copy`: take it off, run it, decide its `if`, pass its output on                    R4, R3, R7, R5
       Checkpoint: `List.foldlM step (copyN ([] ++ ['a'] ++ ['b']) 2 3) [] = …`
     what is left is again an evaluation                                                     R1
-/
-- BEGIN SPEC
theorem ex_overlap :
    decode [.lit 'a', .lit 'b', .copy 2 3] = some ['a', 'b', 'a', 'b', 'a'] :=
-- END SPEC
  by rfl

-- The same run, one token at a time (the optional route of the SKELETON).
example : decode [.lit 'a', .lit 'b', .copy 2 3] = some ['a', 'b', 'a', 'b', 'a'] := by
  rw [decode]
  rw [List.foldlM_cons, Option.bind_eq_bind, step, Option.bind_some]
  rw [List.foldlM_cons, Option.bind_eq_bind, step, Option.bind_some]
  rw [List.foldlM_cons, Option.bind_eq_bind, step, if_pos (by decide), Option.bind_some]
  rfl

/- SKELETON · ex_invalid
  1. On paper: how long is the output when `copy 2 1` runs, and what does `step` then return?
  2. One evaluation step again.                                                              R1 or R2
  Optional, to see where the `none` comes from:
     unfold `decode`, then the `lit` as above                                                R3, R4, R3, R5
       Checkpoint: `List.foldlM step ([] ++ ['a']) [Tok.copy 2 1] = none`
     the `copy`: take it off, run it; this time the test of the `if` is false                R4, R3, R7
     a `none` ends the whole run                                                             R6
-/
-- BEGIN SPEC
theorem ex_invalid : decode [.lit 'a', .copy 2 1] = (none : Option (List Char)) :=
-- END SPEC
  by decide

-- The optional route: the `none` of the invalid copy ends the run.
example : decode [.lit 'a', .copy 2 1] = (none : Option (List Char)) := by
  rw [decode]
  rw [List.foldlM_cons, Option.bind_eq_bind, step, Option.bind_some]
  rw [List.foldlM_cons, Option.bind_eq_bind, step, if_neg (by decide)]
  rw [Option.bind_none]

end E160

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Nothing here is a variable: the token lists are concrete, and `decode`, `step` and `copyN` are
    functions Lean can run. No induction and no lemma is needed.
H2. Both sides of each equation compute to the same value. R1 and R2 are the two tactics that prove an
    equation by computing.
H3. Start tactic mode with `by`; the whole proof is then `rfl` (R1), or `decide` (R2), for either
    theorem.
-/
