/- M193 | A DFA that computes a binary number mod 3 | 10-15 min | DFA, Language, foldl, reverse list induction, state invariant, Fin, mathlib
GOAL
  A word is a `List Bool` read as a binary number, most significant bit first (`true` is 1, `false` is 0,
  the empty word is 0): `val w` is that number. `mod3` is a DFA (deterministic finite automaton) with
  states `Fin 3 = {0, 1, 2}`. It starts in 0, moves from `s` to `(2 * s + bit) % 3`, and accepts in 0.
  Prove that the language it accepts is the set of words whose number is a multiple of 3.

GUIDE
  Entries R1–R12: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib.Computability.DFA
import Mathlib.Tactic

namespace M193

-- BEGIN SPEC
def val (w : List Bool) : ℕ := w.foldl (fun n b => 2 * n + if b then 1 else 0) 0

def mod3 : DFA Bool (Fin 3) where
  step s b := ⟨(2 * s.val + if b then 1 else 0) % 3, Nat.mod_lt _ (by decide)⟩
  start := 0
  accept := {0}

def multiplesOf3 : Language Bool := {w | val w % 3 = 0}
-- END SPEC

/- SKELETON · mod3_accepts
  1. Before touching the languages, prove an invariant for EVERY word `w` with `have`:
       inv : which number is the state `mod3.eval w`, in terms of `val w`?
     a. Name the word, then do induction that splits off the LAST letter:     R1, R2
     b. Empty word: both sides compute:                                       R4
     c. Word `w ++ [b]`. Prove two one-letter equations with `have`:
          hs : the state after `w ++ [b]`, from the state after `w`           R3 → R4
          hv : `val (w ++ [b])`, from `val w`                                 R5 → R6 → R7
        hs, hv and the induction hypothesis finish it, by arithmetic:         R8
  2. Equality of languages → an `↔` for one word `w`:                         R9
  3. Membership in `mod3.accepts` → a statement about the state:              R10
  4. Restate that goal without `mod3.accept` and `multiplesOf3`:              R11
  5. Put the state in place of `val w % 3`, then compare with 0 in `Fin 3`:   rw [← inv w], R12
-/
-- BEGIN SPEC
theorem mod3_accepts : mod3.accepts = multiplesOf3 :=
-- END SPEC
  by
    have inv : ∀ w : List Bool, (mod3.eval w).val = val w % 3 := by
      intro w
      induction w using List.reverseRecOn with
      | nil => rfl
      | append_singleton w b ih =>
        have hs : (mod3.eval (w ++ [b])).val =
            (2 * (mod3.eval w).val + if b then 1 else 0) % 3 := by
          rw [DFA.eval_append_singleton]
          rfl
        have hv : val (w ++ [b]) = 2 * val w + if b then 1 else 0 := by
          unfold val
          rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
        omega
    ext w
    rw [DFA.mem_accepts]
    change mod3.eval w = 0 ↔ val w % 3 = 0
    rw [← inv w, Fin.val_eq_zero_iff]

end M193

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. What does the state remember about the number read so far? Say it as an equation that holds for
    every word, not only for accepted ones. W2 in the guide does this for another automaton.
H2. The state is the remainder: `have inv : ∀ w : List Bool, (mod3.eval w).val = val w % 3`.
    `foldl` and the DFA both read left to right, so the last letter is the last step. Use
    `induction w using List.reverseRecOn` (R2). In the case `w ++ [b]`, prove
    `hs : (mod3.eval (w ++ [b])).val = (2 * (mod3.eval w).val + if b then 1 else 0) % 3` and
    `hv : val (w ++ [b]) = 2 * val w + if b then 1 else 0`.
H3. hs: `rw [DFA.eval_append_singleton]; rfl`. hv: `unfold val`, then
    `rw [List.foldl_append, List.foldl_cons, List.foldl_nil]`. Then `omega` uses hs, hv and ih.
    After `ext w` and `rw [DFA.mem_accepts]`: `change mod3.eval w = 0 ↔ val w % 3 = 0`.
-/
