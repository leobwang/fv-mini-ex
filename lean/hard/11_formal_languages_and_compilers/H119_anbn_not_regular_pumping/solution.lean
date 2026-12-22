/- H119 | aⁿbⁿ is not regular (pumping lemma) | 45-75 min | pumping lemma, DFA.pumping_lemma, Language, IsRegular, Language.mem_mul, Language.mem_kstar, List.append_eq_append_iff, List.count, List.replicate, congrArg, omega, mathlib
GOAL
  A word is a `List AB` over the two letters `a` and `b`. `anbn` is the language (set of words) of all
  `aⁿbⁿ`: `n` times the letter `a`, then `n` times the letter `b`, for `n = 0, 1, 2, …`. A language is
  regular when some DFA (deterministic finite automaton: finitely many states, one move per letter, some
  states marked accepting) accepts exactly its words. Prove that `anbn` is not regular.
  Tool: the pumping lemma, which is in Mathlib as `DFA.pumping_lemma`. If a DFA with `p` states accepts a
  word `x` of length at least `p`, then `x = a ++ b ++ c` where `b` is not empty, `a ++ b` has length at
  most `p`, and the DFA also accepts every word `a b b … b c`, with any number of copies of `b` (also
  none). (Here `a`, `b`, `c` are words; the letters are written `AB.a`, `AB.b` or `.a`, `.b`.)
  Two theorems. `anbn_not_pumpable`: for every `p`, some word of `anbn` with at least `p` letters has no
  such cut. `anbn_not_regular` follows from it and the lemma.
  Another standard route to the second one, the Myhill–Nerode theorem on left quotients, is M197; its
  names are banned.
BANNED: isRegular_iff_finite_range_leftQuotient, finite_range_leftQuotient, of_finite_range_leftQuotient, leftQuotient_accepts, leftQuotient_accepts_apply

GUIDE
  Entries R1–R26: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib.Computability.DFA
import Mathlib.Tactic

open Computability

namespace H119

-- BEGIN SPEC
inductive AB | a | b
  deriving DecidableEq

/-- The words aⁿbⁿ: `n` times the letter `a`, then `n` times the letter `b`. -/
def anbn : Language AB := {w | ∃ n, w = List.replicate n .a ++ List.replicate n .b}
-- END SPEC

/- SKELETON · pump_twice   (milestone 1: used by anbn_not_pumpable)
  `{a}` is the language with the one word `a`, `*` puts two words one after the other, and `{b}∗` holds
  the words made of any number of copies of `b`. So `h` says: every word `a b … b c` is in `L`.
  1. Prove that the word is of that form, as a fact. Write the type of the language out:
       hm : a ++ b ++ b ++ c ∈ ({a} * {b}∗ * {c} : Language α)
     a. `*` groups to the left. Cut off the last factor `{c}`, then the first factor `{a}`. Lean cannot
        guess where to cut; you name both parts each time:                             R1 → R2 → R3
        Checkpoint, after the first cut: `⊢ a ++ b ++ b ∈ {a} * {b}∗`.
     b. The equation that is left after the second cut only moves brackets:             R7
     c. The part in the star: which list of words, each of them `b`, gives it?          R4 → R5
        (The `rw` of R4 only shows you what to give; the `refine` after it also works alone.)
        Every word in your list is `b`:                                                 R6
  2. Use `h` on hm:                                                                     R8
-/
-- MILESTONE (optional: change or delete)
theorem pump_twice {α : Type} {L : Language α} {a b c : List α} (h : {a} * {b}∗ * {c} ≤ L) :
    a ++ b ++ b ++ c ∈ L := by
  have hm : a ++ b ++ b ++ c ∈ ({a} * {b}∗ * {c} : Language α) := by
    rw [Language.mem_mul]
    refine ⟨a ++ b ++ b, ?_, c, rfl, rfl⟩
    rw [Language.mem_mul]
    refine ⟨a, rfl, b ++ b, ?_, ?_⟩
    · rw [Language.mem_kstar]
      refine ⟨[b, b], ?_, ?_⟩
      · simp
      · intro y hy
        simp at hy
        exact hy
    · rw [List.append_assoc]
  exact h hm

/- SKELETON · prefix_all_a   (milestone 2: used by milestone 3)
  `a ++ b` is at most as long as the block of `a`s, so it lies inside that block.
  1. Both sides of `h` are a two-part word. Compare the two cuts; two cases, with an
     overlap word `t`:                                                                  R9 → R10
     Checkpoint: first case `ht : a ++ b = List.replicate p AB.a ++ t`,
                 second case `ht : List.replicate p AB.a = a ++ b ++ t`.
  2. First case: the cut after `a ++ b` comes at the end of the block or later. By `hlen` it is not later.
     a. Compare the lengths in `ht`; call it hl:                                        R11 → R12
          hl : a.length + b.length = p + t.length
     b. h0 : `t` is the empty word, from hl and `hlen`:                                 R13 → R17
     c. Remove `t` from `ht`:                                                           rw, R14
     d. Two words that make up a block of `a`s together are blocks of `a`s:             R15
  3. Second case: turn `ht` around, then take the block apart as in 2d. There are three
     words, so do it twice:                                                             R16, R15
-/
-- MILESTONE (optional: change or delete)
theorem prefix_all_a {p : ℕ} {a b c : List AB}
    (h : List.replicate p .a ++ List.replicate p .b = a ++ b ++ c)
    (hlen : a.length + b.length ≤ p) : b = List.replicate b.length .a := by
  rw [List.append_eq_append_iff] at h
  rcases h with ⟨t, ht, -⟩ | ⟨t, ht, -⟩
  · have hl := congrArg List.length ht
    simp at hl
    have h0 : t = [] := by
      rw [← List.length_eq_zero_iff]
      omega
    rw [h0, List.append_nil] at ht
    rw [List.append_eq_replicate_iff] at ht
    exact ht.2.2
  · have ht := ht.symm
    rw [List.append_eq_replicate_iff] at ht
    rw [List.append_eq_replicate_iff] at ht
    exact ht.2.1.2.2

/- SKELETON · pumped_counts   (milestone 3: used by anbn_not_pumpable)
  Do not look for the shape of the pumped word. Count its letters.
  1. Milestone 2 for this word; call it hb. `b` is on both sides of it, so `simp [hb]` loops. Count with
     hb as in step 2. (Or use `rw [hb]`, which rewrites once: in the two counts of `h` and in the goal.
     Then the two counts of hb are not needed.)
  2. Turn the two equations between words into four between numbers: count `AB.a`, and
     count `AB.b`, in `h` and in hb:                                                    R11
  3. Evaluate the four counts:                                                          R18 → R19 → R20
     Checkpoint, from `h` with `AB.a`: `p = List.count AB.a a + (List.count AB.a b + List.count AB.a c)`;
     from hb: `List.count AB.a b = b.length` and `List.count AB.b b = 0`.
  4. Split the two counts in the goal in the same way; the rest is arithmetic:          R18 → R17
-/
-- MILESTONE (optional: change or delete)
theorem pumped_counts {p : ℕ} {a b c : List AB}
    (h : List.replicate p .a ++ List.replicate p .b = a ++ b ++ c)
    (hlen : a.length + b.length ≤ p) :
    (a ++ b ++ b ++ c).count .a = p + b.length ∧ (a ++ b ++ b ++ c).count .b = p := by
  have hb := prefix_all_a h hlen
  have haa := congrArg (List.count AB.a) h
  have hbb := congrArg (List.count AB.b) h
  have hba := congrArg (List.count AB.a) hb
  have hb0 := congrArg (List.count AB.b) hb
  simp [List.count_replicate] at haa hbb hba hb0
  simp only [List.count_append]
  omega

/- SKELETON · anbn_counts_eq   (milestone 4: used by anbn_not_pumpable)
  1. A word of `anbn` is an `aⁿbⁿ`: take the `n` out of `h`, and put that word for `w`:   R21
  2. Evaluate both counts:                                                              R18 → R19 → R20
-/
-- MILESTONE (optional: change or delete)
theorem anbn_counts_eq {w : List AB} (h : w ∈ anbn) : w.count .a = w.count .b := by
  obtain ⟨n, rfl⟩ := h
  simp [List.count_replicate]

/- SKELETON · anbn_not_pumpable
  Prove the four milestones first. The statement ends in `:=`: start the proof with `by`.
  1. Choose the word `x`. How long must the block of `a`s be, so that `a ++ b` cannot leave it? (Your
     decision.) Name `x` with `refine ⟨…, ?_, ?_, ?_⟩`, as in R2; three goals are left:
     a. `x` is in `anbn`:                                                               R22
     b. `x` has at least `p` letters:                                                   R12
     c. no cut of `x` works. `intro` the words `a b c` and four facts: habc (the cut), hlen (`a ++ b` is
        short), hb (`b` is not empty) and hpump (every word `a b … b c` is in `anbn`).
        Checkpoint: the goal is now `⊢ False`.
  2. The word with `b` twice is in `anbn` (milestone 1); call it hw.
  3. It has as many `a`s as `b`s (milestone 4). But milestone 3 counts both letters.
     Arithmetic finds the contradiction, once hb is a fact about a length:              R23 → R17
-/
-- BEGIN SPEC
theorem anbn_not_pumpable (p : ℕ) :
    ∃ x ∈ anbn, p ≤ x.length ∧ ∀ a b c : List AB, x = a ++ b ++ c → a.length + b.length ≤ p →
      b ≠ [] → ¬ {a} * {b}∗ * {c} ≤ anbn :=
-- END SPEC
  by
    -- WHY: with exactly `p` letters `a`, the part `a ++ b` of length ≤ `p` stays inside them
    refine ⟨List.replicate p AB.a ++ List.replicate p AB.b, ?_, ?_, ?_⟩
    · exact ⟨_, rfl⟩
    · simp
    · intro a b c habc hlen hb hpump
      have hw := pump_twice hpump
      have h1 := anbn_counts_eq hw
      obtain ⟨h2, h3⟩ := pumped_counts habc hlen
      rw [← List.length_pos_iff] at hb
      omega

/- SKELETON · anbn_not_regular
  1. Suppose `anbn` is regular; get the automaton:                                      R24
     Checkpoint: `M : DFA AB σ, hM : M.accepts = anbn ⊢ False`.
  2. Use `anbn_not_pumpable`. For which `p`? (Lean writes the number of states of `M` as `Fintype.card σ`.)
     `obtain` the word `x` and its three facts; call them hx, hlong and hcut.
  3. `M` accepts `x` (rewrite in hx, from right to left):                               R25
  4. Apply the pumping lemma to hx and hlong:                                           R26
     You get the words `a b c` and four facts: habc, hlen, hb and hpump.
  5. hpump speaks of `M.accepts`; make it speak of `anbn`:                              R25
     hcut says that this cannot be. It takes `a b c` and the four facts, one after the other, like a
     function.
-/
-- BEGIN SPEC
theorem anbn_not_regular : ¬ anbn.IsRegular :=
-- END SPEC
  by
    rintro ⟨σ, _, M, hM⟩
    obtain ⟨x, hx, hlong, hcut⟩ := anbn_not_pumpable (Fintype.card σ)
    rw [← hM] at hx
    obtain ⟨a, b, c, habc, hlen, hb, hpump⟩ := M.pumping_lemma hx hlong
    rw [hM] at hpump
    exact hcut a b c habc hlen hb hpump

end H119

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Take `aᵖbᵖ`. The part `b` that repeats lies within the first `p` letters, so it consists of `a`s only.
    Repeating it adds `a`s and no `b`: the counts are no longer equal, but in a word of `anbn` they are.
    For the second theorem, `p` is the number of states.
H2. `pump_twice`: cut as `a ++ b ++ b` and `c` (R1, R2), then as `a` and `b ++ b`; the list for the star is
    `[b, b]` (R4).
    `prefix_all_a`: `rw [List.append_eq_append_iff] at h` (R9), then `rcases` (R10). In the first case
    `congrArg List.length ht` (R11) gives `t = []`; `List.append_eq_replicate_iff` (R15) ends both cases.
    `pumped_counts`: first hb from `prefix_all_a`. Then `congrArg` (R11) with `List.count AB.a` and with
    `List.count AB.b`, for `h` and for hb: four facts. Evaluate them with `simp [List.count_replicate] at …`
    (R18–R20), split the goal with `simp only [List.count_append]`, then `omega`.
    `anbn_counts_eq`: `obtain` with `rfl` (R21), then `simp` with `List.count_replicate` (R18–R20).
    `anbn_not_pumpable`: the word is `List.replicate p AB.a ++ List.replicate p AB.b`.
    `anbn_not_regular`: use `anbn_not_pumpable (Fintype.card σ)`; the lemma is `M.pumping_lemma hx hlong` (R26).
H3. `pump_twice`: `refine ⟨a ++ b ++ b, ?_, c, rfl, rfl⟩`, `refine ⟨a, rfl, b ++ b, ?_, ?_⟩`,
    `refine ⟨[b, b], ?_, ?_⟩`; at the end `exact h hm`.
    `prefix_all_a`: `have h0 : t = [] := by rw [← List.length_eq_zero_iff]; omega`, then
    `rw [h0, List.append_nil, List.append_eq_replicate_iff] at ht`, `exact ht.2.2`. Second case:
    `have ht := ht.symm`, `rw [List.append_eq_replicate_iff] at ht` twice, `exact ht.2.1.2.2`.
    `pumped_counts`: `have hb := prefix_all_a h hlen`, `have haa := congrArg (List.count AB.a) h`,
    `have hbb := congrArg (List.count AB.b) h`, `have hba := congrArg (List.count AB.a) hb`,
    `have hb0 := congrArg (List.count AB.b) hb`, `simp [List.count_replicate] at haa hbb hba hb0`.
    `anbn_counts_eq`: `obtain ⟨n, rfl⟩ := h`, `simp [List.count_replicate]`.
    `anbn_not_pumpable`: `exact ⟨_, rfl⟩`; `simp`; then `intro a b c habc hlen hb hpump`,
    `have hw := pump_twice hpump`, `have h1 := anbn_counts_eq hw`,
    `obtain ⟨h2, h3⟩ := pumped_counts habc hlen`, `rw [← List.length_pos_iff] at hb`, `omega`.
    `anbn_not_regular`: `rintro ⟨σ, _, M, hM⟩`, `rw [← hM] at hx` before the lemma, `rw [hM] at hpump`
    after it, `exact hcut a b c habc hlen hb hpump`.
-/
