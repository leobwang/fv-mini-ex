/- H174 | LZ77 decompression inverts compression | 1.5-2 h | List.foldlM, Option monad, fun_induction, termination_by, induction generalizing, fold invariant, List.foldlRecOn, List.take, getElem?, LZ77, compression, mathlib
GOAL
  LZ77 writes a list `s` as tokens: `lit a` is the symbol `a`; `copy dist len` repeats `len` symbols, read one
  at a time `dist` places before the end of the output so far. Prove that `decode` gives back `s` from
  `compress W L s`, for every window `W` (the largest distance tried) and limit `L` (the longest copy).

GUIDE
  Entries R1–R25: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace H174

/- THE MODEL (the definitions below, in order; `α` is the type of symbols)
  · `copyN` runs a copy one symbol at a time. `step` runs one token; it is `none` for an invalid copy
    (valid: `1 ≤ dist ≤ length of the output`). `decode` runs all tokens from the empty output.
  · `matchLen s d i L`: how many symbols from position `i` on, at most `L`, equal the symbol `d` places
    before them. The symbols they are compared with may themselves lie at or after `i` (when the match is
    longer than `d`), so a copy may read what it has just written.
  · `bestMatch s W L i`: a pair (distance, length), the longest match over the distances `1, …, min W i`,
    the nearest one if there are several, and `(0, 0)` if nothing matches. It is a left fold of `longer`,
    which compares the best pair so far with one more distance.
  · `compressFrom s W L i`: the tokens for `s` from position `i` on. A best match of length 2 or more
    becomes a `copy`, and `i` jumps over it; otherwise `s[i]` becomes a `lit`.
  · `compress W L s` starts at position 0. With `W = 4`, `L = 8`, the string `abababababc` becomes
    `lit a, lit b, copy 2 8, lit c`.
-/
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

def matchLen {α : Type} [DecidableEq α] (s : List α) (d : ℕ) : ℕ → ℕ → ℕ
  | _, 0 => 0
  | i, L + 1 => if i < s.length ∧ s[i]? = s[i - d]? then matchLen s d (i + 1) L + 1 else 0

def longer {α : Type} [DecidableEq α] (s : List α) (L i : ℕ) (best : ℕ × ℕ) (d : ℕ) : ℕ × ℕ :=
  if best.2 < matchLen s d i L then (d, matchLen s d i L) else best

def bestMatch {α : Type} [DecidableEq α] (s : List α) (W L i : ℕ) : ℕ × ℕ :=
  (List.range' 1 (min W i)).foldl (longer s L i) (0, 0)

def compressFrom {α : Type} [DecidableEq α] (s : List α) (W L i : ℕ) : List (Tok α) :=
  if h : i < s.length then
    if 2 ≤ (bestMatch s W L i).2 then
      .copy (bestMatch s W L i).1 (bestMatch s W L i).2 ::
        compressFrom s W L (i + (bestMatch s W L i).2)
    else
      .lit s[i] :: compressFrom s W L (i + 1)
  else []
termination_by s.length - i

def compress {α : Type} [DecidableEq α] (W L : ℕ) (s : List α) : List (Tok α) :=
  compressFrom s W L 0
-- END SPEC

/- SKELETON · copyN_take   (milestone 1: a copy of a real match writes the next `l` symbols of `s`)
  1. Induction on the length `l`, for every position `i`                                      R1
     zero: nothing is copied, both sides compute to the same list                            rfl
  2. succ: the first matching symbol. Read `hm` at 0                                     R2 → R3
       checkpoint   hi : i < s.length, he : s[i]? = s[i - d]?
  3. Three facts, each with `have`:
       hlen : the output so far, `s.take i`, has length `i`                                   R4
       hc   : (s.take i).getD (i - d) default = s[i]                        R5 → R6 → R7 with `he`
         checkpoint after R6   ⊢ s[i - d]?.getD default = s[i]
       hm'  : `hm` again, for position `i + 1` and `l` symbols           intro, `hm (t + 1)`, R11
  4. Run one round of `copyN`; the symbol it appends is the next one of `s`
                                                          R8, rw [hlen, hc]
     checkpoint   ⊢ copyN (List.take i s ++ [s[i]]) d l = List.take (i + (l + 1)) s
                                                                                R9 → R10 → R11
-/
-- MILESTONE (optional: change or delete)
theorem copyN_take {α : Type} [Inhabited α] (s : List α) (d l i : ℕ) (hd : 1 ≤ d) (hdi : d ≤ i)
    (hm : ∀ t < l, i + t < s.length ∧ s[i + t]? = s[i + t - d]?) :
    copyN (s.take i) d l = s.take (i + l) := by
  induction l generalizing i with
  | zero => rfl
  | succ l ih =>
    obtain ⟨hi, he⟩ := hm 0 (by omega)
    rw [Nat.add_zero] at hi he
    have hlen : (s.take i).length = i := by
      rw [List.length_take]
      omega
    -- WHY: `s[i]` needs `hi` in the context; `d ≤ i` and `1 ≤ d` put the read inside `s.take i`.
    have hc : (s.take i).getD (i - d) default = s[i] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega)]
      rw [← he, List.getElem?_eq_getElem hi, Option.getD_some]
    have hm' : ∀ t < l, i + 1 + t < s.length ∧ s[i + 1 + t]? = s[i + 1 + t - d]? := by
      intro t ht
      have h := hm (t + 1) (by omega)
      have e : i + (t + 1) = i + 1 + t := by omega
      rw [e] at h
      exact h
    rw [copyN, hlen, hc]
    rw [List.take_append_getElem]
    rw [ih (i + 1) (by omega) hm']
    have e : i + 1 + l = i + (l + 1) := by omega
    rw [e]

/- SKELETON · matchLen_sound   (milestone 2: every symbol that `matchLen` counts does match)
  1. Induction on the limit `L`, for every position `i`; then `intro t ht`                    R1
  2. zero: `matchLen` is 0, and no `t` is below 0                              R8 at `ht`, omega
  3. succ: run one round in `ht`, then one goal per branch of its `if`           R8 at `ht` → R12
       checkpoint, first goal    hc : i < s.length ∧ s[i]? = s[i - d]?,
                                 ht : t < matchLen s d (i + 1) L + 1
       checkpoint, second goal   ht : t < 0                                                omega
  4. First goal: is `t` the symbol at `i`, or a later one?                                   R13
       `t = 0`: this is `hc`                                                               exact
       `t + 1`: this is `ih` at position `i + 1`, with the sum written differently            R11
-/
-- MILESTONE (optional: change or delete)
theorem matchLen_sound {α : Type} [DecidableEq α] (s : List α) (d i L : ℕ) :
    ∀ t < matchLen s d i L, i + t < s.length ∧ s[i + t]? = s[i + t - d]? := by
  induction L generalizing i with
  | zero =>
    intro t ht
    rw [matchLen] at ht
    omega
  | succ L ih =>
    intro t ht
    rw [matchLen] at ht
    split_ifs at ht with hc
    · cases t with
      | zero => exact hc
      | succ t =>
        have h := ih (i + 1) t (by omega)
        have e : i + 1 + t = i + (t + 1) := by omega
        rw [e] at h
        exact h
    · omega

/- SKELETON · bestMatch_valid   (milestone 3: the best pair is the start value or a real match)
  1. Unfold `bestMatch`. The claim is about the result of a left fold: use it as the fold's
     invariant, a property of ANY pair `b`                                              R8 → R14
  2. The start value `(0, 0)` has the property                                               R17
  3. One more distance `d` keeps it. Bounds on `d` from the list it comes from                R15
       checkpoint   hd : 1 ≤ d ∧ d < 1 + min W i
     unfold `longer`, one goal per branch                                               R8 → R16
       the new pair wins: it is a real match, by definition                                   R17
       the old pair stays: nothing changed                                                  exact
-/
-- MILESTONE (optional: change or delete)
theorem bestMatch_valid {α : Type} [DecidableEq α] (s : List α) (W L i : ℕ) :
    (bestMatch s W L i).2 = 0 ∨ (1 ≤ (bestMatch s W L i).1 ∧ (bestMatch s W L i).1 ≤ i ∧
      (bestMatch s W L i).2 = matchLen s (bestMatch s W L i).1 i L) := by
  rw [bestMatch]
  -- WHY: the motive must be given: Lean cannot see one pair `b` behind `.1` and `.2`.
  apply List.foldlRecOn
    (motive := fun b : ℕ × ℕ => b.2 = 0 ∨ (1 ≤ b.1 ∧ b.1 ≤ i ∧ b.2 = matchLen s b.1 i L))
  · exact Or.inl rfl
  · intro b hb d hd
    rw [List.mem_range'_1] at hd
    rw [longer]
    split_ifs with h
    · exact Or.inr ⟨by omega, by omega, rfl⟩
    · exact hb

/- SKELETON · compressFrom_correct   (milestone 4: if `s.take i` is already decoded, the tokens from
                                      position `i` on complete it to `s`)
  1. Induction along the calls of `compressFrom`: one goal per branch                        R18
  2. case1, a `copy`. Collect the facts:
       milestone 2 at the best distance: the counted symbols match                          have
       milestone 3, split; the first half contradicts `2 ≤ (…).2`                     R19, omega
       in the first fact, write the length as `(bestMatch s W L i).2`                        R20
       the match ends inside `s`: read that fact at its last symbol                           R2
       the output `s.take i` has length `i`                                                   R4
     Run the token                             R21 → R8, rw [hlen] → R22 → R23
       checkpoint   ⊢ List.foldlM step (copyN (List.take i s) (bestMatch s W L i).1 (bestMatch s W L i).2)
                        (compressFrom s W L (i + (bestMatch s W L i).2)) = some s
     milestone 1, then `ih`                                                          R10, exact
  3. case2, a `lit`                                                            R21 → R8 → R23
       checkpoint   ⊢ List.foldlM step (List.take i s ++ [s[i]]) (compressFrom s W L (i + 1)) = some s
     the output is again a `take`, then `ih`                                          R9, exact
  4. case3, the end of `s`: no tokens are left, and `s.take i` is all of `s`       R24 → R25, rfl
-/
-- MILESTONE (optional: change or delete)
theorem compressFrom_correct {α : Type} [Inhabited α] [DecidableEq α] (s : List α) (W L i : ℕ)
    (hi : i ≤ s.length) : (compressFrom s W L i).foldlM step (s.take i) = some s := by
  fun_induction compressFrom s W L i with
  | case1 i h h2 ih =>
    have hm := matchLen_sound s (bestMatch s W L i).1 i L
    rcases bestMatch_valid s W L i with h0 | ⟨h1, hle, hl⟩
    · omega
    · rw [← hl] at hm
      -- WHY: the last symbol of the match lies inside `s`; `ih` needs that.
      have hend := (hm ((bestMatch s W L i).2 - 1) (by omega)).1
      have hlen : (s.take i).length = i := by
        rw [List.length_take]
        omega
      rw [List.foldlM_cons, Option.bind_eq_bind, step, hlen, if_pos ⟨h1, hle⟩, Option.bind_some]
      rw [copyN_take s _ _ i h1 hle hm]
      exact ih (by omega)
  | case2 i h h2 ih =>
    rw [List.foldlM_cons, Option.bind_eq_bind, step, Option.bind_some]
    rw [List.take_append_getElem]
    exact ih (by omega)
  | case3 i h =>
    rw [List.foldlM_nil, List.take_of_length_le (by omega)]
    rfl

/- SKELETON · roundtrip
  Replace the `sorry` after `-- END SPEC` by `by` and indented tactics.
  1. Optional, to see that this is milestone 4: unfold `decode` and `compress`                R8
       checkpoint   ⊢ List.foldlM step [] (compressFrom s W L 0) = some s
  2. This is milestone 4 at one position: `s.take 0` computes to `[]`                       exact
     (`exact` unfolds `decode` and `compress` itself, so it also works without step 1)
-/
-- BEGIN SPEC
theorem roundtrip {α : Type} [Inhabited α] [DecidableEq α] (W L : ℕ) (s : List α) :
    decode (compress W L s) = some s :=
-- END SPEC
  by
  rw [decode, compress]
  exact compressFrom_correct s W L 0 (Nat.zero_le _)

end H174

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. When the compressor is at position `i`, what has the decoder written so far? Say it with `List.take`,
    and prove it for every `i`, not only for the start. Whether the match is the longest plays no role:
    you only need that the pair the compressor emits is a real match.
H2. Milestones 1–4 in order. Milestones 1 and 2 are inductions on a length where the position moves:
    `generalizing i` (R1). Milestone 3 is a fold invariant (R14), where the claim itself is the invariant.
    Milestone 4 follows the recursion of `compressFrom` (R18): run one token (R21–R23), show that the
    output is a longer `take` (milestone 1, or R9), use `ih`. The theorem is milestone 4 at `i = 0`.
H3. Milestone 1, succ: `rw [copyN, hlen, hc, List.take_append_getElem, ih (i + 1) (by omega) hm']`, then R11.
    Milestone 3: `apply List.foldlRecOn (motive := fun b : ℕ × ℕ => b.2 = 0 ∨ (1 ≤ b.1 ∧ b.1 ≤ i ∧
    b.2 = matchLen s b.1 i L))`; the branch where the new pair wins is `Or.inr ⟨by omega, by omega, rfl⟩`.
    Milestone 4, case1: `rw [List.foldlM_cons, Option.bind_eq_bind, step, hlen, if_pos ⟨h1, hle⟩,
    Option.bind_some, copyN_take s _ _ i h1 hle hm]`, then `exact ih (by omega)`; the `omega` needs
    `(hm ((bestMatch s W L i).2 - 1) (by omega)).1`.
-/
