/- H162 | KV-cache and sliding-window decoding equal causal attention | 1-1.5 h | KV cache, sliding-window attention, refinement, state machine, induction, List.drop, List.drop_append, List.drop_drop, List.ofFn_succ_last, Finset.sum_Ico_eq_sum_range, omega, mathlib
GOAL
  Over ℝ (reals, never floats), for a head `A` and tokens `x`: `decode W T` runs T `step`s; step t appends
  token t's key/value pair `kv t` to the cache list, `evict`s all but the last W pairs, and attends over the
  rest (`attendCache`). Prove (a) the outputs are `windowed W 0, …, windowed W (T - 1)` (attention `attnOn`
  over the last W positions) and the cache holds `min T W` pairs; (b) if `T ≤ W` the outputs are
  `full 0, …, full (T - 1)` (causal attention over 0, …, t). W = 0 is allowed: both sides are then 0.

GUIDE
  Entries R1–R30: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

open Finset Matrix Real

namespace H162

-- BEGIN SPEC
structure Head (d : ℕ) where
  Wq : Matrix (Fin d) (Fin d) ℝ
  Wk : Matrix (Fin d) (Fin d) ℝ
  Wv : Matrix (Fin d) (Fin d) ℝ

def q {d : ℕ} (A : Head d) (x : ℕ → Fin d → ℝ) (t : ℕ) : Fin d → ℝ := A.Wq *ᵥ x t

def kv {d : ℕ} (A : Head d) (x : ℕ → Fin d → ℝ) (t : ℕ) : (Fin d → ℝ) × (Fin d → ℝ) :=
  (A.Wk *ᵥ x t, A.Wv *ᵥ x t)

noncomputable def attnOn {d : ℕ} (A : Head d) (x : ℕ → Fin d → ℝ) (s : Finset ℕ) (t : ℕ) :
    Fin d → ℝ :=
  (∑ j ∈ s, exp (q A x t ⬝ᵥ (kv A x j).1))⁻¹ • ∑ j ∈ s, exp (q A x t ⬝ᵥ (kv A x j).1) • (kv A x j).2

noncomputable def full {d : ℕ} (A : Head d) (x : ℕ → Fin d → ℝ) (t : ℕ) : Fin d → ℝ :=
  attnOn A x (range (t + 1)) t

noncomputable def windowed {d : ℕ} (A : Head d) (x : ℕ → Fin d → ℝ) (W t : ℕ) : Fin d → ℝ :=
  attnOn A x (Ico (t + 1 - W) (t + 1)) t

abbrev Cache (d : ℕ) : Type := List ((Fin d → ℝ) × (Fin d → ℝ))

noncomputable def attendCache {d : ℕ} (qv : Fin d → ℝ) (c : Cache d) : Fin d → ℝ :=
  (c.map fun e => exp (qv ⬝ᵥ e.1)).sum⁻¹ • (c.map fun e => exp (qv ⬝ᵥ e.1) • e.2).sum

def evict {d : ℕ} (W : ℕ) (c : Cache d) : Cache d := c.drop (c.length - W)

noncomputable def step {d : ℕ} (A : Head d) (x : ℕ → Fin d → ℝ) (W : ℕ) (c : Cache d) (t : ℕ) :
    Cache d × (Fin d → ℝ) :=
  let c' := evict W (c ++ [kv A x t])
  (c', attendCache (q A x t) c')

noncomputable def decode {d : ℕ} (A : Head d) (x : ℕ → Fin d → ℝ) (W : ℕ) :
    ℕ → Cache d × List (Fin d → ℝ)
  | 0 => ([], [])
  | T + 1 =>
    let (c, outs) := decode A x W T
    let (c', o) := step A x W c T
    (c', outs ++ [o])
-- END SPEC

/- SKELETON · list_sum_map_range   (milestone 1)
  `rfl` alone closes this for every n: `∑ j ∈ range n, F j` is by definition the sum of the list
  `List.range n` mapped by F (R2, W1). The induction below does not depend on how `Finset.sum` is built.
  1. Induct on n, one `·` block per case                                                  R1
  2. zero: both sides compute to 0; `rfl` closes it                                       R2
  3. succ: split the last value off the list sum, then ih, then split the last term
     off the `Finset` sum; `rw` closes the goal                                  R3, rw [ih], R4
-/
-- MILESTONE (optional: change or delete)
-- the list/Finset bridge: summing a mapped `List.range n` is the `Finset` sum over `range n`
theorem list_sum_map_range {M : Type} [AddCommMonoid M] (F : ℕ → M) (n : ℕ) :
    ((List.range n).map F).sum = ∑ j ∈ range n, F j := by
  induction n with | zero => ?_ | succ n ih => ?_
  · rfl
  · rw [List.sum_range_succ, ih, sum_range_succ]

/- SKELETON · list_sum_drop_range   (milestone 2; uses milestone 1)
  1. Move the `drop` inside the `map`: `rw [← List.map_drop]`                               R5
  2. `List.range n` → `range' 0 n`; drop k of it → `range' (0 + k * 1) (n - k)`;
     that → a map of `List.range (n - k)`                                          R6, R7, R8
  3. Merge the two maps, then milestone 1 makes the list sum a `Finset` sum        R9, milestone 1
  4. The goal's `Ico k n` sum → a sum over `range (n - k)`, shifted by k                    R10
  5. Tidy `(F ∘ fun x => 0 + k * 1 + x) j` under `∑`; `simp only` closes the goal            R11
-/
-- MILESTONE (optional: change or delete)
-- its windowed form: dropping the first k entries leaves the sum over `Ico k n`
theorem list_sum_drop_range {M : Type} [AddCommMonoid M] (F : ℕ → M) (k n : ℕ) :
    (((List.range n).map F).drop k).sum = ∑ j ∈ Ico k n, F j := by
  rw [← List.map_drop, List.range_eq_range', List.drop_range', List.range'_eq_map_range,
    List.map_map, list_sum_map_range, sum_Ico_eq_sum_range]
  simp only [Function.comp_apply, zero_add, mul_one]

/- SKELETON · cache_eq   (milestone 3)
  The cache after T steps is the key/value list of tokens 0, …, T - 1 with its first T - W
  entries dropped.
  1. Induct on T                                                                           R1
  2. zero: empty range, empty map, drop of `[]`, then `rfl`. Plain `rfl` fails at the start:
     `drop (0 - W)` cannot compute while W is a variable                               R14, rfl
  3. succ: the decoder's one-step equation for the cache, by `rfl`:                         R12
       hs : (decode A x W (T + 1)).1 = evict W ((decode A x W T).1 ++ [kv A x T])
  4. Rewrite with hs and ih, open evict, then push `map` and `drop` through the appended token
     until each side is a drop of the old list followed by a drop of the new entry
                                                                   rw [hs, ih], R13, R15–R18
  5. Compute every `length`                                                                R19
  6. Both sides are now `drop a L ++ drop b [kv A x T]` with different counts: split into the
     two count equations, and `omega` closes each (`<;>`)                             R20, R21
-/
-- MILESTONE (optional: change or delete)
-- the cache invariant: after T steps the cache holds the last `min T W` key/value pairs, in order
theorem cache_eq {d : ℕ} (A : Head d) (x : ℕ → Fin d → ℝ) (W T : ℕ) :
    (decode A x W T).1 = ((List.range T).map (kv A x)).drop (T - W) := by
  induction T with | zero => ?_ | succ T ih => ?_
  · -- WHY: `drop (0 - W) []` does not compute while W is a variable, so empty the list first
    rw [List.range_zero, List.map_nil, List.drop_nil]
    rfl
  · -- WHY: the pattern `let (c, outs) := …` unfolds by definition, so the step equation is `rfl`
    have hs : (decode A x W (T + 1)).1 = evict W ((decode A x W T).1 ++ [kv A x T]) := rfl
    rw [hs, ih, evict, List.range_succ, List.map_append, List.drop_append, List.drop_drop,
      List.drop_append]
    simp only [List.length_append, List.length_drop, List.length_map, List.length_range,
      List.length_singleton]
    congr 2 <;> omega

/- SKELETON · output_eq   (milestone 4; uses milestone 2)
  1. Open attendCache, windowed and attnOn                                                R22
  2. In each of the two list sums, move the `map` past the `drop` (one `rw` each),
     then merge the two maps (one `rw` each)                                    R5, R5, R9, R9
  3. Milestone 2, once per sum                                                 milestone 2 (×2)
  4. The sides now differ only by `∘` inside the sums: `rfl` closes the goal               R23
-/
-- MILESTONE (optional: change or delete)
-- one step's output: attending over the cache list is attending over the window `Ico (t+1-W) (t+1)`
theorem output_eq {d : ℕ} (A : Head d) (x : ℕ → Fin d → ℝ) (W t : ℕ) :
    attendCache (q A x t) (((List.range (t + 1)).map (kv A x)).drop (t + 1 - W)) =
      windowed A x W t := by
  unfold attendCache windowed attnOn
  rw [List.map_drop, List.map_drop, List.map_map, List.map_map, list_sum_drop_range,
    list_sum_drop_range]
  rfl

/- SKELETON · decode_eq_windowed
  Prove milestones 3 and 4 first.
  1. Induct on T                                                                           R1
  2. zero: both halves hold by computation: `exact ⟨rfl, rfl⟩`                              R24
  3. succ: `constructor`
     outputs: the one-step equation for the output list, by `rfl`:                          R12
       hs : (decode A x W (T + 1)).2 =
              (decode A x W T).2 ++ [attendCache (q A x T) (decode A x W (T + 1)).1]
     `rw` with hs and ih.1, milestone 3 (the cache at T + 1), milestone 4 (its output),
     then split the last output off the right side          rw [hs, ih.1], milestones 3, 4, R25
     the Fin casts `↑i.castSucc`, `↑(Fin.last T)`: `simp only` closes the goal              R26
     cache length: milestone 3, compute the lengths; `omega` closes it (it knows `min`)  R19, R21
-/
-- BEGIN SPEC
theorem decode_eq_windowed {d : ℕ} (A : Head d) (x : ℕ → Fin d → ℝ) (W T : ℕ) :
    (decode A x W T).2 = List.ofFn (fun t : Fin T => windowed A x W t) ∧
      (decode A x W T).1.length = min T W :=
-- END SPEC
  by
    induction T with | zero => ?_ | succ T ih => ?_
    · exact ⟨rfl, rfl⟩
    · constructor
      · have hs : (decode A x W (T + 1)).2 =
            (decode A x W T).2 ++ [attendCache (q A x T) (decode A x W (T + 1)).1] := rfl
        rw [hs, ih.1, cache_eq, output_eq, List.ofFn_succ_last]
        simp only [Fin.val_castSucc, Fin.val_last]
      · rw [cache_eq]
        simp only [List.length_drop, List.length_map, List.length_range]
        omega

/- SKELETON · decode_eq_full
  Use the theorems above.
  1. Rewrite the outputs with the first half of `decode_eq_windowed`                       R27
  2. Both sides are `List.ofFn`: compare the functions, index by index: `congr 1`, `funext t`  R28
  3. Open windowed and full                                                               R22
  4. t < T ≤ W, so the window starts at `t + 1 - W = 0` (`omega` reads `↑t < T` off t's type);
     then `Ico 0 (t + 1)` is `range (t + 1)`, and that `rw` closes the goal              R29, R30
-/
-- BEGIN SPEC
theorem decode_eq_full {d : ℕ} (A : Head d) (x : ℕ → Fin d → ℝ) (W T : ℕ) (h : T ≤ W) :
    (decode A x W T).2 = List.ofFn (fun t : Fin T => full A x t) :=
-- END SPEC
  by
    rw [(decode_eq_windowed A x W T).1]
    congr 1
    funext t
    unfold windowed full
    rw [show (t : ℕ) + 1 - W = 0 by omega, ← range_eq_Ico]

end H162

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. This is a refinement proof: the decoder's state stands for an abstract value. After T steps the cache
    is the key/value list of tokens 0, …, T - 1 with its first `T - W` entries dropped, and attending over
    such a list is attending over the window `Ico (t + 1 - W) (t + 1)`. The only bridge between lists and
    `Finset` sums you need is "summing a mapped `List.range n` is `∑ j ∈ range n`". Part (b) is part (a)
    once you see that a window of size `W ≥ t + 1` reaches back to position 0.
H2. (R1–R4, R5–R11 for the bridges; R12–R21 for the cache; R22–R23 for one output; R24–R26 for (a);
    R27–R30 for (b).) Milestone 1 by `induction n` with `List.sum_range_succ` and `Finset.sum_range_succ`
    (or `rfl`). Milestone 2: `rw [← List.map_drop]`, write `(List.range n).drop k` as a map of
    `List.range (n - k)` (`List.range_eq_range'`, `List.drop_range'`, `List.range'_eq_map_range`),
    `List.map_map`, milestone 1, `Finset.sum_Ico_eq_sum_range`. Milestone 3 by `induction T`: each step equation of `decode` is `rfl`;
    after `List.range_succ`, `List.map_append`, `List.drop_append`, `List.drop_drop` only ℕ arithmetic on
    the drop counts remains. Part (a) by `induction T`, with `List.ofFn_succ_last` for the new output.
H3. Milestone 1 step: `rw [List.sum_range_succ, ih, sum_range_succ]`. Milestone 2 first turns
    `(List.range n).drop k` into `(List.range (n - k)).map (fun j => k + j)` (W2). Milestone 3 step:
    `have hs : (decode A x W (T + 1)).1 = evict W ((decode A x W T).1 ++ [kv A x T]) := rfl`; once the
    rewrites leave only drop counts, `congr 2 <;> omega`. Milestone 4: `List.map_drop` and `List.map_map`
    forward, once per sum, then milestone 2 twice. Part (a) step: `rw [hs, ih.1, cache_eq, output_eq,
    List.ofFn_succ_last]` with `hs : (decode A x W (T + 1)).2 =
    (decode A x W T).2 ++ [attendCache (q A x T) (decode A x W (T + 1)).1]`. Part (b): the key fact is
    `(t : ℕ) + 1 - W = 0` (by `omega`), then `← range_eq_Ico`.
-/
