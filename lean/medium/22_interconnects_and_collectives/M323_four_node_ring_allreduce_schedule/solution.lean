/- M323 | Design the 4-node ring all-reduce schedule | 10-15 min | ring all-reduce, schedule design, Fin.ofNat, fin_cases, simp +decide, #eval, mathlib
GOAL
  Four nodes form the directed ring 0 → 1 → 2 → 3 → 0; node `j` receives from `pred j = j + 3`.
  Node `j` holds chunk `c` of its vector as `x j c : ℤ`. Design `rsSched s i` and `agSched s i`, the
  chunk node `i` sends at step `s` of reduce-scatter and of all-gather, so that after the 6 frozen
  steps every node holds every chunk summed over all nodes: `final x i c = ∑ j, x j c`.

GUIDE
  Entries R1–R7: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M323

/- MODEL: NCCL's ring all-reduce, reduced to this subset.
  · Nodes and chunks are both `Fin 4`. The data is `x : Fin 4 → Fin 4 → ℤ`, read (node, chunk).
  · Links are the directed ring `pred j → j`, reliable and synchronous. At every step every node sends
    exactly one chunk to its successor, and every step takes one time unit. No crashes, no losses.
  · Reduce-scatter, steps 0, 1, 2 (`rsStep`): the receiver ADDS the incoming chunk to its own copy.
  · All-gather, steps 0, 1, 2 (`agStep`): the receiver OVERWRITES its copy with the incoming chunk.
  · That is 2·(4 − 1) = 6 steps, as in NCCL. The only freedom is WHICH chunk each node sends when.
-/

-- BEGIN SPEC
def pred (j : Fin 4) : Fin 4 := j + 3
-- END SPEC

/- SKELETON · rsSched (definition body)
  1. Step 0: every node sends a different chunk, so the four links carry four different
     partial sums.
  2. Step s + 1: a node forwards the chunk it has just added to, the one its upstream
     neighbour sent it at step s. Write this rule as an equation between `rsSched (s + 1)`
     and `rsSched s` before you look for a closed form.
  3. Both rules fit in one line of `Fin 4` arithmetic in `i` and the step number, which
     must first become a `Fin 4`:                                                      R1, R2
-/
-- BEGIN SPEC
def rsSched (s : ℕ) (i : Fin 4) : Fin 4 :=
-- END SPEC
  -- WHY: `i - s` does not elaborate: there is no coercion ℕ → Fin 4. `Fin.ofNat 4 s` is `s % 4`.
  i - Fin.ofNat 4 s

/- SKELETON · agSched (definition body)
  1. Step 0: every node sends the chunk it completed in reduce-scatter step 2. Node `i`
     completed `rsSched 2 (pred i)`: work out what that is for your `rsSched`.
  2. Step s + 1: a node forwards the chunk it has just received, as in reduce-scatter.
  3. Again one line of `Fin 4` arithmetic:                                             R1, R2
-/
-- BEGIN SPEC
def agSched (s : ℕ) (i : Fin 4) : Fin 4 :=
-- END SPEC
  -- node `i` completed chunk `rsSched 2 (pred i) = i + 1` in reduce-scatter
  i + 1 - Fin.ofNat 4 s

-- BEGIN SPEC
def rsStep (s : ℕ) (b : Fin 4 → Fin 4 → ℤ) (j c : Fin 4) : ℤ :=
  if c = rsSched s (pred j) then b j c + b (pred j) c else b j c

def agStep (s : ℕ) (b : Fin 4 → Fin 4 → ℤ) (j c : Fin 4) : ℤ :=
  if c = agSched s (pred j) then b (pred j) c else b j c

def final : (Fin 4 → Fin 4 → ℤ) → Fin 4 → Fin 4 → ℤ :=
  agStep 2 ∘ agStep 1 ∘ agStep 0 ∘ rsStep 2 ∘ rsStep 1 ∘ rsStep 0
-- END SPEC

/- SKELETON · final_eq_sum
  1. Test the design before proving it: `#eval` the 4 × 4 table of `final` on the input
     `x j c = 10 ^ j`. Digit `j` of an entry counts how often node `j`'s data arrived,
     so a correct schedule prints 1111 everywhere:                                     R3
  2. One goal per node `i` and chunk `c`, 16 in all:                                   R4
  3. In every goal, one `simp +decide` with the names to unfold (`final`, the two
     steps, `pred`) and the sum lemma. It applies R5, decides every `if` guard and
     expands the sum. Your schedules need not be in the list: `+decide` evaluates the
     guards that mention them:                                                         R5, R6, R7
  4. Each goal is now chunk `c` of the four nodes, in another order or grouping:       ring
-/
-- BEGIN SPEC
theorem final_eq_sum (x : Fin 4 → Fin 4 → ℤ) (i c : Fin 4) : final x i c = ∑ j, x j c :=
-- END SPEC
  by
    -- WHY: `+decide`: plain `simp` leaves guards such as `0 = 2 - ↑1` undecided.
    fin_cases i <;> fin_cases c <;>
      simp +decide [final, rsStep, agStep, pred, Fin.sum_univ_four] <;> ring

end M323

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Follow one chunk around the ring. In reduce-scatter it must visit all four nodes and pick up
    one addend per hop, and a node can only pass on a partial sum it holds. Check each candidate
    with the `#eval` table (R3) before you try to prove anything.
H2. Pipelining: what a node receives at step s it forwards at step s + 1, in both phases, and
    all-gather starts from the chunk each node completed. So both schedules have the form
    `i + k - (step as a Fin 4)` (R1). The proof needs `simp +decide`: plain `simp` leaves guards
    such as `0 = 2 - ↑1` (R6).
H3. `rsSched s i := i - Fin.ofNat 4 s`. `agSched` has the same shape, shifted to start from the
    chunk node `i` completed, `rsSched 2 (pred i)`: work that out with R2. Proof:
    `fin_cases i <;> fin_cases c <;> simp +decide [final, rsStep, agStep, pred, Fin.sum_univ_four]`,
    then `ring` on what is left.
-/
