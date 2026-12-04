# E176 · Global thread id decodes to block and thread: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). **New here:** core Lean's natural-number division and
remainder lemmas (`Nat.add_mul_div_left`, `Nat.add_mul_mod_self_left`, `Nat.div_eq_of_lt`,
`Nat.mod_eq_of_lt`), `unfold`, and the CUDA index model used by the GPU-kernel topic (23): a thread is a
pair (block `b`, thread `t`) with `t < bd`, and its flat id is `t + bd * b`, thread index first. Mathlib's
`finProdFinEquiv`, which the topic's tiling problems use, numbers pairs the same way. No Mathlib here.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`. It says what changes (**goal**, **context**, or
**goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : Nat → Prop`). The step changes only the part inside `P (…)`,
  wherever it sits in a larger goal.
- Placeholders are written as Lean binders: `(x y z : Nat)` are any natural numbers, and a hypothesis such as
  `(hab : a < b)` is a fact the lemma needs.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `gid b t bd` | the global id `t + bd * b` of thread `t` in block `b`, with `bd` threads per block (CUDA `threadIdx.x + blockDim.x * blockIdx.x`) |
| `warpOf tid`, `laneOf tid` | `tid / 32` and `tid % 32`: the warp a thread is in, and its lane (position) inside that warp |
| `a / b` | division of natural numbers, rounded down: `7 / 2 = 3`. Lean sets `a / 0 = 0` |
| `a % b` | the remainder: `7 % 2 = 1`, and always `a = a % b + b * (a / b)`. Lean sets `a % 0 = a` |
| `ht : t < bd` | thread `t` exists in a block of `bd` threads; it also forces `0 < bd` (R2) |
| `x + y * z` | the shape R3 and R6 match: the multiple `y * z` second, with `y` (the divisor) on the left of `*` |
| `∀ (k : Nat), P (sq k)` | how the infoview prints the binder `∀ k, P (sq k)` |

---

## Part 1 · `block_of_gid`

Statement: if `t < bd` then `gid b t bd / bd = b`: dividing the global id by the block size gives back the
block index. After R1 the goal is `(t + bd * b) / bd = b`.

**R1 · `unfold gid`** changes the **goal**: every `gid … ` is replaced by its body, with the arguments put
in. `unfold warpOf laneOf` unfolds two names at once. Placeholders: `sq` defined by
`def sq (n : Nat) : Nat := n * n`, `(n : Nat)`.

| Before | After |
|---|---|
| `⊢ P (sq n)` | `⊢ P (n * n)` |

**R2 · `have hb : 0 < b := Nat.zero_lt_of_lt h`** changes the **context**. The lemma is
`Nat.zero_lt_of_lt : a < b → 0 < b`: anything strictly below `b` makes `b` positive. Placeholders:
`(a b : Nat) (h : a < b)`.

| Before | After |
|---|---|
| `⊢ P` | `hb : 0 < b ⊢ P` |

**R3 · `rw [Nat.add_mul_div_left x z hy]`** changes the **goal**. The lemma is
`Nat.add_mul_div_left (x z : Nat) {y : Nat} : 0 < y → (x + y * z) / y = x / y + z`: whole multiples of
the divisor come out of the quotient. Give it `x`, `z` and the proof `hy : 0 < y` (R2); `y` is found
from the goal. Placeholders: `(x y z : Nat) (hy : 0 < y)`.

| Before | After |
|---|---|
| `⊢ P ((x + y * z) / y)` | `⊢ P (x / y + z)` |

**R4 · `rw [Nat.div_eq_of_lt hab]`** changes the **goal**. The lemma is `Nat.div_eq_of_lt : a < b → a / b = 0`.
Placeholders: `(a b : Nat) (hab : a < b)`.

| Before | After |
|---|---|
| `⊢ P (a / b)` | `⊢ P 0` |

**R5 · `rw [Nat.zero_add]`** changes the **goal**. The lemma is `Nat.zero_add (n : Nat) : 0 + n = n`. After
rewriting, `rw` tries `rfl`, so a goal that becomes `b = b` is closed. Placeholders: `(n : Nat)`.

| Before | After |
|---|---|
| `⊢ P (0 + n)` | `⊢ P n` |

---

## Part 2 · `thread_of_gid`

Statement: if `t < bd` then `gid b t bd % bd = t`: the remainder gives back the thread index. After R1 the
goal is `(t + bd * b) % bd = t`.

**R6 · `rw [Nat.add_mul_mod_self_left]`** changes the **goal**. The lemma is
`Nat.add_mul_mod_self_left (x y z : Nat) : (x + y * z) % y = x % y`: adding a multiple of the divisor does
not change the remainder. It has no side condition, so no arguments are needed. Placeholders:
`(x y z : Nat)`.

| Before | After |
|---|---|
| `⊢ P ((x + y * z) % y)` | `⊢ P (x % y)` |

**R7 · `rw [Nat.mod_eq_of_lt hab]`** changes the **goal**. The lemma is `Nat.mod_eq_of_lt : a < b → a % b = a`.
Afterwards `rw` closes `t = t` by itself. Placeholders: `(a b : Nat) (hab : a < b)`.

| Before | After |
|---|---|
| `⊢ P (a % b)` | `⊢ P a` |

---

## Part 3 · `warp_lane_decode`

Statement: if `l < 32` then `warpOf (l + 32 * w) = w ∧ laneOf (l + 32 * w) = l`. This is Parts 1 and 2 with
32-thread warps in place of blocks: warp `w` in place of block `b`, lane `l` in place of thread `t`. Unfolded,
the goal reads `(l + 32 * w) / 32 = w ∧ (l + 32 * w) % 32 = l`, but you do not need to unfold it (R8).

**R8 · `exact ⟨h₁, h₂⟩`** **closes** a goal `A ∧ B`, given `h₁ : A` and `h₂ : B`. Each half may be a theorem
applied to concrete arguments, such as `block_of_gid w l 32 hl : gid w l 32 / 32 = w`, while the goal says
`warpOf (l + 32 * w) = w`. `exact` unfolds definitions on both sides while it compares (`warpOf` here, `gid`
there), so the two match. In the guide `hP 3 : P (sq 3)` proves `P (3 * 3)`, and `hQ 4 : Q (4 * 4)` proves
`Q (sq 4)`, the same way. Placeholders: `(P Q : Nat → Prop)`, `(hP : ∀ k, P (sq k)) (hQ : ∀ k, Q (k * k))`.

| Before | After |
|---|---|
| `⊢ P (3 * 3) ∧ Q (sq 4)` | no goals |

`rw` is stricter than `exact`: it looks for its pattern literally and does not unfold `gid` (Traps).

---

## Traps

- **`omega` cannot do Parts 1 and 2.** It handles `+`, `-`, `/` and `%` only with numerals as multipliers and
  divisors; `bd * b` is a product of two variables, so `omega` reports a "possible counterexample". With the
  literal 32 (Part 3) `omega` does work after `unfold`, but the point of Part 3 is to reuse Parts 1 and 2.
- **`simp [gid]` stops halfway.** It turns the remainder goal into `t % bd = t`, but leaves the quotient goal
  `(t + bd * b) / bd = b` untouched: it cannot prove `0 < bd` on its own. Use R2 and R3.
- **Order matters for `rw`.** `rw [Nat.div_eq_of_lt ht]` before R3 fails: `t / bd` does not appear in
  `(t + bd * b) / bd`. Split the quotient first.
- **The shape must match.** R3 and R6 need `x + y * z` with the divisor `y` on the left of `*`. The spec writes
  `t + bd * b` for this reason. A sum written `blockIdx * blockDim + threadIdx` would need
  `Nat.add_comm` and `Nat.mul_comm` first.
- **`rw` does not see through definitions.** Without `unfold gid` first, R3 and R6 fail with "Did not find an
  occurrence of the pattern": the goal says `gid b t bd`, not `t + bd * b`.
- **No `rfl` after the last `rw`.** `rw` already closes `b = b` and `t = t`, so a following `rfl` fails with
  "No goals to be solved".
- **Argument order of `gid`:** block, then thread, then block size. Part 3 uses `block_of_gid w l 32 hl`, not
  `block_of_gid l w 32 hl`.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| see the body of a definition | `unfold gid` / `unfold warpOf laneOf` | R1 |
| `0 < bd` from `t < bd` | `have h0 : 0 < bd := Nat.zero_lt_of_lt ht` | R2 |
| `(x + y * z) / y` → `x / y + z` | `rw [Nat.add_mul_div_left x z h0]` | R3 |
| `a / b` → `0` when `a < b` | `rw [Nat.div_eq_of_lt hab]` | R4 |
| `0 + n` → `n` | `rw [Nat.zero_add]` | R5 |
| `(x + y * z) % y` → `x % y` | `rw [Nat.add_mul_mod_self_left]` | R6 |
| `a % b` → `a` when `a < b` | `rw [Nat.mod_eq_of_lt hab]` | R7 |
| prove `A ∧ B` from two facts, or reuse a theorem at numbers (no `unfold` needed) | `exact ⟨thm₁ args, thm₂ args⟩` | R8 |
| the same facts with a numeral divisor | `omega` (after `unfold`) | Traps |
| see the state | infoview | |
