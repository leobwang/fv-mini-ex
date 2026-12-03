# E009 · Unfold pow2 by hand: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `spec fn` with `decreases`, `proof fn` with `requires`/`ensures`.
**New here:** `assert` as a stepping stone, and fuel 1: a recursive spec fn unfolds only one level
per call that appears in the function's code (an `assert`, a `let`, the `ensures`).

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E009` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under the `ensures` clause) | the unfoldings available did not reach a value for every call the `ensures` needs | an `assert` that states the value one level below (R1), or the missing link of the chain (R2) |
| assertion failed | the asserted fact is not known there: its one unfolding meets a call whose value is not known yet | the link of the chain just below it (R2) |

---

## Part 1 · `pow2_4`

Statement: `pow2(4) == 16`, where `pow2(n)` is `2^n`, defined by `pow2(0) == 1` and
`pow2(n) == 2 * pow2(n - 1)` for `n ≥ 1`.

### One level per call

**R1 · `assert(F);`** changes the **goal**, then the **context**: `F` must be proved at that line,
and from then on `F` is known. With a recursive spec fn it is also how a call gets unfolded. Every
call `f(c)` that appears in the function's code (an `assert`, a `let`, the `ensures`) is unfolded
**one** level ("fuel 1"), and the calls that this unfolding produces stay closed. The `ensures`
mentions `tri(1)`, which unfolds to `1 + tri(0)`, but that `tri(0)` is not unfolded, so
`tri(1) == 1` is out of reach until `tri(0)` itself appears in the code. Placeholders: `tri(n)`,
the triangular numbers `0, 1, 3, 6, …` (`tri(n) == n + tri(n - 1)`, one recursive call).

| Experiment | Verifier |
|---|---|
| probe `assert(tri(2) == 2 + tri(1));` | ✓ known |
| probe `assert(tri(2) == 3);` | ✗ unknown |
| off R1 `assert(tri(0) == 0);` | ✗ postcondition `tri(1) == 1,` |

### The chain

**R2 · a chain of asserts, from the base up,** changes the **context** one level at a time. Each
`assert` unfolds the call it mentions (R1), needs the value stated on the line above it, and adds
the next value. Remove a link and the `assert` after it fails: its unfolding meets a call whose value is not
known. Placeholders: `tri`.

| Experiment | Verifier |
|---|---|
| probe `assert(tri(3) == 6);` | ✗ unknown |
| off R2 `assert(tri(0) == 0);` | ✗ assertion `assert(tri(1) == 1);` |
| off R2 `assert(tri(1) == 1);` | ✗ assertion `assert(tri(2) == 3);` |
| off R2 `assert(tri(2) == 3);` | ✗ postcondition `tri(3) == 6,` |

### Worked combinations

**W1 · R2 with two recursive calls:** `lucas(k)` unfolds to `lucas(k - 1) + lucas(k - 2)`, so each
`assert` in the chain needs the values of the two lines above it, and the chain starts with two base
values. Placeholders: `lucas(n)`, the Lucas numbers `2, 1, 3, 4, 7, 11, …` (each the sum of the
previous two).

| Experiment | Verifier |
|---|---|
| off W1 `assert(lucas(0) == 2);` | ✗ assertion `assert(lucas(2) == 3);` |
| off W1 `assert(lucas(1) == 1);` | ✗ assertion `assert(lucas(2) == 3);` |
| off W1 `assert(lucas(2) == 3);` | ✗ assertion `assert(lucas(3) == 4);` |
| off W1 `assert(lucas(3) == 4);` | ✗ postcondition `lucas(4) == 7,` |

**W2 · R1 on a symbolic argument:** with `n` unknown there is no base value to start from, and none
is needed. The `ensures` mentions `tri(n + 2)` and `tri(n)`; one `assert` that mentions `tri(n + 1)`
unfolds the level in between, and the rest is arithmetic.

| Experiment | Verifier |
|---|---|
| off W2 `assert(tri(n + 1) == n + 1 + tri(n));` | ✗ postcondition `tri(n + 2) == tri(n) + 2 * n + 3,` |

The exercise is R2 on `pow2`: one recursive call like `tri`, a concrete value like `tri(3)`.

## Traps

- **The default fuel is 1.** A call that appears in the function's code (an `assert`, a `let`, the
  `ensures`) unfolds one level; the calls inside the result stay closed. That is why
  `pow2(4) == 16` fails with an empty body (R1). It is the mention that unfolds, goal or not: in
  `guide.rs`, `let z = tri(0);` in place of the R1 step also proves `tri(1) == 1`.
- **A trivially true assert does not unfold anything.** `assert(pow2(k) == pow2(k));` is simplified
  away before it reaches the solver: with one such line for each `k` from 0 to 3 the `ensures`
  still fails (postcondition not satisfied). State the value: `assert(pow2(k) == …);`.
- **Start at the base.** An assert about `pow2(2)` before `pow2(1)` and `pow2(0)` are known fails for
  the same reason the `ensures` does (R2).
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **`reveal_with_fuel` and `by (compute)` are banned here**: either would do the unfolding for you.
  E077 (*Fuel*) introduces `reveal_with_fuel`.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| prove a fact here and use it below | `assert(F);` | R1 |
| unfold a call `f(c)` once | mention `f(c)` in the function's code (an `assert`, a `let`) | R1 |
| the value of `f(k)` for a concrete `k` | a chain `assert(f(0) == …); assert(f(1) == …); …` up to `f(k - 1)` | R2 |
| a function with two recursive calls | a chain that starts with both base values | W1 |
| a symbolic `f(n + 2)` in terms of `f(n)` | one `assert` that mentions `f(n + 1)` | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
