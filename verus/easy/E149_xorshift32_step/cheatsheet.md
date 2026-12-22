# E149 · xorshift32: exec step equals the spec: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn`, `spec fn` and `proof fn` with `requires`/`ensures`, `u32`, `nat`,
a recursive `spec fn`, a lemma that calls itself, and E029/E107's `assert(F) by (bit_vector);` (the
bit-vector solver proves facts about `&`, `|`, `^`, `!`, `<<`, `>>`). **New here:** a pseudo-random
generator as a spec function of its seed, matched by exec code bit for bit, and a fact about one
step carried over to every step. This topic draws all its randomness this way.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E149` checks that.
To try a variant of the exercise, edit a copy and run `tools/check-file <copy>`.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied on `r == xs(x)` | the exec expression is not the one in the spec: a wrong shift, order or operand | compare it with `xs` line by line (R1) |
| postcondition not satisfied in a lemma | the last step to the `ensures` is missing | the bit-vector assert (R2), or the one-step lemma after the recursive call (W1) |
| assertion failed | a plain `assert` about `^` or shifts went to the ordinary solver, which does not know what they compute | add `by (bit_vector)` (R2) |
| bitvector assertion not satisfied | the bit-vector solver found the fact false for some value, often because it was not told a `requires` of the lemma | add `requires A` after `by (bit_vector)` (R2) |
| precondition not satisfied at a lemma call | the lemma's `requires` is not known for that argument | the recursive call goes first (W1) |
| could not prove termination | the recursive call is also reached with `k == 0`, where nothing is smaller | put it under `if k > 0` (R3) |

In the note under an error (`diagnostics via expansion`), `old(x)` is the parameter `x` as it was
passed in, and `x != 0` is written `!(x == 0)`.

---

## Part 1 · `next`

Statement: `xs(x)` is one step of Marsaglia's xorshift32 generator with shifts 13, 17, 5. `^` is
bitwise XOR, and `<<`, `>>` shift the 32 bits: bits pushed out are dropped, and zeros come in.
Implement `next` so that it returns exactly `xs(x)`. The new state is also the number drawn. With
`stream(seed, k)`, the state after `k` steps from `seed`, the `k`-th draw of a run is a function of
the seed alone. That is what makes a simulation replayable: the same seed and the same inputs give
the same run.

### The same operators in exec and spec

**R1 · exec `^`, `<<`, `>>`** change the **context**: on machine integers they mean the same as in
spec code, so after `s = s ^ (s >> 1)` the verifier knows `s == gray(x)`, by matching the two
expressions. It does not know which number that is: outside `by (bit_vector)` it never computes
`^` or a shift. Placeholders: `x: u32`, `gray(x) = x ^ (x >> 1)` (the Gray code of `x`), the result
`s`.

| Experiment | Verifier |
|---|---|
| off R1 `s = s ^ (s >> 1);` | ✗ postcondition `s == gray(x)` |
| probe `assert(gray(4) == 6);` | ✗ unknown |
| probe `assert(gray(4) == 6) by (bit_vector);` | ✓ known |

## Part 2 · `nonzero_stays_nonzero`

Statement: a nonzero state steps to a nonzero state. This matters because `xs(0) == 0`: a generator
that ever reached 0 would return 0 forever.

### A bit fact with a hypothesis

**R2 · `assert(F) by (bit_vector) requires A;`** changes the **context**: afterwards `F` is known.
The bit-vector solver unfolds a non-recursive spec fn such as `gray` by itself, `let`s included, and
checks every `x` at once. It sees nothing but `F` and `A`, so a `requires` of the lemma that it
needs is repeated as `A`. Placeholders: `x: u32` with its top bit set, that is,
`x >= 0x8000_0000` (2^31).

| Experiment | Verifier |
|---|---|
| probe `assert(gray(x) >= 0x8000_0000);` | ✗ unknown |
| probe `assert(gray(x) >= 0x8000_0000) by (bit_vector);` | ✗ unknown |
| off R2 `assert(gray(x) >= 0x8000_0000) by (bit_vector) requires x >= 0x8000_0000;` | ✗ postcondition `gray(x) >= 0x8000_0000` |

The second probe fails with "bitvector assertion not satisfied": without `requires` the claim is
about every `u32`, and it is false for `x == 0`.

## Part 3 · `stream_never_zero`

Statement: if the seed is not 0, then `stream(seed, k)` is not 0 for any `k`. `stream` is recursive
in `k`: `stream(seed, k)` is `xs` of `stream(seed, k - 1)`.

### Induction on the number of steps

**R3 · the lemma calls itself for `k - 1`** and so changes the **context**: its `ensures` is known
for `k - 1` (the induction hypothesis). The verifier unfolds `halve(x, k)` one step by itself, down
to `halve(x, k - 1)`, and stops there: what holds for `k - 1` has to come from the call. `if k > 0`
keeps `k - 1` a `nat` and `decreases k` true. Placeholders: `x k: nat`, `halve(x, k)` = `x` halved
`k` times.

| Experiment | Verifier |
|---|---|
| probe `assert(halve(x, k) == halve(x, (k - 1) as nat) / 2);` | ✓ known |
| probe `assert(halve(x, (k - 1) as nat) <= x);` | ✗ unknown |
| off R3 `r3_halve(x, (k - 1) as nat);` | ✗ postcondition `halve(x, k) <= x` |

### Worked combinations

**W1 · R2 + R3:** the top bit survives any number of Gray steps. The recursive call gives the fact
for the state before the last step, and R2's lemma carries it over that step. The order matters: the
recursive call supplies the `requires` of the second call.

| Experiment | Verifier |
|---|---|
| off W1 `w1_top_bit_iter(x, (k - 1) as nat);` | ✗ precondition `r2_top_bit(gray_iter(x, (k - 1) as nat));` |
| probe `assert(gray_iter(x, k) >= 0x8000_0000);` | ✗ unknown |
| off W1 `r2_top_bit(gray_iter(x, (k - 1) as nat));` | ✗ postcondition `gray_iter(x, k) >= 0x8000_0000` |

## Traps

- **Each xor-shift uses the result of the one before.** `a ^ (x >> 17)` instead of `a ^ (a >> 17)`
  is a different generator, and the only sign is a failed postcondition.
- **`^` is XOR, not a power**, in exec and in spec code.
- **`by (bit_vector)` does not see the lemma's `requires`** (R2). Repeat what it needs.
- **`by (bit_vector)` cannot take `stream`.** It unfolds spec fns before solving, and a recursive one
  with a variable `k` never ends: "assert_by_compute exceeded maximum recursion depth". Prove the
  fact for one step, then use induction (W1).
- **`k - 1` is an `int`**, also for `k: nat`. Write `(k - 1) as nat` for a `nat` parameter.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| exec code equal to a bit-level spec fn | the same operators in the same order; no proof | R1 |
| the value of a bit expression | `assert(gray(4) == 6) by (bit_vector);` | R1 |
| a bit fact under a hypothesis | `assert(F) by (bit_vector) requires A;` | R2 |
| a fact about `k` steps | `if k > 0 { lemma(x, (k - 1) as nat); … }` with `decreases k` | R3 |
| carry a one-step fact over the last step | the recursive call, then `step_lemma(state at k - 1);` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
