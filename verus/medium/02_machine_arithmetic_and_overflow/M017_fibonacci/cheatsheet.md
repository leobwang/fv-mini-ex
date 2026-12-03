# M017 · Fibonacci, iterative: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `while` loops with invariants and
`decreases`, `u64`, `spec fn`, `proof fn`, recursive spec fns with `decreases`. **New here:** a
lemma proved by induction (a `proof fn` that calls itself), calling a lemma from exec code in a
`proof { … }` block, and using a lemma's conclusion to discharge an overflow goal.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M017` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the end does not imply that clause | in a lemma: the recursive call that supplies the induction hypothesis (R1); in a loop: an invariant |
| possible arithmetic underflow/overflow | an exec `+ - *` may leave its type's range | a lemma call that bounds the result (R2), with the fact it needs restated in the invariant (W1) |
| precondition not satisfied (pointing at a call and at a `requires` line of the callee) | the caller does not know the callee's `requires` at these arguments | check the arguments' order, or establish the `requires` first |
| could not prove termination | a recursive call's `decreases` measure is not shown to shrink | call on a smaller argument, e.g. `(j - 1) as nat` instead of `j` |
| invariant not satisfied before loop | the invariant is false at the start | fix the start values, or handle a base case (`n == 0`) before the loop |
| assertion failed | the asserted fact is not known there | the step that would supply it |
| recursive function must have a decreases clause / loop must have a decreases clause | a compile-time check, before any verification | add `decreases j - i` to the lemma, `decreases n - i` to the loop |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |
| note: automatically chose triggers for this expression … low confidence | information about a `forall`, not an error; only the `verification results:: N verified, M errors` line counts | nothing |

In the trees Verus writes `n` as `old(n)` for a parameter, and an intermediate exec value as `tmp%`;
`clip(u64, e)` is `e` truncated to `u64`.

---

## Part 1 · `fib_iter`

Statement: return `fib(n)` as a `u64`, computed by a loop. The precondition promises only that the
**final** value `fib(n)` fits in `u64`; every intermediate sum `a + b` is an exec addition with its
own overflow goal, so you must show that it is at most `fib(n)`. That is the job of a monotonicity
lemma, `fib(i) <= fib(j)` for `i <= j`.

### A lemma by induction

**R1 · a `proof fn` that calls itself on a smaller argument** proves a fact by **induction**. The
recursive call changes the **context**: its `ensures` at the smaller arguments, the induction
hypothesis, become known. `decreases j - i` adds a **goal** to each recursive call: the measure
shrank and stays `>= 0`, so a call on the same arguments is rejected. The last step,
`tri(j - 1) <= tri(j)`, needs no help: the verifier unfolds a recursive spec fn one level by itself
(the same holds for `fib(j - 1) <= fib(j)`, since `fib(j)` unfolds to `fib(j - 1) + fib(j - 2)`).
Placeholders: `tri(n) = 0 + 1 + … + n`, `i j: nat` with `i <= j`.

| Experiment | Verifier |
|---|---|
| probe `assert(tri(i) <= tri((j - 1) as nat));` | ✗ unknown |
| probe `r1_mono(i, j);` | ✗ termination `r1_mono(i, j);` |
| off R1 `r1_mono(i, (j - 1) as nat);` | ✗ postcondition `tri(i) <= tri(j)` |
| probe `assert(tri((j - 1) as nat) <= tri(j));` | ✓ known |

The first probe sits before the recursive call: the induction hypothesis is not known yet. The last
sits after it, and would pass even without it: one unfolding of `tri(j)` is automatic.

### A lemma call that pays for an addition

**R2 · `proof { l(x, y); }` in an exec fn** changes the **context**. Exec code cannot call a
`proof fn` directly, so the call goes in a `proof` block. `l`'s `requires` at `(x, y)` become a goal
there, and its `ensures` at `(x, y)` are known after it. Here the call turns "the **last** value
fits" (the `requires`) into "**this** value fits", which the overflow goal of the exec `+` needs.
Pick the arguments so that the lemma's conclusion is about the value you are about to compute.
Placeholders: `t == tri(i)`, `i < n`, `tri(n) <= u64::MAX`.

| Experiment | Verifier |
|---|---|
| probe `assert(tri((i + 1) as nat) <= u64::MAX);` | ✗ unknown |
| off R2 `proof { r1_mono((i + 1) as nat, n as nat); }` | ✗ overflow `t + (i + 1)` |
| probe `proof { r1_mono(n as nat, (i + 1) as nat); }` | ✗ precondition `i <= j` |

The last probe swaps the arguments: the lemma's `requires i <= j` becomes `n <= i + 1`, which the
caller does not know.

### Worked combination

**W1 · R1 + R2 in a loop:** compute `tri(n)` with a running total `t`, where only `tri(n)` is
promised to fit. Invariants: `t` is the total so far, and the `requires` restated, because inside a
loop the function's `requires` are not known (loop isolation, see
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md)). In the body, before the `+`, a lemma
call bounds the **next** total by the last one. The loop stops at `i == n`, so it never computes a
value past `tri(n)`.

| Experiment | Verifier |
|---|---|
| off W1 `tri(n as nat) <= u64::MAX,` | ✗ overflow `t = t + (i + 1);` |
| off W1 `t == tri(i as nat),` | ✗ postcondition `t == tri(n as nat)` · ✗ overflow `t = t + (i + 1);` |
| off W1 `proof { r1_mono((i + 1) as nat, n as nat); }` | ✗ overflow `t = t + (i + 1);` |
| probe `let ahead: u64 = t + (i + 1) + (i + 2);` | ✗ overflow `let ahead: u64 = t + (i + 1) + (i + 2);` |

Without the restated bound, the lemma call still gives `tri(i + 1) <= tri(n)`, but nothing says
`tri(n)` fits. The last probe computes one step **ahead**, `tri(i + 2)`: on the last pass that is
`tri(n + 1)`, which may not fit.

The exercise uses the same pieces with two variables: `a` and `b` hold two consecutive values of
`fib`, the loop starts at `i = 1` (so `n == 0` is answered first), and the lemma call before
`a + b` bounds the value about to be computed.

## Traps

- **Computing one step ahead overflows.** A loop that keeps `fib(i + 1)` and computes `fib(i + 2)`
  in the body reaches `fib(n + 1)` on its last pass, which the precondition does not bound. Keep
  `(a, b) = (fib(i - 1), fib(i))` and stop at `i == n` (W1's probe shows the same overflow).
- **The `requires` is forgotten inside the loop.** Restate `fib(n as nat) <= u64::MAX` in the
  invariant, or the lemma's conclusion `fib(i + 1) <= fib(n)` bounds nothing (W1).
- **Call the lemma at the value you are about to compute**, `i + 1`, not at `i`: `fib(i) <= fib(n)`
  says nothing about `a + b`.
- **`n - 1` in spec code is an `int`.** A recursive call or spec fn argument of type `nat` needs
  `(n - 1) as nat`, as in `lemma(i, (j - 1) as nat)` and `fib((i - 1) as nat)`.
- **An invariant that mentions `i - 1` needs `1 <= i`.** Start at `i = 1` and return `0` for
  `n == 0` before the loop, or `1 <= i <= n` fails before the loop.
- **Recursive lemmas and `while` loops need `decreases`**, or Verus refuses the file before
  verifying it.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a fact for all `i <= j`, by induction | `proof fn l(i: nat, j: nat) requires i <= j ensures … decreases j - i { if i < j { l(i, (j - 1) as nat); } }` | R1 |
| one unfolding of a recursive spec fn | nothing: Verus does it by itself | R1 |
| call a lemma from exec code | `proof { l(x, y); }` | R2 |
| an exec `+` cannot overflow, given a bound on the final value | a lemma call that bounds this value by the final one, before the `+` | R2 |
| a `requires` fact inside the loop | restate it in the invariant | W1 |
| never compute past the last value | keep the current value, stop at `i == n` | W1 |
| nat subtraction in spec code | `(n - 1) as nat` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
