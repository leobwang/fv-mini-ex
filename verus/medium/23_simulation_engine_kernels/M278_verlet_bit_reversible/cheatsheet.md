# M278 · Bit-reversible Verlet integration: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there (**Wn**: **wn_…**).
Toggle its step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `for` loops with invariants, `u32`,
`spec fn`, `proof fn`, `int` and `nat` in spec code. **New here:** wrapping arithmetic in specs; a
function as a parameter (`spec_fn`); a recursion that peels off its first step, and a lemma about its last
step; two-call inductions; calling a lemma from a loop body; an `exists` witness.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M278` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| possible arithmetic underflow/overflow | an exec `+` or `-` may leave the `u32` range | use the wrapping operation: here the wraparound is part of the model (R1) |
| postcondition not satisfied | what the verifier knows at the end does not imply that `ensures` clause | in a lemma: unfold the base case (R3), or call the induction hypothesis at other arguments (R4) |
| invariant not satisfied at end of loop body | invariant + body do not give the invariant for `i + 1` | a lemma call in the body (R6), or the wrong update order (R5) |
| could not prove termination | at a recursive call the `decreases` measure is not known to be smaller | guard the call with `if k > 0`, and pass `(k - 1) as nat` (R4) |
| assertion failed | the asserted fact is not known there, or it is false | compute both sides by hand (R7) |
| mismatched types … expected `FnSpec<…>`, found fn item | a `spec fn` was passed by its bare name | write a closure, `\|x: u32\| spring(x)` (R6) |
| cannot call function … with mode spec | exec code calls a `spec fn` | call the exec twin: `force`, not `spring` |

In the trees Verus writes the parameter `k` as `old(k)`, `(k - 1) as nat` as `clip(nat, …)`, and a pair
it has just computed as `tmp%%`, with halves `.0` and `.1`.

---

## Part 1 · `simulate`

Statement: `run(f, prev, cur, k)` is the pair of the last two positions after `k` steps, where a step
turns `(prev, cur)` into `(cur, vstep(f, prev, cur))`. `simulate(p, c, n)` computes the pair after `n`
steps for the force `spring`. `run` does the first step, then the other `k - 1`; a loop adds its steps at
the end. A lemma of your own closes that gap.

The guide's object is a sum: `tally(f, lo, k)` is `f(lo) + f(lo + 1) + …` with `k` terms. Its recursion
also peels off the first item.

### Wrapping arithmetic

**R1 · `x.wrapping_add(d)`, `x.wrapping_sub(d)`** change the **goal list**: unlike exec `+` and `-`, they
add no overflow goal. The result is the sum or difference modulo `2^32`, and the same call may stand in
spec code. The verifier knows this arithmetic: adding and subtracting the same `d` cancels, in any
order. It is not ordinary addition, though: the result can be smaller than `x`. Placeholders: `x d: u32`,
`y` is `x.wrapping_add(d)`.

| Experiment | Verifier |
|---|---|
| probe `let bad = x + d;` | ✗ overflow `let bad = x + d;` · ✘ `x + d < 4294967296` |
| probe `assert(y >= x);` | ✗ unknown |
| probe `assert(y.wrapping_sub(x) == d);` | ✓ known |

### An arbitrary function

**R2 · a parameter `f: spec_fn(int) -> int`** adds nothing to the **context** about the values of `f`, so
what you prove holds for every `f`. One thing is known: equal arguments give equal results, so two calls
at the same argument cancel. Placeholders: `a b: int`.

| Experiment | Verifier |
|---|---|
| off R2 `a == b,` | ✗ postcondition `f(a) - f(b) == 0` |
| probe `assert(f(a) >= 0);` | ✗ unknown |

### Unfolding the last level

**R3 · an assert with the value of an inner call** changes the **context**. Each call of a recursive spec
fn that the text mentions is unfolded one level, and no further. So `tally(f, lo, 1)` becomes
`f(lo) + tally(f, lo + 1, 0)`, and the inner call stays closed. Asserting its value mentions it, so it
is unfolded as well. Placeholders: `f`, `lo: int`.

| Experiment | Verifier |
|---|---|
| probe `assert(tally(f, lo, 1) == f(lo) + tally(f, lo + 1, 0));` | ✓ known |
| off R3 `assert(tally(f, lo + 1, 0) == 0);` | ✗ postcondition `tally(f, lo, 1) == f(lo)` |

`reveal_with_fuel(tally, 2);` does the same: it allows two levels.

### Induction

**R4 · a `proof fn` that calls itself** is a proof by induction. The call adds the function's own
`ensures`, at the arguments of the call, to the **context** (the induction hypothesis), and `decreases k`
adds the **goal** that `k` gets smaller. Choose the arguments by unfolding the spec fn: `tally(f, lo, k)`
contains `tally(f, lo + 1, k - 1)`, so the hypothesis is needed at `lo + 1`. At `lo` it does not help.
Placeholders: `f` with all values at most 9, `lo: int`, `k: nat`.

| Experiment | Verifier |
|---|---|
| probe `r4_bound(f, lo + 1, k);` | ✗ termination `r4_bound(f, lo + 1, k);` |
| off R4 `r4_bound(f, lo + 1, (k - 1) as nat);` | ✗ postcondition `tally(f, lo, k) <= 9 * k` |

### A pair of variables in a loop

**R5 · `invariant (a, b) == fib(i as nat)`** changes the **goal list**: one clause describes both
variables. `fib(k)` is the pair of the Fibonacci numbers `k` and `k + 1`, modulo `2^32`. Compute the new
value into a third variable before you overwrite `a`. `fib` peels off its **last** step, which is the
step that a pass adds, so the verifier needs no lemma here. In spec code, `({ let (x, y) = t; F })` names
the halves of a pair `t` for the formula `F`. Placeholders: `n: u32`, `a b: u32`.

| Experiment | Verifier |
|---|---|
| off R5 `(a, b) == fib(i as nat),` | ✗ postcondition `r == fib(n as nat)` · ✘ `r.0 =~= fib(old(n)).0` · ✘ `r.1 =~= fib(old(n)).1` |
| probe `assert({ let (x, y) = fib(i as nat); y == b });` | ✓ known |
| probe `assert((a, b) == fib((i + 1) as nat));` | ✓ known |

### Lemmas in exec code

**R6 · `proof { l(…); }`** inside an exec `fn` changes the **context**: it calls a lemma. The lemma's
`requires` is a goal at the call, and its `ensures` is known afterwards. For a `spec_fn` parameter pass a
closure, `|x: int| digit(x)`. It counts as the same function as the closure with that text in the
`ensures`. Placeholders: `k: u32`; `digit(x)` is `x % 10`.

| Experiment | Verifier |
|---|---|
| probe `proof { r4_bound(\|x: int\| x, 5, k as nat); }` | ✗ precondition `forall\|x: int\| #[trigger] f(x) <= 9` |
| off R6 `proof { r4_bound(\|x: int\| digit(x), 5, k as nat); }` | ✗ postcondition `tally(\|x: int\| digit(x), 5, k as nat) <= 9 * k` |

### Worked combination

**W1 · R3 + R4:** the other end of the recursion. `tally` peels off its first term, and this lemma splits
off the last one. For `k == 0` the inner call must be unfolded. For `k > 0` both sides start with
`f(lo)`, and what is left is the same statement at `lo + 1` for `k - 1`. Placeholders: `f`, `lo: int`,
`k: nat`.

| Experiment | Verifier |
|---|---|
| off W1 `assert(tally(f, lo + 1, 0) == 0);` | ✗ postcondition `tally(f, lo, k + 1) == tally(f, lo, k) + f(lo + k)` |
| off W1 `w1_last_term(f, lo + 1, (k - 1) as nat);` | ✗ postcondition `tally(f, lo, k + 1) == tally(f, lo, k) + f(lo + k)` |
| probe `assert(tally(f, lo, k + 1) == f(lo) + tally(f, lo + 1, k));` | ✓ known |

In the exercise the last item is not added to a number: it is one more step of a pair.

---

## Part 2 · `verlet_reversible`

Statement: for every force `f`, start `(p, c)` and `k`: let `(a, b)` be the pair after `k` steps. Then
`k` steps from the swapped pair `(b, a)` end at `(c, p)`, the swapped start. For one step this is
`vstep(f, vstep(f, p, c), c) == p`: with `x = vstep(f, p, c)`, the step back computes
`c + c - x + f(c)`, and `x` is `c + c - p + f(c)` with the same `f(c)`. R1 and R2 are all it takes, and
the verifier does it unaided. The rest is an induction that uses both ends of a run.

### Worked combination

**W2 · R4 + W1:** an induction that needs both ends. `down(f, hi, k)` is `f(hi) + f(hi - 1) + …` with `k`
terms. Going down starts with the term where going up stops, so split off `tally`'s last term with W1, then
use the induction hypothesis for the other `k - 1` terms. Placeholders: `f`, `lo: int`, `k: nat`.

| Experiment | Verifier |
|---|---|
| off W2 `w1_last_term(f, lo, (k - 1) as nat);` | ✗ postcondition `tally(f, lo, k) == down(f, lo + k - 1, k)` |
| probe `assert(tally(f, lo, k) == tally(f, lo, (k - 1) as nat) + f(lo + k - 1));` | ✓ known |
| off W2 `w2_up_is_down(f, lo, (k - 1) as nat);` | ✗ postcondition `tally(f, lo, k) == down(f, lo + k - 1, k)` |

Here both calls start at `lo`. In the exercise the way out and the way back start at different pairs, so
work out the arguments of each call: `run(f, p, c, k)` unfolds to a run from which pair (R4)?

---

## Part 3 · `damp_not_reversible`

Statement: `damp(v)` is `v - v / 4`, with `v / 4` rounded down. Two different speeds have the same result.

### A witness

**R7 · an assert at concrete values** supplies the witness for a **goal** `exists|a, b| P(a, b)`. The
verifier does not search for one. It tries the values at which the marked terms (`#[trigger]`) already
occur in the context, so the assert must contain the spec fn applied to them. Naming the values is not
enough. Placeholders: `tens(x)` is `x / 10`; the pair 20, 29.

| Experiment | Verifier |
|---|---|
| probe `assert(20u32 < 29u32);` | ✓ known |
| probe `assert(tens(29) == tens(30));` | ✗ unknown |
| off R7 `assert(tens(20) == tens(29));` | ✗ postcondition `exists\|a: u32, b: u32\| a < b && #[trigger] tens(a) == #[trigger] tens(b)` |

## Traps

- **Plain `+` and `-` do not fit this model.** They add an overflow goal that is false for some positions.
  Every operation of the step is a wrapping one (R1).
- **Overwriting too early.** The new position needs both old values: compute it first, then move the pair
  along (R5). Otherwise the invariant is not maintained.
- **`run` peels off its first step.** The verifier does not see by itself that the pair after `i + 1` steps
  is one step after the pair after `i` steps. That needs a lemma, and the lemma needs induction (W1).
- **The base case of that lemma is not free.** A run of one step contains a run of 0 steps from the next
  pair, and that inner call stays closed until you mention it (R3).
- **The induction hypothesis at the same start does not help.** Unfold `run` once and take the arguments
  you find there (R4).
- **`i` is a `u64`, `run` wants a `nat`**: write `i as nat`, and `(k - 1) as nat`. Both without the cast
  are E0308, "mismatched types".
- **`spring` is a spec fn, `force` its exec twin.** Exec code calls `force(b)`; contracts and lemma calls
  use the closure `|x: u32| spring(x)`.
- **Testing the force at a number.** `assert(spring(4294967295) == 1);` fails, although it is true (that
  site is -1 as a signed number): by default the verifier does not compute `>>`, or the cast `x as i32`
  for `x >= 2^31`. Write `assert(spring(4294967295) == 1) by (bit_vector);`. No proof here needs this.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| add or subtract modulo `2^32` | `x.wrapping_add(d)`, `x.wrapping_sub(d)` | R1 |
| a statement for every function | a parameter `f: spec_fn(int) -> int` | R2 |
| pass a named spec fn | `\|x: int\| digit(x)` | R6 |
| the value of an inner recursive call | `assert(tally(f, lo + 1, 0) == 0);` | R3 |
| the induction hypothesis | `if k > 0 { l(f, lo + 1, (k - 1) as nat); }` with `decreases k` | R4 |
| two variables against a pair | `invariant (a, b) == fib(i as nat)` | R5 |
| name the halves of a pair in a spec | `({ let (x, y) = t; F })` | R5 |
| a lemma inside exec code | `proof { l(…); }` | R6 |
| split off the last item of a first-item recursion | a lemma about `k + 1`, by induction with the start moved on | W1 |
| use both ends in one induction | the last-item lemma, then the induction hypothesis | W2 |
| prove `exists\|a, b\| P(a, b)` | `assert(P(a, b));` at concrete values | R7 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
