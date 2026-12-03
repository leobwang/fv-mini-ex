# M002 · Closed spec behind a module: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `spec fn`, `proof fn` with `requires`/`ensures`, `assert`, the types
`int` and `nat`. **New here:** a `mod` that exports a `pub closed spec fn`, reasoning about it only
through exported lemmas, `as int` / `as nat` casts at a call, and induction by a `proof fn` that
calls itself.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), `✗ rejected: …` (it does not compile), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M002` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under the `ensures` clause) | no fact in the context gives the clause; for a closed predicate, no lemma call has supplied it | call the exported lemma (or your own lemma) whose `ensures` is the clause (R1, R2) |
| precondition not satisfied (`failed precondition` under the callee's `requires`) | at this call, the context does not give the callee's `requires` | an earlier call that supplies it: the induction hypothesis (R4) or another lemma (R2) |
| `function is uninterpreted` under `note: diagnostics via expansion` | the clause mentions a closed (or otherwise hidden) spec fn, so the verifier cannot look inside it; `mul3(tmp%)` stands for `mul3` at the call's argument | facts about it come only from lemma calls |
| a ✔/✘ tree under a precondition | the callee's `requires`, one line per clause; `✘` is the one not known | supply the `✘` clause |
| could not prove termination | a recursive call whose argument is not shown to be smaller than the `decreases` measure | call only when `k > 0`, with argument `(k - 1) as nat` (R4) |
| reveal/fuel statement is not allowed here because the function `…::even` is marked 'closed' and thus its body is not visible here | `reveal` opens an opaque function (`#[verifier::opaque]`, body hidden until revealed), not a closed one; nothing outside the module can open a closed body | use the module's exported lemmas (R1) |
| mismatched types: expected `int`, found `nat`, with `arguments to this function are incorrect` under the call | a nat expression passed to an `int` parameter (e.g. `lemma_even_add(n, 4 * k)`) | `x as int` on each such argument (R3) |
| mismatched types: expected `nat`, found `int` | an int expression (such as `k - 1`) passed to a `nat` parameter | `(k - 1) as nat`, where `k > 0` is known (R3, R4) |

---

## Part 1 · `lemma_even_double`

Statement: `even(2 * k)` for every `k: nat`, where `even` is the closed predicate of module
`parity` (inside the module, `even(n)` is `n % 2 == 0`). The module also exports
`lemma_even_zero` (`even(0)`), `lemma_even_add2` (`even(n)` gives `even(n + 2)`) and
`lemma_even_add` (`even(a)` and `even(b)` give `even(a + b)`). The spec writes the predicate as
`crate::parity::even`, its full path; `use parity::{even, …};` lets your own code write `even`.

### The closed predicate

**R1 · `pub closed spec fn` inside a `mod`** changes the **context** outside the module: there the
function is a bare name, and its body is not known, not even at a constant. The only facts about
it are the `ensures` of the lemmas the module exports, added to the context by calling them.
Inside the module the body is visible, which is why the exported lemmas verify with empty bodies.
Closed is not opaque: an opaque function (`#[verifier::opaque]`) hides its body until a
`reveal(f);` statement shows it, while a closed one hides it for good outside its module.
`use tri::*;` brings the module's public names into scope. Placeholders: module `tri`, the closed
predicate `mul3(n)` ("n is a multiple of 3", body `n % 3 == 0`), the exported `lemma_mul3_zero`.

| Experiment | Verifier |
|---|---|
| probe `assert(0int % 3 == 0);` | ✓ known |
| probe `assert(mul3(0));` | ✗ unknown |
| probe `reveal(mul3);` | ✗ rejected: marked 'closed' and thus its body is not visible here |
| off R1 `lemma_mul3_zero();` | ✗ postcondition `mul3(0),` |

The first two probes are the whole lesson: the verifier knows `0 % 3 == 0`, and still does not
know `mul3(0)`, because it cannot connect the name to the body. The third shows `reveal` does not
open a closed function (it is for opaque ones).

### Calling exported lemmas

**R2 · a lemma call `l(x);`** changes the **goal list**, then the **context**: `l`'s `requires` at
`x` become goals at the call, and afterwards `l`'s `ensures` at `x` are known. A chain of calls
moves a fact along, each call's `ensures` serving as the next call's `requires`. Placeholders:
`n: int` with `requires mul3(n)`, the exported `lemma_mul3_add3(n)` (`mul3(n)` gives
`mul3(n + 3)`).

| Experiment | Verifier |
|---|---|
| probe `lemma_mul3_add3(n + 1);` | ✗ precondition `lemma_mul3_add3(n + 1);` |
| off R2 `lemma_mul3_add3(n);` | ✗ precondition `lemma_mul3_add3(n + 3);` |
| off R2 `lemma_mul3_add3(n + 3);` | ✗ postcondition `mul3(n + 6),` |

Without the first call, the second call's `requires mul3(n + 3)` is not known: the error moves to
the call, not to the end of the function.

### Casts at a call

**R3 · `as int`** changes nothing the verifier knows; it makes a call type-check. A nat expression
such as `k`, `k + 3` or `2 * k` stays a `nat`, and an `int` parameter rejects it. `x as int`
converts, and `3 * k as int` parses as `3 * (k as int)`. Subtraction is the exception: `k - 1` on
nats is already an `int`, so passing it to a `nat` parameter needs `(k - 1) as nat`. Placeholders:
`k: nat` with `requires mul3(k as int)`.

| Experiment | Verifier |
|---|---|
| probe `lemma_mul3_add3(k);` | ✗ rejected: mismatched types, expected int, found nat |
| off R3 `lemma_mul3_add3(k as int);` | ✗ postcondition `mul3((k + 3) as int),` |

### Induction

**R4 · a `proof fn` that calls itself on a smaller argument** is a proof by induction. The
recursive call changes the **context**: it adds the `ensures` at `k - 1`, the induction hypothesis.
`decreases k` adds a **goal** at each recursive call: the argument is smaller than `k` and stays
`>= 0`. The test `k > 0` and the argument `(k - 1) as nat` give both. The other branch (`k == 0`)
is the base case; here it needs nothing, since `n + 3 * 0` is `n` and `mul3(n)` is required.
Placeholders: `r4_shift(n: int, k: nat)` with `requires mul3(n)`, `ensures mul3(n + 3 * k)`.

| Experiment | Verifier |
|---|---|
| probe `r4_shift(n, k);` | ✗ termination `r4_shift(n, k);` |
| probe `r4_shift(n, k - 1);` | ✗ rejected: mismatched types, expected nat, found int |
| probe `assert(mul3(n + 3 * (k - 1)));` | ✗ unknown |
| off R4 `r4_shift(n, (k - 1) as nat);` | ✗ precondition `lemma_mul3_add3(n + 3 * (k - 1));` |
| off R4 `lemma_mul3_add3(n + 3 * (k - 1));` | ✗ postcondition `mul3(n + 3 * k as int),` |

The third probe sits above the recursive call: before it, `mul3(n + 3 * (k - 1))` is not known.
The call is what supplies it.

### Worked combination

**W1 · R1 + R2 + R3 + R4:** `mul3(9 * k)` by induction on `k`. The base case `k == 0` needs the
exported lemma (R1), since nothing else says `mul3(0)`. The step: the hypothesis at `k - 1` (R4,
with `(k - 1) as nat` from R3), then three calls that add 3 each (R2).

| Experiment | Verifier |
|---|---|
| off W1 `lemma_mul3_zero();` | ✗ postcondition `mul3(9 * k as int),` |
| off W1 `w1_nine((k - 1) as nat);` | ✗ precondition `lemma_mul3_add3(9 * (k - 1));` |
| off W1 `lemma_mul3_add3(9 * (k - 1));` | ✗ precondition `lemma_mul3_add3(9 * (k - 1) + 3);` |
| off W1 `lemma_mul3_add3(9 * (k - 1) + 3);` | ✗ precondition `lemma_mul3_add3(9 * (k - 1) + 6);` |
| off W1 `lemma_mul3_add3(9 * (k - 1) + 6);` | ✗ postcondition `mul3(9 * k as int),` |

A missing link in the chain shows up as a precondition failure at the next call, and a missing
last link as the postcondition.

## Part 2 · `lemma_even_combo`

Statement: `requires even(n)`, `ensures even(n + 4 * k)`, for `n: int` and `k: nat`. No new
construct: R2 (calls, now of your own Part 1 lemma as well as an exported one) and R3 (`as int`
on a nat argument). The work is seeing which fact is missing: `even(n)` is given, and `even(4 * k)`
comes from Part 1, since `4 * k` is `2 * (2 * k)`.

### Worked combination

**W2 · R2 + R3:** combine two facts with a two-premise lemma. Get `mul3(9 * a)` from W1 and
`mul3(3 * b)` from R4 (started at `n = 0`, which needs `lemma_mul3_zero` first), then call
`lemma_mul3_sub` (`mul3(a)` and `mul3(b)` give `mul3(a - b)`). A fact about `mul3(x)` serves a
goal about `mul3(y)` whenever the verifier can show `x == y` by arithmetic: R4 gives
`mul3(0 + 3 * b)`, which is the `mul3(3 * b)` that `lemma_mul3_sub` requires.

| Experiment | Verifier |
|---|---|
| off W2 `lemma_mul3_zero();` | ✗ precondition `r4_shift(0, b);` |
| off W2 `r4_shift(0, b);` | ✗ precondition `lemma_mul3_sub(9 * a as int, 3 * b as int);` · ✘ `mul3(tmp%)` |
| off W2 `w1_nine(a);` | ✗ precondition `lemma_mul3_sub(9 * a as int, 3 * b as int);` · ✘ `mul3(tmp%)` |
| probe `assert(mul3(9 * a as int - 3 * b as int));` | ✗ unknown |
| off W2 `lemma_mul3_sub(9 * a as int, 3 * b as int);` | ✗ postcondition `mul3(9 * a as int - 3 * b as int),` |

The tree under a failed `lemma_mul3_sub` call has one line per `requires`: `mul3(tmp%) ✔` for the
one that is known and `mul3(tmp%) ✘` for the one that is not.

The exercise has the same two shapes: Part 1 is an induction like W1 with a base lemma, and Part 2
calls the Part 1 lemma once and combines its result with the given `even(n)` like W2.

## Traps

- **`reveal(even)` is rejected outside the module** (R1): "reveal/fuel statement is not allowed
  here because the function … is marked 'closed' and thus its body is not visible here. (Note:
  'reveal' statements are intended for functions that are opaque, not functions that are
  closed)". Closed means hidden for good outside the module; only the exported lemmas speak about
  `even`.
- **Not even constants are known** (R1). `even(0)` and `even(4)` need lemma calls, although
  `0 % 2 == 0` is plain arithmetic.
- **The module is frozen.** You cannot add a lemma inside `parity`; helper lemmas go outside, and
  they too can use only the exported lemmas.
- **The spec names `crate::parity::even` by its full path.** A bare `even` in a `requires` or
  `ensures` is resolved where the body is, so a `use` of some other `even` inside the body (or a
  local `spec fn even`) would change what the lemma promises. The full path cannot be redirected,
  and the import names its items (`use parity::{even, …};`, not `use parity::*;`), so a second
  `even` next to it is a "defined multiple times" error.
- **nat arithmetic stays nat, except subtraction** (R3). `2 * k` and `k + 3` are `nat`, so an `int`
  parameter needs `as int`; `k - 1` is an `int`, so a `nat` parameter needs `(k - 1) as nat`.
- **The recursive call must be guarded** (R4). Calling `lemma_even_double((k - 1) as nat)` without
  the `k == 0` case split gives "could not prove termination": at `k == 0`, `(k - 1) as nat`
  casts -1 to nat, a value Verus knows nothing about beyond `>= 0`, so it cannot be shown
  smaller than `k`. The step lemma's `requires even(n)` then fails too.
- **Arguments need only be equal as numbers** (W2). `even(2 * (k - 1) + 2)` from
  `lemma_even_add2` serves the goal `even(2 * k)`; no rewriting is needed.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **`rlimit` is banned:** `#[verifier::rlimit(N)]` on a function would override the checker's limit.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a fact about a closed spec fn | call the exported lemma whose `ensures` gives it | R1 |
| bring a module's names into scope | `use parity::{even, lemma_even_zero};` (or `use tri::*;`) | R1 |
| name a spec fn in a spec so nothing can shadow it | `crate::parity::even(n)` | |
| use a lemma's `ensures` | `lemma_even_add2(n);` after its `requires` is known | R2 |
| pass a nat to an `int` parameter | `2 * k as int` (parses as `2 * (k as int)`) | R3 |
| pass `k - 1` to a `nat` parameter | `(k - 1) as nat`, where `k > 0` is known | R3 |
| induction on `k: nat` | `if k == 0 { base } else { f((k - 1) as nat); step }` | R4 |
| a chain of facts about the same predicate | one call per link; a missing link fails the next call's precondition | W1 |
| combine two facts | get each one (a `requires` or a lemma call), then the two-premise lemma | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
