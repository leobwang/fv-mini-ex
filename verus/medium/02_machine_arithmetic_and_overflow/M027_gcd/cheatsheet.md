# M027 · GCD by Euclid: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `while` loops with invariants and
`decreases`, `u64`, `spec fn`, `proof fn`, recursive spec fns with `decreases`, `nat`/`int` and
`as` casts. **New here:** a loop invariant of the form f(state) == f(inputs), induction that follows
a spec fn's recursion, vstd's `div_mod` lemmas, `by (nonlinear_arith) requires …`, calling a lemma
from exec code.

Notation: gcd(a, b) is the greatest common divisor, defined in the exercise by Euclid's recursion
gcd(a, 0) = a, gcd(a, b) = gcd(b, a % b). "g divides x" (g | x) is written `x % g == 0`.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M027` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the end does not imply that clause | an invariant, a lemma call (R2, R3, R5, R6) or an `assert` that supplies the missing fact |
| precondition not satisfied | a call's `requires` is not known (for `lemma_fundamental_div_mod(x, d)`: `d != 0`) | the fact that gives it, often the induction hypothesis (R2) |
| requires not satisfied (on the `requires` of a `by (nonlinear_arith)` assert) | one of the facts handed to `nonlinear_arith` is not known in the ordinary context | the lemma call that gives it (R3) before the assert |
| assertion failed | the asserted fact is not known there | the step that would supply it |
| could not prove termination (on a recursive call) | the call's arguments are not smaller in the `decreases` measure | recurse on the smaller arguments, as the spec fn does (R2) |
| loop must have a decreases clause | a `while` loop has no termination measure | add `decreases e` |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the trees Verus writes the inputs of an exec fn as `old(a)`, and a `nat` value computed from
`int` arithmetic as `clip(nat, …)`.

---

## Part 1 · `gcd_iter`

Statement: for `a > 0`, return `r` with `r == gcd(a, b)`, `r > 0`, and `r` dividing both inputs
(`a % r == 0`, `b % r == 0`). The function is Euclid's loop; the divisibility part needs a lemma of
your own, proved by induction, and called once after the loop.

### The loop

**R1 · the invariant f(state) == f(inputs)** changes the **goal list**. A loop that computes a
recursive spec fn keeps "the answer for the current state is the answer for the inputs". One pass
must keep it, and the verifier unfolds the spec fn **one level** by itself, which is exactly one
pass. When the loop stops, the spec fn's base case turns the invariant into the result.
Placeholders: the guide's `rem(x, d)` (remainder by repeated subtraction), `x: u64` the current
value, `a` the input, `d > 0`.

| Experiment | Verifier |
|---|---|
| off R1 `rem(x as nat, d as nat) == rem(a as nat, d as nat),` | ✗ postcondition `r == rem(a as nat, d as nat)` |
| probe `assert(rem(x as nat, d as nat) == rem((x - d) as nat, d as nat));` | ✓ known |

The probe shows the one-level unfolding the invariant relies on. In the exercise it is
gcd(x, y) == gcd(y, x % y) for y != 0.

### The divisibility lemma

**R2 · induction that follows the spec fn's recursion** changes the **context**. A `proof fn` that
calls itself on the arguments the spec fn recurses on gets its own `ensures` at those smaller
arguments: the induction hypothesis. `decreases` adds the goal that the measure shrank. The
verifier unfolds `rem` once, never twice, so without the call the fact about the smaller arguments
is missing. Placeholders: `x d: nat`, `d > 0`, `decreases x`.

| Experiment | Verifier |
|---|---|
| off R2 `r2_rem_lt((x - d) as nat, d);` | ✗ postcondition `rem(x, d) < d` |
| probe `r2_rem_lt(x, d);` | ✗ termination `r2_rem_lt(x, d);` |

In the exercise the recursion moves the arguments around, gcd(a, b) → gcd(b, a % b), and the
measure is the second argument: the lemma says `decreases b` and calls itself on `(b, a % b)`.

**R3 · `lemma_fundamental_div_mod(x, d);`** (from `vstd::arithmetic::div_mod`, needs `d != 0`)
changes the **context**: `x == d * (x / d) + x % d` becomes known. The verifier does not connect
`/` and `%` with a variable divisor by itself. Its arguments are `int`, so write `x as int` for a
`nat`. Placeholders: `x d: int`, `d > 0`, `x % d == 0`.

| Experiment | Verifier |
|---|---|
| off R3 `lemma_fundamental_div_mod(x, d);` | ✗ postcondition `x == d * (x / d)` |
| probe `assert(x == d * (x / d) + x % d);` | ✗ unknown |

**R4 · `assert(F) by (nonlinear_arith) requires A, B;`** changes the **goal**: `F` is proved from
`A` and `B` only, with products of variables multiplied out. The ordinary solver treats `g * p` as
an opaque term, so it cannot factor `g` out of `g * p + g * q`. The block sees nothing else of the
context: what it needs goes in its `requires`, which become goals of the ordinary context.
Placeholders: `x y g p q: int` with `x == g * p`, `y == g * q`.

| Experiment | Verifier |
|---|---|
| off R4 `assert(x + y == g * (p + q)) by (nonlinear_arith) requires x == g * p, y == g * q;` | ✗ postcondition `x + y == g * (p + q)` |
| probe `assert(x + y == g * (p + q));` | ✗ unknown |
| probe `assert(x + y == g * (p + q)) by (nonlinear_arith);` | ✗ unknown |

The second probe fails although `x == g * p` and `y == g * q` are `requires` of the function:
`nonlinear_arith` does not see them unless they are listed.

**R5 · `lemma_mod_multiples_basic(k, m);`** (needs `m > 0`) changes the **context**:
`(k * m) % m == 0` becomes known. With `x == k * m` known, that is `x % m == 0`, "m divides x" in
the form the exercise uses. Placeholders: `x k m: int`, `m > 0`, `x == k * m`.

| Experiment | Verifier |
|---|---|
| off R5 `lemma_mod_multiples_basic(k, m);` | ✗ postcondition `x % m == 0` |
| probe `assert((k * m) % m == 0);` | ✗ unknown |

### Calling the lemma

**R6 · `proof { l(args); }` in an exec fn** changes the **context**: exec code cannot call a
`proof fn` directly, so the call goes in a proof block. Machine integers become `nat` with
`as nat`. The lemma's `requires` at those arguments become a goal there; its `ensures` are known
afterwards. Placeholders: `x d: u64`, `d > 0`, the R2 lemma.

| Experiment | Verifier |
|---|---|
| off R6 `proof { r2_rem_lt(x as nat, d as nat); }` | ✗ postcondition `rem(x as nat, d as nat) < r` |
| probe `assert(rem(x as nat, d as nat) < d);` | ✗ unknown |

### Worked combinations

**W1 · R2 + R3 + R4 + R5:** a common divisor `g` of `x` and `d` divides `rem(x, d)`, by induction
following `rem`'s recursion. Step case: write `x` and `d` as multiples of `g` (R3), so `x - d` is
`k * g` with `k = x / g - d / g` (R4), hence `(x - d) % g == 0` (R5); the hypothesis at `x - d`
(R2) carries that down to `rem`. The exercise's lemma runs the other way: from `g | b` and
`g | a % b` (the hypothesis) up to `g | a`.

| Experiment | Verifier |
|---|---|
| off W1 `lemma_fundamental_div_mod(x as int, g as int);` | ✗ assertion `assert(x == g * (x / g) && d == g * (d / g));` · ✘ `x == clip(nat, g * (x / g))` |
| off W1 `lemma_fundamental_div_mod(d as int, g as int);` | ✗ assertion `assert(x == g * (x / g) && d == g * (d / g));` · ✘ `d == clip(nat, g * (d / g))` |
| off W1 `assert(s == k * g) by (nonlinear_arith) requires x == g * (x / g), d == g * (d / g), s == x - d, k == x / g - d / g;` | ✗ precondition `w1_rem_divisor(s, d, g);` · ✘ `s % g == 0` |
| off W1 `lemma_mod_multiples_basic(k, g as int);` | ✗ precondition `w1_rem_divisor(s, d, g);` · ✘ `s % g == 0` |
| off W1 `w1_rem_divisor(s, d, g);` | ✗ postcondition `rem(x, d) % g == 0` |

The unmarked `assert(x == g * (x / g) && d == g * (d / g));` turns R3's facts plus `x % g == 0`
into the plain form the `nonlinear_arith` requires use; without the R3 calls it is where the error
shows.

**W2 · R1 + R6:** compute `rem` by a loop, then call W1 once after the loop, on the **inputs**, for
the divisibility `ensures`. The invariant gives `r == rem(a, d)`; the lemma gives
`rem(a, d) % g == 0`; together, `r % g == 0`.

| Experiment | Verifier |
|---|---|
| off W2 `rem(y as nat, d as nat) == rem(a as nat, d as nat),` | ✗ postcondition `r == rem(a as nat, d as nat)` · ✘ `r == rem(old(a), old(d))` |
| off W2 `proof { w1_rem_divisor(a as nat, d as nat, g as nat); }` | ✗ postcondition `r % g == 0` · ✘ `r % old(g) == 0` |

The exercise is W2's shape: Euclid's loop with the R1 invariant, then one call of your
divisibility lemma, whose step is W1's argument run upward.

## Traps

- **The loop alone cannot prove divisibility.** `a % r == 0` needs facts about every level of the
  recursion; the verifier unfolds `gcd` only one level. That takes a lemma with induction (R2),
  called after the loop (R6).
- **Call the lemma on the inputs, not on the loop variables.** After the loop `x == gcd(a, b)`
  from the invariant; the lemma on `(a as nat, b as nat)` speaks about `gcd(a, b)` and the inputs,
  which is what the `ensures` mention.
- **`nonlinear_arith` sees only its `requires`** (R4): the function's `requires`, earlier asserts
  and lemma results are invisible inside. List every fact it needs; they are then checked in the
  ordinary context, where the R3 calls must already have run.
- **Hand `nonlinear_arith` the plain forms.** R3 gives `x == d * (x / d) + x % d`; with that
  `+ x % d` left in the `requires` (`b == g * (b / g) + b % g`), the factoring assert fails
  (`assertion failed`), because inside the block `b % g == 0` is unknown. List
  `b == g * (b / g)` and `r == g * (r / g)` instead; outside the block they follow from R3 and the
  hypothesis. W1's unmarked assert is this step.
- **vstd's `div_mod` lemmas take `int`.** Pass `a as int`, `g as int` for `nat` values.
- **The guard `y != 0`** is what makes `x % y < y`, and so the loop's `decreases y`, provable.
- **`k * g` and `g * k`.** Write the multiple in the order the lemma states it:
  `lemma_mod_multiples_basic(k, g)` gives `(k * g) % g == 0`, so prove `a == k * g`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a loop computing a recursive spec fn | `invariant f(x, y) == f(a, b)` | R1 |
| facts about every level of a recursion | a `proof fn` calling itself on the spec fn's recursive arguments, with `decreases` | R2 |
| `x` in quotient/remainder form | `lemma_fundamental_div_mod(x as int, d as int);` gives `x == d * (x / d) + x % d` | R3 |
| factor out a common divisor | `assert(a == k * g) by (nonlinear_arith) requires …;` | R4 |
| "g divides k * g" | `lemma_mod_multiples_basic(k, g);` gives `(k * g) % g == 0` | R5 |
| a lemma's facts in exec code | `proof { lemma(a as nat, b as nat); }` | R6 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
