# H006 · Fast-doubling Fibonacci: isolating nonlinear steps: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is the lemma or method **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: functions, lemmas, methods, `requires`/`ensures`, `if` statements, lemma
calls; induction by a recursive lemma call under `{:induction false}`, with several hypothesis
calls and guards that keep `n - 1`, `n - 2` nats (H003, H004); from M008: a `calc` chain, reading
"Verification out of resource" as "the verifier gave up", and moving a nonlinear fact into a
lemma over plain variables (M008 R3; R1 here reviews it).
**New here:** finding the costly step with `{:isolate_assertions}`, the plain-variable helper
called inside an induction, after the hypothesis calls (W1), a general lemma called at chosen arguments to get
a special case, and proof statements in the frozen body of a method that calls itself at `n / 2`.

The objects in the exercise: `Fib(n)` is the `n`-th Fibonacci number (`Fib(0) = 0`, `Fib(1) = 1`,
`Fib(n) = Fib(n - 2) + Fib(n - 1)` for `n >= 2`). `FastFib(n)` returns `Fib(n)` and `Fib(n + 1)` by **fast
doubling**: from `x = Fib(k)` and `y = Fib(k + 1)` with `k = n / 2`, it computes
`Fib(2k) = x * (2y - x)` and `Fib(2k + 1) = x * x + y * y`, so it calls itself about `log2(n)`
times instead of `n`. A **nonlinear** fact is one about products of unknowns (`a * b`); the
verifier's arithmetic is complete only for linear facts (sums, and products by constants).

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails) or the errors it causes |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny H006` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| Verification out of resource (`Name`), at the name in the signature | the verifier spent its whole budget (`--resource-limit`) without finding a proof. It did **not** find the claim false. Usually it is stuck on nonlinear arithmetic over function values; sometimes a fact is simply missing | find the costly step (R2), then give it to a helper lemma over plain variables (R1); check also that every needed lemma call is there |
| Verification out of resource, at an `assert` or an `ensures` | the same, inside a lemma with `{:isolate_assertions}`: that one assertion or ensures ran out | that step is the one to isolate (R1) |
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end does not imply that `ensures` | the lemma call (often a recursive one) that supplies the missing fact |
| a precondition for this call could not be proved (+ related location: the callee's `requires`) | at a lemma call, the callee's `requires` at these arguments is not known | an earlier call whose `ensures` is that `requires` (a hypothesis call) |
| value does not satisfy the subset constraints of 'nat' | an argument such as `n - 2` or `k - 1` may be negative where the call is made | guard the call (`n >= 2`, `k > 0`) |
| assertion might not hold | the asserted fact is not known at that point | the step that would supply it |

In the experiment tables, "Verification out of resource" is kind `out of resource`.

---

## Part 1 · `FibAdd`

Statement: `Fib(m + n + 1) == Fib(m + 1) * Fib(n + 1) + Fib(m) * Fib(n)` for all `m`, `n`, with
Dafny's automatic induction off. Do this part first: the milestones `DoubleOdd` and
`DoubleEven` and then `FastFib` (Part 2) use it.

### Out of resource: isolate the nonlinear step

**R1 · a helper lemma over plain variables** (review: M008 R3) changes the **context**. A product of two unknowns is
hard for the verifier, and harder when the unknowns are function values that it keeps unfolding
at the same time. It tries for a while, then answers "Verification out of resource": it gave up,
it did not find the claim false. Stated over plain `int`s, with no function in it, the same fact
verifies with an empty body. Calling that helper at the function values makes its `ensures` known
there, so nothing nonlinear is left to search for. The helper's `requires` must be cheap to check
at the call: here they need only one unfolding of `Pow2` and `Tri`. Placeholders: `Pow2(n) = 2^n`,
`Tri(n) = 0 + 1 + … + n`; `R1_MulMono(a, b, c, d)`: `0 <= a <= c` and `0 <= b <= d` give
`a * b <= c * d`; `R1_Grow(n)`: `Pow2(n) * Tri(n) <= Pow2(n + 1) * Tri(n + 1)`.

| Experiment | Verifier |
|---|---|
| probe `assert Pow2(n) <= Pow2(n + 1) && Tri(n) <= Tri(n + 1);` | ✓ known |
| probe `assert Pow2(n) * Tri(n) <= Pow2(n + 1) * Tri(n + 1);` | ✗ out of resource `R1_Grow` |
| off R1 `R1_MulMono(Pow2(n), Tri(n), Pow2(n + 1), Tri(n + 1));` | ✗ out of resource `R1_Grow` |

The second probe asks for the goal before the helper call: every fact it needs is known (the
first probe), and still the verifier runs out.

**R2 · `{:isolate_assertions}`** changes the **goal list**: every assertion, and the `ensures`,
becomes a proof of its own, with its own resource budget. Without it, an out-of-resource error
points only at the lemma's name (R1). With it, the error points at the one assertion or `ensures`
that ran out, so you can find the costly step by writing the proof as a few asserts. The attribute
may sit on its own line between `lemma` and the name. Placeholders: `R2_Where(n)` has the same
statement as `R1_Grow`.

| Experiment | Verifier |
|---|---|
| probe `assert Tri(n) <= Tri(n + 1);` | ✓ known |
| probe `assert Pow2(n) * Tri(n) <= Pow2(n) * Tri(n + 1);` | ✗ out of resource `assert Pow2(n) * Tri(n) <= Pow2(n) * Tri(n + 1);` |
| probe `assert Pow2(n) * Tri(n + 1) <= Pow2(n + 1) * Tri(n + 1);` | ✓ known |
| off R2 `R1_MulMono(Pow2(n), Tri(n), Pow2(n + 1), Tri(n + 1));` | ✗ out of resource `ensures Pow2(n) * Tri(n) <= Pow2(n + 1) * Tri(n + 1)` |

The probes split the chain `Pow2(n) * Tri(n) <= Pow2(n) * Tri(n + 1) <= Pow2(n + 1) * Tri(n + 1)`:
raising the second factor is the costly link; raising the first is cheap.

`FibAdd`'s signature is frozen, so the attribute goes on a lemma of your own (or on a copy of the
file, checked with `tools/guide_sync.py --verify <copy>.dfy`).

### Worked combination

**W1 · induction + R1:** `Pow2(m) * Tri(m) <= Pow2(n) * Tri(n)` for `m <= n`. The induction
hypothesis is the call at `n - 1` (guarded by `m < n`, so `n - 1 >= m`). One step up, from `n - 1`
to `n`, is the nonlinear fact: the helper at the function values, as in R1. This is `FibAdd`'s shape:
hypothesis calls first, then one helper call that does the algebra.

| Experiment | Verifier |
|---|---|
| off W1 `W1_Mono(m, n - 1);` | ✗ postcondition `ensures Pow2(m) * Tri(m) <= Pow2(n) * Tri(n)` |
| off W1 `R1_MulMono(Pow2(n - 1), Tri(n - 1), Pow2(n), Tri(n));` | ✗ out of resource `W1_Mono` |

Without the hypothesis the goal is simply unknown (postcondition). Without the helper every fact
is known, and the verifier still runs out.

For `FibAdd`, the algebra is a regrouping, not an inequality. With `A = Fib(m + 1)`,
`B = Fib(m)`, `p = Fib(n)`, `q = Fib(n - 1)`, `r = Fib(n - 2)`, the two hypotheses say
`Fib(m + n) == A*p + B*q` and `Fib(m + n - 1) == A*q + B*r`, `Fib` unfolds to `p == q + r`, and the
goal is their sum regrouped as `A*(p + q) + B*p`. The helper takes the seven values as plain `int`
parameters.

## Part 2 · `FastFib`

Statement: `FastFib(n)` returns `a == Fib(n)` and `b == Fib(n + 1)`. Its code is frozen; write
proof statements in the gap after the recursive call. The two milestones (`DoubleOdd`,
`DoubleEven`) are the doubling formulas, each an instance of `FibAdd`.

### A special case of a general lemma

**R3 · a general lemma called at chosen arguments** changes the **context**. A lemma proved for
every `m` and `n` gives a special case when you call it at arguments that make its `ensures` say
what you need: at `(k, k)`, `Pow2(m + n)` becomes `Pow2(k + k)`. Choose the arguments so that the
instance speaks about the same terms as the goal; a call at `k - 1` needs `k > 0`. Placeholders:
`R3_Add(m, n)`: `Pow2(m + n) == Pow2(m) * Pow2(n)` (proved by induction on `n`);
`R3_Twice(k)`: `Pow2(k + k) == Pow2(k) * Pow2(k)`.

| Experiment | Verifier |
|---|---|
| probe `assert Pow2(k + k) == Pow2(k) * Pow2(k);` | ✗ unknown |
| off R3 `R3_Add(k, k);` | ✗ postcondition `ensures Pow2(k + k) == Pow2(k) * Pow2(k)` |
| probe `assert Pow2(k) * Pow2(k) == Pow2(k + k);` | ✓ known |

### Proof statements in a method that halves its argument

**R4 · a method that calls itself at `n / 2`** changes the **context**: after
`var q := R4_FastPow(n / 2);` its `ensures` at `n / 2` is known, and so is
`n == 2 * (n / 2) + n % 2`. How `Pow2(n)` relates to `q * q` is not known: a lemma call at `n / 2`,
between the recursive call and the code that uses `q`, supplies it (R3's `R3_Twice`). The measure
`decreases n` drops because `n / 2 < n` for `n > 0`, which the verifier sees by itself.
Placeholders: `R4_FastPow(n)` returns `Pow2(n)` by fast exponentiation: `q * q` for even `n`,
`2 * (q * q)` for odd `n`, with `q = Pow2(n / 2)`.

| Experiment | Verifier |
|---|---|
| probe `assert q == Pow2(n / 2);` | ✓ known |
| probe `assert n == 2 * (n / 2) + n % 2;` | ✓ known |
| probe `assert Pow2(n / 2 + n / 2) == q * q;` | ✗ unknown |
| off R4 `R3_Twice(n / 2);` | ✗ postcondition `ensures p == Pow2(n)` |
| probe `assert q * q == Pow2(n / 2 + n / 2);` | ✓ known |

`FastFib` is the same shape with two lemma calls at `n / 2`, one per doubling formula. With
`x == Fib(k)` and `y == Fib(k + 1)` known after the call, a formula stated in terms of `Fib(k)` and
`Fib(k + 1)` is a formula about `x` and `y`.

## Traps

- **"Verification out of resource" is not "false".** On `FibAdd`, the two hypothesis calls alone,
  with or without asserts that unfold `Fib`, run out of resources. So do asserts that distribute
  the products inline (`assert Fib(m + 1) * Fib(n + 1) == Fib(m + 1) * Fib(n) + Fib(m + 1) * Fib(n - 1);`).
  Every fact is there; the algebra on `Fib` values is what costs. Give it to a lemma with no `Fib`
  in it (R1).
- **Splitting with `{:isolate_assertions}` is a diagnosis, and a fickle fix.** In the copy of
  SKELETON step 3, an extra assert in front, `assert Fib(n + 1) == Fib(n) + Fib(n - 1);`, makes the
  whole split proof verify; one more in front of it, unfolding `Fib(m + n + 1)`, makes one
  distributing assert run out again. The attribute cannot go on the frozen `FibAdd` anyway. The
  helper over plain `int`s is the robust fix.
- **A missing fact can also look like out of resource.** `FastFib` with only one of the two
  doubling calls gives "Verification out of resource (FastFib)", not a postcondition error. Before
  isolating anything, check that every lemma call the proof needs is there.
- **A `calc` works only if the hypotheses stay local.** A calc whose lines write each sum out
  verifies when the two hypothesis calls are the hint of the one step that uses them. With the
  calls made before the calc, it runs out of resources again: facts known everywhere make every
  step costlier.
- **`{:induction false}` on `FibAdd`.** Dafny's automatic induction is off, so the induction
  hypotheses are the calls you write. (Turned on, it does not prove `FibAdd` either: the empty
  body still fails.)
- **Two hypothesis calls, guarded by `n >= 2`.** `Fib(m + n + 1)` unfolds to `Fib(m + n - 1)` and
  `Fib(m + n)`, so the hypothesis is needed at `n - 1` and `n - 2`. A guard `n >= 1` gives "value
  does not satisfy the subset constraints of 'nat'" at `FibAdd(m, n - 2)`. The same holds for the
  even doubling formula: its call at `k - 1` needs `k > 0`, and `k = 0` needs no call.
- **`resource_limit` and `rlimit` are banned.** With a bigger budget the naive proof passes: two
  hypothesis calls and no helper verify at `--resource-limit 50000000` (they run out at 20M). A
  copy of `FibAdd` with `{:resource_limit "500e6"}`, called from `FibAdd`, would skip the lesson,
  so neither attribute may appear outside the spec regions.
- **`FibAdd`'s `{` is frozen.** Its spec region ends after the opening brace, so no `requires`
  can be slipped in between the `ensures` and the body (`requires false` would make the lemma
  vacuous).
- **`return` is banned.** In the gap, `return Fib(n), Fib(n + 1);` verifies and skips the frozen
  fast-doubling code. `Fib` sits in `FastFib`'s last spec region for the same reason: nothing can
  be added after `FastFib`'s closing brace.
- **`x * (2 * y - x)` goes into a `nat`.** No separate proof that `2 * y >= x` is needed: once the
  doubling formula says the product equals a `Fib` value, it is a nat.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| read "Verification out of resource" | the verifier gave up; look for nonlinear algebra on function values, or a missing call | R1 |
| find which step costs | a lemma of your own with `{:isolate_assertions}`, the proof written as asserts | R2 |
| nonlinear algebra on function values | a helper lemma over plain `int`s (empty body), called at the function values | R1, W1 |
| the induction hypothesis of a two-step recursion | two calls, at `n - 1` and `n - 2`, under `n >= 2` | W1 |
| a special case of a general lemma | a call at chosen arguments, e.g. `L(k, k)` or `L(k - 1, k)` under `k > 0` | R3 |
| facts about the result of a recursive call at `n / 2` | nothing: its `ensures` at `n / 2` is known after the call | R4 |
| relate `F(n)` to the values from the call at `n / 2` | a lemma call at `n / 2` before the code that uses them | R4 |
| a calc that does not run out | hypothesis calls as the hint of the one step that uses them | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
