# M064 · Chinese remainder: construct the solution: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, lemmas, `requires`/`ensures`, `assert`, `var`, lemma calls.
From M060: what the verifier knows about `/` and `%`, the mod toolkit (`ModAddMul` at a chosen
multiple), the decomposition `assert e == t + k * m;`. **New here:** what the verifier knows about a
remainder by a product `m * n`, a regrouping `assert` that substitutes a `requires` equation, and
one helper lemma called twice with its parameters' roles swapped.

**Symbols.** `m, n > 0` are the two moduli. A *Bezout certificate* is a pair of integers `u, v`
with `m * u + n * v == 1`; it proves that `m` and `n` are coprime (no common divisor above 1).
The *Chinese remainder theorem* (CRT) says that for coprime `m, n` and any integers `a, b` there is
an `x` in `0 .. m * n - 1` with `x % m == a % m` and `x % n == b % n`. Integers only: no `real`
anywhere.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or the errors it causes |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny M064` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| Verification out of resource (L) | the verifier gave up on `L` within the resource limit. The statement may well be true: typically it would have to invent a multiple or a regrouping. The error points at the name, not at a line | a `ModAddMul` call at the right multiple (R1, R2); a regrouping `assert` (R2); move each remainder fact into its own helper lemma (R3) |
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what is known at the end does not imply that `ensures`. Here it means the candidate itself is wrong (`x := t`, `x := 0`, a wrong modulus): a missing helper call gives "out of resource" instead | fix the candidate: reduce `t` with `% (m * n)` for the bound, and check that `t` combines `a` and `b` with the right products |
| out-parameter 'x', which is subject to definite-assignment rules, might be uninitialized at this return point | the method never assigns `x` (the stub's first error) | assign `x` |
| assertion might not hold | the asserted fact is not known there. For a regrouping `assert`, usually the multiple is wrong | recheck the algebra; test `k` in a scratch lemma (R2) |

---

## Part 1 · `Crt2`

Statement: for `m, n > 0` and a certificate `m * u + n * v == 1`, return `x` with
`0 <= x < m * n`, `x % m == a % m` and `x % n == b % n`, for any integers `a, b`, also negative.
Dafny's `/` and `%` are Euclidean: `x % m` is in `0 .. m - 1` even for negative `x`
(`-7 / 3 == -3`, `-7 % 3 == 2`), unlike C's truncating `%` (`-2`, `-1`). The certificate gives the
two products that do the work: `n * v` leaves the same remainder as 1 modulo `m` (for `m == 1`
both are 0) and remainder 0 modulo `n`, and `m * u` the other way round. Combine `a` and `b` with them into a number `t`, then reduce `t` by `m * n`.

### A remainder by a product

**R1 · `t % (p * q)` with `p > 0 && q > 0`** changes the **context**. The verifier knows
`p * q > 0`, so what M060 R1 says about `/` and `%` holds for the divisor `p * q` with no step:
`0 <= t % (p * q) < p * q` and `t == (t / (p * q)) * (p * q) + t % (p * q)`. It also treats
`q * p` and `p * q` as the same number. It does not know what `t % (p * q)` leaves modulo the
factor `p`: `t` and `t % (p * q)` differ by a multiple of `p * q`, which is a multiple of `p`, but
that multiple, written as `k * p`, is for you to name in a `ModAddMul` call. The guide's second
lemma `R1_multiple_of_product` shows the call on the simplest multiple: `(t + p * q) % p == t % p`
runs out of resource until `ModAddMul(t, q, p)` names `q` as the multiple of `p`. In the exercise
the bound of `x` comes from this entry for free, and each of `x % m == t % m` and
`x % n == t % n` is one such call, at a multiple you work out from the decomposition above.
Placeholders: `t: int`, `p: int, q: int` with `p > 0 && q > 0`.

| Experiment | Verifier |
|---|---|
| probe `assert p * q > 0;` | ✓ known |
| probe `assert 0 <= t % (p * q) < p * q;` | ✓ known |
| probe `assert t == (t / (p * q)) * (p * q) + t % (p * q);` | ✓ known |
| probe `assert t % (q * p) == t % (p * q);` | ✓ known |
| probe `assert (t % (p * q)) % p == t % p;` | ✗ out of resource `lemma R1_product_modulus(t: int, p: int, q: int)` |
| off R1 `ModAddMul(t, q, p);` | ✗ out of resource `lemma R1_multiple_of_product(t: int, p: int, q: int)` |

### A regrouping assert that uses a `requires`

**R2 · `assert e == c + k * p;` after substituting a `requires` equation** changes the
**context**. The verifier knows the `requires` equation rearranged (`w == 3 - z * p` from
`w + z * p == 3`), but it does not substitute it into a product, multiply out and collect the
multiples of `p` by itself. You write the regrouped form; the verifier checks that one line, using
the `requires`, and afterwards knows it. Then `ModAddMul(c, k, p)` at the same `k` finishes. In the
exercise the equation is the certificate, and the term is `t`, which you regroup as `a` plus a
multiple of `m`. Placeholders: `w: int, z: int, p: int` with `p > 0`, with `w + z * p == 3` given; the goal is
`(w * w) % p == 9 % p`.

| Experiment | Verifier |
|---|---|
| probe `assert w == 3 - z * p;` | ✓ known |
| probe `assert w * w == 9 + (z * z * p + 6 * z) * p;` | ✗ out of resource `lemma R2_regroup_with_requires(w: int, z: int, p: int)` |
| off R2 `assert w * w == 9 + (z * z * p - 6 * z) * p;` | ✗ out of resource `lemma R2_regroup_with_requires(w: int, z: int, p: int)` |
| off R2 `ModAddMul(9, z * z * p - 6 * z, p);` | ✗ out of resource `lemma R2_regroup_with_requires(w: int, z: int, p: int)` |

The second probe has the wrong `k` (`+ 6 * z`), and inside a lemma with an `ensures` it runs out
of resource like a missing step does: it tells you nothing about `k`. Test a `k` in a scratch lemma
with the same `requires` and no `ensures` (guide lemma `R2_test_k`). There a right `k` verifies and
a wrong one gives "assertion might not hold":

| Experiment | Verifier |
|---|---|
| probe `assert w * w - 9 == (z * z * p - 6 * z) * p;` | ✓ known |
| probe `assert w * w - 9 == (z * z * p + 6 * z) * p;` | ✗ assertion `assert w * w - 9 == (z * z * p + 6 * z) * p;` |

### One helper, two calls

**R3 · a lemma called twice with its parameters' roles swapped** changes the **context** twice.
A lemma's `ensures` holds for every argument list that meets its `requires`, so `PlusOne(q, p)`
gives `(q * p + q) % q == 0`, the mirror image of what `PlusOne(p, q)` gives. The verifier matches
`q * p` with the goal's `p * q` by itself. One call proves only its own half: the other half runs
out of resource. In the exercise each helper is stated once, on its own parameters, and called once
for `m` and once for `n`: swap every pair that plays a role, `(a, m, u)` with `(b, n, v)`.
Placeholders: `p: int, q: int` with `p > 0 && q > 0`; the guide's helper `PlusOne(a, b)` proves `(a * b + a) % a == 0` for
`a > 0`.

| Experiment | Verifier |
|---|---|
| off R3 `PlusOne(p, q);` | ✗ out of resource `lemma R3_swapped_roles(p: int, q: int)` |
| probe `assert (p * q + q) % q == 0;` | ✗ out of resource `lemma R3_swapped_roles(p: int, q: int)` |
| probe `assert (q * p + q) % q == (p * q + q) % q;` | ✓ known |
| off R3 `PlusOne(q, p);` | ✗ out of resource `lemma R3_swapped_roles(p: int, q: int)` |

The first probe sits between the two calls: after `PlusOne(p, q)` only the first half is known.

`Crt2` uses the entries in this order: R1 for `x := t % (m * n)` and the helper "remainder by a
product", R2 for the helper "the combination", R3 for calling each helper once per modulus. There
is no worked combination in the guide: the exercise itself is that combination.

## Traps

- **"Out of resource" is the expected first error in this topic** once the method has a
  candidate (the empty stub first reports `x` uninitialized). It does not mean the statement is
  false: the verifier gave up. The fix is one nonlinear fact per lemma, a case split, or a
  regrouping `assert`. Here: the body with only `t` and `x` runs out of resource on `Crt2`, and so
  does the body with any one of the four helper calls missing.
- **"Could not be proved" does not mean false** either. It means the verifier found no proof with
  what it knows: look for the missing fact.
- **Several multiples work, and the assert makes them robust.** In the step-4 helper, `ModAddMul`
  at `(b - a) * u` or at `-a * u + b * u` verifies with the call alone; the same number written
  `b * u - a * u` or `u * (b - a)` runs out of resource without the regrouping `assert`, and
  verifies with it. In the step-3 helper, `(t / (m * n)) * n` and `n * (t / (m * n))` both work.
  No multiple is the unique answer.
- **A wrong multiple runs out of resource**, even with its `assert`, because the helper also has an
  `ensures`. Test it in a scratch lemma with the same `requires` and no `ensures` (R2): a wrong `k`
  there gives "assertion might not hold".
- **Swap every role in the second call.** Swapping `(a, m)` with `(b, n)` but keeping `u, v` in
  place asks for the certificate `n * u + m * v == 1`, which is not known: `Crt2` runs out of
  resource.
- **`x := t` fails the bound.** `t` can be negative or `>= m * n`: "a postcondition could not be
  proved on this return path". `t % (m * n)` is in range with no step (R1).
- **Euclidean, not truncating.** `-7 % 3 == 2` and `-7 / 3 == -3` in Dafny; C, Java and Rust give
  `-1` and `-2`. That is why `t % (m * n)` is a valid answer even when `t < 0`.
- **A positive divisor in every `requires`.** Each `%` here has `m > 0` and `n > 0` (so
  `m * n > 0`) in scope, and every toolkit call must prove `m > 0` at its arguments. Your helpers
  need those `requires` too.
- **No standard library.** `import opened Std.Arithmetic.DivMod` gives "module Std does not exist"
  under the checker's flags. The toolkit is GIVEN below the header, under a banner naming the
  problem that proved it.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a value in `0 .. m * n - 1` | `t % (m * n)`: the bound is known for `m, n > 0` | R1 |
| `(t % (m * n)) % m == t % m` | one `ModAddMul(t % (m * n), k, m);` with `t - t % (m * n) == k * m` | R1 |
| use a `requires` equation inside a product | `assert e == c + k * p;` (the verifier checks it with the `requires`) | R2 |
| `e % p == c % p` once `e == c + k * p` is known | `ModAddMul(c, k, p);` at the same `k` | R2 |
| check a multiple you chose | a scratch lemma, same `requires`, no `ensures`: `assert e - c == k * p;` | R2 |
| the same fact for the other modulus | call the helper again with every role swapped | R3 |
| keep a proof inside the limit | one helper lemma per remainder fact, called from the method | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
