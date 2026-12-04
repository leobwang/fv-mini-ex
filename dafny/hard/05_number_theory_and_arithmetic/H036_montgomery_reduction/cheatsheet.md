# H036 · Montgomery reduction (REDC): cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma or method **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, lemmas, `requires`/`ensures`, `if`, `assert`, lemma and method
calls, `var x :| P(x);`. From division_is_unique (M060): what the verifier knows about `/` and `%`,
and the toolkit `MulLe`, `DivModUnique`, `ModAddMul`. From crt_uniqueness (M065): `Divides`, a
witness `assert`, Euclid's lemma from a Bezout certificate, and a helper lemma for a busy
context. **New here:** turning "a multiple of `d`" into a remainder, exact division in a method,
a lemma call before the assignment it is about, a nonlinear bound at chosen `MulLe` arguments, a
method call whose `requires` is nonlinear, and a quotient of a `%` hypothesis as a certificate
term.

**Symbols.** Integers only: no `real` anywhere. `N > 0` is the modulus and `R > 0` the *radix*;
in hardware `R = 2^k`, so `% R` keeps the low `k` bits and `/ R` shifts right by `k`. `Np`
("N prime") satisfies `(N * Np) % R == R - 1`: `N * Np` is `-1` mod `R`. The *Montgomery form* of
`x` is `x * R` mod `N`. **REDC** (Montgomery 1985) takes `T` in `0 .. N * R - 1` and returns `t` in
`0 .. N - 1` with `(t * R) % N == T % N`, i.e. `t` is `T` divided by `R` mod `N`, using only
`% R`, `/ R` and one subtraction:

```
m := ((T % R) * Np) % R      // T + m * N is then a multiple of R
t := (T + m * N) / R         // an exact division; t < 2 * N
if t >= N { t := t - N; }
```

`MontMul(a, b)` is `Redc(a * b)`: `c` with `(c * R) % N == (a * b) % N`, so `c` is `a * b`
divided by `R` mod `N`, not `a * b` mod `N`. Fed two Montgomery forms, it returns the Montgomery
form of their product.
`RCancel` says `x -> x * R mod N` is one-to-one on `0 .. N - 1`, so the form loses nothing.
`Divides(d, n)` means `n == d * k` for some integer `k` (an `exists`, not `n % d == 0`). `%` is
Dafny's Euclidean remainder, in `0 .. m - 1` for `m > 0` even when `x < 0` (`-7 % 3 == 2`,
`-7 / 3 == -3`; C, Java and Rust give `-1` and `-2`).

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails) |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny H036` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| Verification out of resource (L) | the verifier gave up on `L` within the resource limit. The statement may well be true. In a method, `L` is checked as ONE unit, so the error names the method, never the missing fact | add the next step of the SKELETON; move a nonlinear fact into a lemma of its own (R4); write an equation it does not look for (R2) |
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what is known at the end of that path does not imply that `ensures` | the missing call or witness `assert` (R4, R6) |
| a precondition for this call could not be proved (+ related location: the `requires`) | at the arguments you passed, the callee's `requires` is not known | the step that makes it known, before the call; check the arguments (R1) |
| assertion might not hold | the asserted fact is not known there. For a decomposition or certificate `assert`, usually a term is wrong | redo the algebra on paper; test the term on its own |
| out-parameter 't', which is subject to definite-assignment rules, might be uninitialized | a path of the method never assigns `t` | assign it on every path (the stub's empty body) |

---

## Part 1 · `Redc`

Statement: for `N, R > 0`, `0 <= T < N * R` and `(N * Np) % R == R - 1`, return `t` in
`0 .. N - 1` with `(t * R) % N == T % N`, and `t` equal to `u = (T + m * N) / R` or to `u - N`
(that second `ensures` pins the output to REDC's; the code gives it with no extra step). On paper:
write `r = T % R`. Then
`m * N ≡ r * Np * N ≡ -r ≡ -T (mod R)`, so `R` divides `T + m * N` (milestone `RedcDivisible`);
`T + m * N < N * R + R * N`, so `t < 2 * N` (`RedcBound`); `t * R == T + m * N` is `T` plus a
multiple of `N`, so `t * R ≡ T (mod N)`; and subtracting `N` from `t` changes `t * R` by a
multiple of `N` (`ShiftCong`).

### A multiple, as a remainder

**R1 · `DivModUnique(e, d, w, 0);`** changes the **context**: `e % d == 0` (and `e / d == w`)
become known. "`e` is `w` times `d`" is an equation; the verifier never turns it into a remainder
by itself, so without the call the lemma runs out of resource. The call's `requires`
`e == w * d + 0` becomes a goal. The verifier proves it by itself when `w` is right: it multiplies
out and uses `x == (x / d) * d + x % d` (the first probe). It never invents `w`. A wrong `w`
asserted on its own is usually reported on that `assert` (the second probe), which is the way to
test a `w`; some wrong `w` (in `RedcDivisible`, one off by 1) give out of resource instead. The
`assert` is optional: with the right `w` the call alone verifies. In `RedcDivisible`, `w` is built
from three quotients by `R` (R6), and the `requires` gives the remainder of `N * Np`.
Placeholders: `x % d == 1`, so `x * y - y` is `(x / d) * y` times `d`.

| Experiment | Verifier |
|---|---|
| probe `assert x * y - y == ((x / d) * y) * d;` | ✓ known |
| probe `assert x * y - y == ((x / d) * y + 1) * d;` | ✗ unknown |
| off R1 `DivModUnique(x * y - y, d, (x / d) * y, 0);` | ✗ out of resource `lemma R1_multiple` |

### Exact division

**R2 · `t := x / d;` then `assert t * d == x;`** changes the **context**. With `x % d == 0` the
division is exact, and in a small context the verifier knows `(x / d) * d == x` by itself (the
probe lemma). When the goals are nonlinear, here a bound on `t` and a remainder of a product with
`t` in it, it does not look for that equation unless you ask: without the `assert` the method runs
out of resource. The `assert` itself it proves by itself. (Even a probe of the decomposition
`x == (x / d) * d + x % d`, written inside that method, runs out of resource.) `Redc` is such a
busy method: write `t * R == T + m * N` as an `assert` right after the division. Placeholders:
`d, n > 0`, `0 <= x < n * d`, `x % d == 0`, and `(x * y) % n == 1`.

| Experiment | Verifier |
|---|---|
| off R2 `assert t * d == x;` | ✗ out of resource `method R2_exact` |
| probe `lemma R2_small(x: int, d: int) requires d > 0 && x % d == 0 ensures (x / d) * d == x { }` | ✓ known |

### The conditional subtraction

**R3 · a lemma call before an assignment** changes the **context** with a fact about the value the
variable holds BEFORE the assignment. `Fwd(z, n)` says `(z + n) % n == z % n`: it is about
`z + n`, the value `z` is about to take. After `z := z + n;` the fact still holds, because it is
about values, not names, so the remainder of the new `z` is known (the probe). Without the call
the method runs out of resource: `(z + n) % n == z % n` for a symbolic `n` is not known by itself.
Written after the assignment, the call has to name the old value; at the new `z` it states a fact
about a different number. In `Redc`, `ShiftCong` plays `Fwd`'s part for `t := t - N`.
Placeholders: `n > 0`, any `y`; a negative `y` gets `n` added once.

| Experiment | Verifier |
|---|---|
| off R3 `Fwd(z, n);` | ✗ out of resource `method R3_fix` |
| probe `assert z % n == y % n;` | ✓ known |

### A nonlinear bound, in a lemma of its own

**R4 · `MulLe(x + 1, n, d);`** changes the **context**: the one product inequality `a * c <= b * c`
at the `a, b, c` you choose. The arguments need not appear in the goal as written: here the strict
`x < n` is used as `x + 1 <= n`, and the verifier multiplies out `(x + 1) * d` and does the linear
rest by itself. The plain `MulLe(x, n, d)` instead runs out of resource. In a lemma of its own the
bound needs one call; in `Redc` the same bound would sit in a busy context, so `RedcBound` is a
lemma that `Redc` calls. Placeholders: `d > 0`, `0 <= x < n`.

| Experiment | Verifier |
|---|---|
| off R4 `MulLe(x + 1, n, d);` | ✗ postcondition `ensures x * d + d <= n * d` |

`Redc` uses the entries in the SKELETON's order: `RedcDivisible` (R1), the division and its
`assert` (R2), `RedcBound` (R4), one GIVEN `ModAddMul` call for `t * R` versus `T`, and
`ShiftCong` before the subtraction (R3). Each missing step gives the same "Verification out of
resource (Redc)", so add them in order.

## Part 2 · `MontMul`

Statement: for `0 < N < R`, `0 <= a, b < N` and the same `Np`, return `c` in `0 .. N - 1` with
`(c * R) % N == (a * b) % N`. On paper: `a * b < N * N <= N * R`, so `Redc(a * b)` is allowed,
and its `ensures` at `T = a * b` is exactly this one.

### A method call whose requires is nonlinear

**R5 · a method call `t := Quot(e, d);`** changes the **goal list**: `Quot`'s `requires` at `e` and
`d` is a goal at the call, and afterwards `Quot`'s `ensures` at those arguments are known. Its body
is never seen. A nonlinear `requires` is not found by itself: a lemma call before the method call
supplies it (here R1's lemma). Without it, the error is not a precondition error but "out of
resource", because the verifier gave up searching. In `MontMul`, the call is `Redc` at `a * b`,
and the lemma is `ProductFits` (one `MulLe` call, R4). Placeholders: `d > 0`, `x % d == 1`, and the
method `Quot(e, d)`, which requires `e % d == 0` and ensures `t * d == e`.

| Experiment | Verifier |
|---|---|
| off R5 `R1_multiple(x, y, d);` | ✗ out of resource `method R5_call` |

## Part 3 · `RCancel`

Statement: with the same `N`, `R`, `Np`, two numbers `x`, `y` in `0 .. N - 1` with
`(x * R) % N == (y * R) % N` are equal. On paper: `N` divides `x * R - y * R = R * (x - y)`. From
`N * Np == q * R + R - 1` with `q = (N * Np) / R` comes the certificate
`N * (-Np) + R * (q + 1) == 1`, so `N` and `R` are coprime, and Euclid's lemma gives `N | x - y`.
The only multiple of `N` strictly between `-N` and `N` is `0`.

### A quotient as a term

**R6 · `assert 3 == x * 1 + d * (-(x / d));`** (a witness `assert`) changes the **goal**: the
`exists` goal now has a witness, and the `exists` follows. `x % d == 3` in the `requires` means
`x == (x / d) * d + 3` is known (the first probe), so `x / d` is a term you may use in a witness or
a certificate. The verifier never invents it: you write it. The same holds for a remainder in the
`requires` that is not a literal (`R - 1`): the quotient is still a term. And the last probe: a
multiple of `n` strictly between `-n` and `n` is `0`, by itself, when `n` is ONE factor (compare
crt_uniqueness, where `m * n` needed regrouping). In `RCancel`, the quotients appear twice: the
witness for "`N` divides `R * (x - y)`" uses the quotients of `x * R` and `y * R` by `N`, and the
certificate for `EuclidLemma` uses the quotient of `N * Np` by `R`. Placeholders:
`Combo(p, a, b)` says `p == a * i + b * j` for some integers `i, j`; `d > 0`, `x % d == 3`.

| Experiment | Verifier |
|---|---|
| probe `assert x == (x / d) * d + 3;` | ✓ known |
| off R6 `assert 3 == x * 1 + d * (-(x / d));` | ✗ postcondition `ensures Combo(3, x, d)` |
| probe `lemma R6_small_multiple(z: int, n: int, k: int) requires n > 0 && -n < z < n && z == n * k ensures z == 0 { }` | ✓ known |

In `RCancel` a wrong witness or a wrong certificate term gives only "Verification out of resource
(RCancel)". To test a certificate, assert it as the only line of the body: a wrong one then gives
"assertion might not hold" on it.

## Traps

- **"Out of resource" is the expected first error in this topic.** It does not mean the statement
  is false: the verifier gave up. The fix is one nonlinear fact per lemma, a case split, or a
  regrouping `assert`. Here every milestone with an empty body, and every missing step of `Redc`,
  `MontMul` and `RCancel`, gives it.
- **In a method the error names the method, not the step.** `Redc` is verified as one unit, so
  without `RedcDivisible`, the `assert` after the division, `RedcBound`, `ModAddMul` or
  `ShiftCong`, the message is the same. Intermediate `assert`s do not split it. Add the steps in
  the SKELETON's order.
- **True facts can still need an `assert`** (R2). `t * R == T + m * N` follows from the remainder
  `0`, and the verifier proves it when asked; unasked, `Redc` runs out of resource.
- **`ShiftCong` is about the value before the subtraction** (R3). Called before `t := t - N` at
  `t`, or after it at `t + N`, it works; called after it at `t`, it states a fact about the wrong
  number and `Redc` runs out of resource.
- **More `MulLe` calls are not safer.** In `ProductFits`, one call verifies (`MulLe(b, R, a)`, and
  also `MulLe(a, N, b)`), while `MulLe(a, N, b)` plus a second `MulLe(b, R, N)` runs out of
  resource: an extra fact can cost the verifier its search.
- **Several answers work.** `RedcBound` before or after the division; `ShiftCong` before the
  subtraction at `t` or after it at `t + N`; either one-call `ProductFits`. What matters is which
  facts each step gives, not the exact form.
- **Test a term on its own.** A wrong `w` in `RedcDivisible` usually gives "assertion might not
  hold" on its `assert`, but some (one off by 1, say) give out of resource; with no `assert`, a
  wrong `w` gives "a precondition for this call could not be proved" at `DivModUnique`, or out of
  resource. A wrong certificate in `RCancel` gives only out of resource, unless it is the only
  line of the body.
- **The second `ensures` of `Redc` is what forces REDC.** Without it, the body
  `t := (T * ((N * Np) / R + 1)) % N` (a `% N` of a large product, no division by `R`), with one
  `assert` and one `ModAddMul` call, would meet the spec. With it, that body runs out of
  resource: `t` must be `(T + m * N) / R` or that minus `N`.
- **Euclidean, not truncating.** `-7 % 3 == 2` and `-7 / 3 == -3` in Dafny; C, Java and Rust give
  `-1` and `-2`. `Np` may be negative and `x - y` is often negative; the quotient decompositions
  still hold with `0 <= x % m < m`, so no sign split is needed.
- **A positive divisor in every `requires`.** Every `%` and `/` here has `N > 0` or `R > 0` in
  scope; a helper of yours that mentions `e % R` needs `R > 0` in its own `requires`, or the
  expression is itself an error ("possible division by zero").
- **`Divides` is an `exists`, not `%`.** `EuclidLemma` needs `Divides(N, R * (x - y))`, which
  needs a witness term; it does not follow from the equal remainders without one.
- **No standard library.** `import opened Std.Arithmetic.DivMod` gives "module Std does not exist"
  under the checker's flags. The toolkit is GIVEN below a `// GIVEN (proved in division_is_unique)`
  banner, and `EuclidLemma` below `// GIVEN (proved in crt_uniqueness)`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** It means the verifier found no proof with what it
  knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| `e % d == 0` from `e == w * d` | `DivModUnique(e, d, w, 0);` with `w` written out | R1 |
| test a decomposition term `w` | `assert e == w * d;` on its own: a wrong `w` usually gives "assertion might not hold", sometimes out of resource | R1 |
| use `t * d == x` after `t := x / d` with `x % d == 0` | `assert t * d == x;` right after the division | R2 |
| keep a remainder fact across `t := t - N` | call the lemma about `t - N` before the assignment | R3 |
| a product bound `a * c <= b * c` | `MulLe(a, b, c);`, for a strict `x < n` use `x + 1` | R4 |
| a nonlinear bound in a busy method | a lemma of its own with one `MulLe`, called there | R4 |
| a method call with a nonlinear `requires` | a lemma call just before it that gives the `requires` | R5 |
| a witness or certificate from `e % d == c` | `e / d` is a term: `e == (e / d) * d + c` is known | R6 |
| "a multiple of `n` strictly between `-n` and `n` is 0" | known by itself when `n` is one factor | R6 |
| `(a + k * m) % m == a % m` | `ModAddMul(a, k, m);` (GIVEN) | M060 |
| `m` divides `k`, from `m` divides `n * k` and `m * u + n * v == 1` | `EuclidLemma(m, n, u, v, k);` (GIVEN) | M065 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
