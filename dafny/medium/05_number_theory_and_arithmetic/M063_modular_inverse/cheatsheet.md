# M063 · Modular inverse: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method or lemma **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, lemmas, `requires`/`ensures`, `if`, `assert`, `var`, an
`exists` goal proved by giving its witness. From M060: what the verifier knows about `/` and `%`,
a lemma call at chosen arguments, the decomposition `assert e == t + k * m;`. From E088: the
`Divides` predicate and `DividesLinear`. **New here:** calling a method that has a contract
(the GIVEN `ExtGcd`), returning an `Option`, proving a `forall` goal with a forall statement, a
remainder written as a combination of the two numbers, what `d >= 2` rules out, replacing
`x` by `x % m` with one toolkit call, and one helper lemma per case (W1).

**Symbols.** `m >= 2` is the modulus. An *inverse* of `a` modulo `m` is an integer `x` with
`(a * x) % m == 1`. `Divides(d, n)` means `n == d * k` for some integer `k`. `g` is the gcd of `a`
and `m` (the greatest common divisor: `g > 0` divides both, and every common divisor divides it).
A *Bezout certificate* for `g` is a pair `u, v` with `a * u + m * v == g`; the GIVEN
`ExtGcd(a, m)` returns `g, u, v`. Integers only: no `real` anywhere.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M063` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| Verification out of resource (L) | the verifier gave up on `L` within the resource limit. The statement may well be true: typically it would have to invent a multiple, a coefficient or a regrouping. The error points at the name, not at a line | the toolkit call or `DividesLinear` call with the right arguments (R4, R6); the helper call in a forall statement's body (R3); move a case into its own helper lemma (W1) |
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what is known at the end of that path does not imply that `ensures`. With an `Option` result, only the `ensures` of the constructor you assigned is a real goal (R2) | the missing call; or the right value in `Some(…)` |
| possible violation of postcondition of forall statement | the body of a forall statement does not prove its `ensures` for an arbitrary value of the bound variable. In this exercise and its guide an empty or wrong body gives "out of resource" on the enclosing lemma or method instead (R3, W1) | call the one-value helper lemma in the body (R3, W1) |
| a precondition for this call could not be proved (+ related location: the `requires`) | at the arguments you passed, the called method's or lemma's `requires` is not known | other arguments (R1) |
| assertion might not hold | the asserted fact is not known there. For a decomposition `assert`, usually the multiple is wrong | recheck the algebra |
| value of expression (of type '`Option<int>`') is not known to be an instance of type '`Option<nat>`' | the value inside `Some(…)` might be negative, and the result type is `Option<nat>` | normalize it with `% m` first: `0 <= e % m` is known |
| out-parameter 'r', which is subject to definite-assignment rules, might be uninitialized at this return point | some path never assigns `r` | assign `r` on every branch |
| in a lemma, calls are allowed only to lemmas | a lemma called a method (here `ExtGcd`) | call the method in `ModInverse`, and pass its results to your lemmas |

---

## Part 1 · `ModInverse`

Statement: for `m >= 2`, return `Some(i)` with `i < m` and `(a * i) % m == 1`, or `None`, and then
`(a * x) % m != 1` for every integer `x`. Dafny's `%` is Euclidean: `x % m` is in `0 .. m - 1`
even for negative `x` (`-7 / 3 == -3`, `-7 % 3 == 2`), unlike C's truncating `%` (`-2`, `-1`). The
GIVEN `ExtGcd(a, m)` decides the case: `g == 1` gives an inverse from the certificate, and
`g >= 2` rules every inverse out.

### Calling a method with a contract

**R1 · `var lo, hi := Around(n, 3);`** changes the **context**: the called method's `ensures`, at
the arguments you passed and about the results, becomes known, after its `requires` at those
arguments is proved (a goal). The method's body is invisible to the caller. `ExtGcd` works the
same way: after `var g, u, v := ExtGcd(a, m);` you know `g > 0`, `Divides(g, a)`,
`Divides(g, m)`, `a * u + m * v == g` and the "greatest" clause, nothing more. Only methods may
call methods: a lemma that calls `ExtGcd` is rejected ("in a lemma, calls are allowed only to
lemmas"). Placeholders: `Around(n, w)` returns an interval `[lo, hi]` with `lo <= n <= hi` and
`hi - lo <= 2 * w`, and requires `w >= 0`; its body is `lo, hi := n - w, n + w;`.

| Experiment | Verifier |
|---|---|
| probe `assert lo <= n <= hi;` | ✓ known |
| probe `assert hi - lo <= 6;` | ✓ known |
| probe `assert lo == n - 3;` | ✗ assertion `assert lo == n - 3;` |
| probe `var a, b := Around(n, -1);` | ✗ precondition `requires w >= 0` |

The third probe is true of the body, but the caller sees only the contract, and `lo == n - 1`
would satisfy it too.

### An `Option` result

**R2 · `r := Just(e)` / `r := Nothing`** changes the **goal list**. Against the `ensures`
`r.Just? ==> P(r.get)` and `r.Nothing? ==> Q`, a path that assigns `Just(e)` has the goal `P(e)`
and the second clause holds trivially; a path that assigns `Nothing` has the goal `Q`. The
exercise's `Option<T>` is the same shape: `None | Some(value: T)`, tested with `r.Some?` and
`r.None?`, read with `r.value`. Its result type is `Option<nat>`, so `r := Some(e);` also adds the
goal `e >= 0`.
Placeholders: `Maybe<T> = Nothing | Just(get: T)`; `R2_option(n)` halves an even `n` and returns
`Nothing` for an odd one.

| Experiment | Verifier |
|---|---|
| probe `assert r.get == n / 2;` | ✓ known |
| probe `assert !r.Nothing?;` | ✓ known |
| probe `r := Just(n);` | ✗ postcondition `ensures r.Just? ==> 2 * r.get == n` |

The last probe sits on the odd path, after `r := Nothing;`: assigning `Just(n)` there makes the
`Just` clause a goal, about `n`, and it fails.

### A forall statement

**R3 · `forall k: int ensures P(k) { L(k); }`** changes the **context**: after it,
`forall k :: P(k)` is known. Its body is proved once, for an arbitrary `k`, so a lemma about one
`k` is lifted to every `k`. Before the statement the verifier cannot prove even one instance:
the first probe runs out of resource, which means it gave up, not that the fact is false. In the
exercise
the second `ensures` is such a `forall` over `x`, and the body calls your one-`x` helper.
Placeholders: `a: int`, `m > 0`; the lifted lemma is the toolkit's `ModAddMul(a, k, m)`.

| Experiment | Verifier |
|---|---|
| probe `assert (a + 3 * m) % m == a % m;` | ✗ out of resource `lemma R3_forall(a: int, m: int)` |
| off R3 `ModAddMul(a, k, m);` | ✗ out of resource `lemma R3_forall(a: int, m: int)` |
| probe `assert (a + 5 * m) % m == a % m;` | ✓ known |

The first probe sits before the forall statement, the last after it.

### A remainder as a combination

**R4 · `DividesLinear(d, n, m, 1, -(n / m));`** changes the **context**. `n % m` is
`n - (n / m) * m`, that is `n * 1 + m * (-(n / m))`: a combination of `n` and `m`. So a common
divisor `d` of `n` and `m` divides `n % m`. The verifier checks that the combination equals
`n % m` by itself (the probe), but it never invents the coefficients: without the call, the
`exists` inside `Divides` has no witness. In the exercise the remainder is that of a product
`a * x`, not of `a`, so the coefficients are yours to work out. Placeholders: `d n: int`, `m > 0`,
with `Divides(d, n)` and `Divides(d, m)` given.

| Experiment | Verifier |
|---|---|
| probe `assert n * 1 + m * (-(n / m)) == n % m;` | ✓ known |
| off R4 `DividesLinear(d, n, m, 1, -(n / m));` | ✗ postcondition `ensures Divides(d, n % m)` |

### What `d >= 2` rules out

**R5 · `requires d >= 2 && Divides(d, e)`** changes the **context**: the verifier rules out
`e == 1` and `e == -1` by itself (`d * k == 1` has no integer solution `k` once `d >= 2`). No step
is needed. Other values stay possible: `d` might be `3`. So once R4's kind of call has put
"`g` divides this remainder" in context, `g >= 2` finishes the case. Placeholders: `d e: int`.

| Experiment | Verifier |
|---|---|
| probe `assert e != 1;` | ✓ known |
| probe `assert e != -1;` | ✓ known |
| probe `assert e != 3;` | ✗ assertion `assert e != 3;` |

### Replacing `x` by `x % m`

**R6 · `ModAddMul(x % m + y, x / m, m);`** changes the **context** to
`(x % m + y + (x / m) * m) % m == (x % m + y) % m`. The verifier sees by itself that
`x % m + y + (x / m) * m` is `x + y` (the second probe), so `x` may be replaced by `x % m`
inside the sum. It never picks the multiple: that is the call's argument. In the exercise the
term is a product, `a * (u % m)`, and the multiple comes from both `u / m` and the certificate.
More than one call works there (Traps). Placeholders: `x y: int`, `m > 0`.

| Experiment | Verifier |
|---|---|
| probe `assert 0 <= x % m < m;` | ✓ known |
| probe `assert x % m + y + (x / m) * m == x + y;` | ✓ known |
| off R6 `ModAddMul(x % m + y, x / m, m);` | ✗ out of resource `lemma R6_normalize(x: int, y: int, m: int)` |

### Worked combination

**W1 · R1 + R2 + R6 + R3, one helper lemma per case.** `W1_shift(a, m)` calls the guide's
`Pick(a, m)` (R1), branches on the `d` it returns, and assigns `Just(t % m)` or `Nothing` (R2).
Each branch is closed by ONE call: the `d == 1` branch calls R6's lemma `R6_normalize(t, a, m)`,
which turns the contract's `(a + t) % m == 0` into the same fact about `t % m`; the `d >= 2`
branch proves `forall k :: (a + k * m) % m != 1` with a forall statement (R3) whose body calls
the one-`k` helper `W1_at`. `W1_at` holds the two calls: `ModAddMul` shifts `a + k * m` back to
`a`, R4's call puts "`d` divides `a % m`" in context, and R5 rules out 1. The probes show what
the call and the branch put in context. On these objects the same calls written inline in the
method also verify; in the exercise they run out of resource (SKELETON checkpoint), which is why
its SKELETON asks for one helper lemma per case. Placeholders: `a: nat`, `m >= 2`; `Pick(a, m)`
returns some common divisor `d >= 1` of `a` and `m` (not the greatest: its body returns 1) and a
shift `t` with `(a + t) % m == 0` when `d == 1`.

| Experiment | Verifier |
|---|---|
| off W1 `ModAddMul(a, k, m);` | ✗ out of resource `lemma W1_at(a: int, m: int, d: int, k: int)` |
| off W1 `DividesLinear(d, a, m, 1, -(a / m));` | ✗ out of resource `lemma W1_at(a: int, m: int, d: int, k: int)` |
| probe `assert (a + t) % m == 0;` | ✓ known |
| off W1 `R6_normalize(t, a, m);` | ✗ out of resource `method W1_shift(a: nat, m: nat) returns (r: Maybe<nat>)` |
| probe `assert d >= 2;` | ✓ known |
| off W1 `W1_at(a, m, d, k);` | ✗ out of resource `method W1_shift(a: nat, m: nat) returns (r: Maybe<nat>)` |

`ModInverse` uses the entries in W1's order: R1 for the call, R2 for the two branches, R6 in the
`g == 1` branch, and R3 with R4 and R5 in the other, each case in its own helper lemma (W1).

## Traps

- **"Out of resource" is the expected first error in this topic.** It does not mean the statement
  is false: the verifier gave up. The fix is one nonlinear fact per lemma, a case split, or a
  regrouping `assert`. Here: written inline in `ModInverse`, a correct proof (the two calls and
  the forall statement) still runs out of resource; one helper lemma per case verifies.
- **"Could not be proved" does not mean false** either. It means the verifier found no proof with
  what it knows: look for the missing fact.
- **Several answers work in the `g == 1` case.** `ModAddMul(1, k, m)` with `k` the multiple in
  `a * (u % m) == 1 + k * m` verifies with no other line. So does
  `ModAddMul(a * (u % m), k2, m)` with the multiple `k2` that turns `a * (u % m)` back into
  `a * u + m * v`, once you add that sum as a decomposition `assert`. Neither the multiple nor
  the first argument is unique.
- **A wrong multiple runs out of resource.** The call proves a true fact about another term, so
  the goal stays unproved, and Dafny reports "out of resource" on the helper, not a wrong
  argument. Name the multiple and add the decomposition `assert a * (u % m) == 1 + k * m;`:
  a wrong `k` then gives "assertion might not hold" on that line.
- **`Some(u)` is not `Some(u % m)`.** The certificate's `u` may be negative or `>= m`.
  `Some(u)` fails `r.value < m` and the `nat` constraint of `Option<nat>`. `u % m` is in
  `0 .. m - 1` with no step (R6's first probe).
- **Euclidean, not truncating.** `-7 % 3 == 2` and `-7 / 3 == -3` in Dafny; C, Java and Rust give
  `-1` and `-2`. That is why `u % m` is a valid answer even when `u < 0`.
- **A positive divisor in every `requires`.** Each `%` here has `m >= 2` (so `m > 0`) in scope, and
  every toolkit call must prove `m > 0` at its arguments.
- **A lemma cannot call `ExtGcd`.** It is a method ("in a lemma, calls are allowed only to
  lemmas"). Call it in `ModInverse` and pass `g`, `u`, `v` to your helpers.
- **Shadowing.** The second `ensures` binds its own `x`. Name `ExtGcd`'s results something else
  (`u`, `v`) so the forall statement's `x` is not confused with the certificate.
- **No standard library.** `import opened Std.Arithmetic.DivMod` gives "module Std does not exist"
  under the checker's flags. The toolkit, `DividesLinear` and `ExtGcd` are GIVEN below the spec,
  each under a banner naming the problem that proved it.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| use a method's results | `var g, u, v := ExtGcd(a, m);`: its `ensures` become known, its body stays hidden | R1 |
| return "found" / "not found" | `r := Some(e);` / `r := None;`: only that constructor's `ensures` is a goal | R2 |
| a `forall x :: P(x)` goal | `forall x: int ensures P(x) { Helper(…, x); }` with a one-`x` helper lemma | R3 |
| "d divides the remainder n % m" | `DividesLinear(d, n, m, 1, -(n / m));` (coefficients: n * 1 + m * (-(n / m))) | R4 |
| rule out a remainder of 1 | `d >= 2` and `Divides(d, e)` in context: nothing else | R5 |
| replace x by x % m under % | one `ModAddMul(term, multiple, m);`, the multiple chosen by hand | R6 |
| check a multiple you chose | `var k := …; assert e == t + k * m;` (a wrong `k`: "assertion might not hold") | M060 R4 |
| a value in `0 .. m - 1` | `e % m`: `0 <= e % m < m` is known for `m > 0` | R6 |
| keep a proof inside the limit | one helper lemma per case, called from the method | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
