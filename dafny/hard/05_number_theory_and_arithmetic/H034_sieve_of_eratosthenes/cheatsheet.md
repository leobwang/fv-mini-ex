# H034 · Sieve of Eratosthenes: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas, `requires`/`ensures`, `if`, `assert`, `exists`, sequences
`s[i]` and `|s|`, compiled `function`s, a forall statement `forall k | R(k) ensures P(k) { … }`.
From M060: what the verifier knows about `/` and `%`, a lemma call at chosen arguments, and the
GIVEN toolkit `MulLe`, `DivModUnique`, `ModAddMul`. From trial_division: `SqrtCutoff`.
**New here:** a lemma that follows a frozen recursive function (`decreases`,
`{:induction false}`, the recursive call), the sequence update `s[j := v]`, generalizing a
recursion into an invariant, naming a witness with `:|`, and lifting a one-position lemma to all
positions.

**Symbols.** Integers only (`int`/`nat`): no `real` anywhere. `IsPrime(n)`: `n >= 2` and no `d`
with `2 <= d < n` has `n % d == 0` (this topic's shared ghost predicate). `%` is Dafny's
Euclidean remainder: for a divisor `m > 0`, `x % m` is in `0 .. m - 1`, also for negative `x`
(`-7 / 3 == -3`, `-7 % 3 == 2`, where C gives `-2` and `-1`). `marks: seq<bool>`: `marks[k]` means
"k is still a candidate". `Cross(marks, p, j)` sets positions `j, j + p, j + 2p, …` to `false`.
`SieveFrom(marks, p)`: while `p * p < |marks|`, cross out from `p * p` in steps of `p` when
`marks[p]` is still true, then go on at `p + 1`. `Sieve(n)` starts at `p = 2` from the mask
`seq(n + 1, k => k >= 2)` (positions `0 .. n`, true exactly from 2 on). `Inv(marks, p)`: your
invariant, the state of the marks when `SieveFrom` reaches `p`.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny H034` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| Verification out of resource (L) | the verifier gave up on `L` within the resource limit. The statement may well be true: typically it would have to pick a multiple, a quotient or a nonlinear fact. The error points at the name, not at a line | the toolkit or `MulLe` call with the right arguments (R2, R4, R6); move a case into a helper lemma of its own |
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what is known at the end of that path does not imply that `ensures`. In a lemma that follows a recursion, usually the induction hypothesis is missing | the recursive call (R1, R3); or a stronger `requires` (R3) |
| possible violation of postcondition of forall statement | the body of a forall statement does not prove its `ensures` for an arbitrary value of the bound variable | call the one-position lemma in the body (W1); add the missing fact |
| a precondition for this call could not be proved (+ related location: the `requires`) | at the arguments you passed, the called lemma's `requires` is not known | prove it first: for a recursive call, the step lemma that keeps the invariant |
| cannot prove termination; try supplying a decreases clause | Dafny's guessed measure does not shrink at the recursive call | the function's own measure: `decreases \|s\| - j` (R1) |
| cannot establish the existence of LHS values that satisfy the such-that predicate | a `var x :\| P(x);` where the verifier does not know that some `x` has `P(x)` | the fact that gives the exists (R5): a negated forall, or a witness |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |
| unresolved identifier: d | a name used where it was never declared: here, a witness used after its `:\|` line was removed | the `var d :\| …;` line (R5) |
| result of operation might violate subset type constraint for 'nat' | a negated `nat` such as `-p` passed where the value must stay a `nat`, or computed as one | write `-(p as int)`, or another call that needs no negation (Traps) |

---

## Part 1 · `CrossSpec`

Statement: position `k` of `Cross(marks, p, j)` is `marks[k]`, except that it is cleared when
`k >= j` and `(k - j) % p == 0`. The lemma carries `{:induction false}` and the measure
`decreases |marks| - j`, the same as `Cross`.

### A lemma that follows a recursive function

**R1 · the recursive call at the function's recursive arguments** changes the **goal list**.
With `{:induction false}`, Dafny supplies no induction by itself: the recursive call you write,
at the same arguments as the function's own recursive call (and the same `k`), is the induction
hypothesis. The `decreases` clause names the function's measure, `|s| - j`, which shrinks at that
call; Dafny's guessed measure does not. The verifier unfolds `Bump(s, j)` one level by itself
(the last probe), and knows what an update `s[j := v]` does: the same length, `v` at `j`, every
other position unchanged (the first three probes). In the exercise `Cross` recurses on
`marks[j := false]` and `j + p`. Placeholders: `Bump(s, j)` adds 1 to every position from `j`
on, one position per call; `k < |s|`.

| Experiment | Verifier |
|---|---|
| off R1 `decreases \|s\| - j` | ✗ termination `R1_follow(s[j := s[j] + 1], j + 1, k);` |
| probe `assert \|s[j := s[j] + 1]\| == \|s\|;` | ✓ known |
| probe `assert s[j := s[j] + 1][j] == s[j] + 1;` | ✓ known |
| probe `assert k != j ==> s[j := s[j] + 1][k] == s[k];` | ✓ known |
| probe `assert Bump(s, j) == Bump(s[j := s[j] + 1], j + 1);` | ✓ known |
| off R1 `R1_follow(s[j := s[j] + 1], j + 1, k);` | ✗ postcondition `ensures Bump(s, j)[k] == (if k >= j then s[k] + 1 else s[k])` |

### Shifting a remainder

**R2 · `ModAddMul(x, 4, m);`** changes the **context** to `(x + 4 * m) % m == x % m`. The goal
here speaks of `x + c` with `c == 4 * m`: the verifier sees that the two sums are equal (the
probe), but it never picks the multiple; that is the call's argument. In `CrossSpec`, the
hypothesis speaks of `(k - (j + p)) % p` and the goal of `(k - j) % p`, for every `k` at or past
`j + p`: they differ by one multiple of `p`. A `k` strictly between `j` and `j + p` needs no
step. Placeholders: `x c: int`, `m > 0`.

| Experiment | Verifier |
|---|---|
| probe `assert x + c == x + 4 * m;` | ✓ known |
| off R2 `ModAddMul(x, 4, m);` | ✗ out of resource `lemma R2_shift(x: int, c: int, m: int)` |

## Part 2 · `Inv`

Statement: none; `Inv` is yours (a milestone with the hole `true // TODO`). It must hold for the
start mask at `p = 2` with no step, `StepInv` must keep it from `p` to `p + 1`, and at the stop
it must say which `k` are prime.

### Generalizing a recursion into an invariant

**R3 · a lemma stated for every state the recursion reaches** changes the **goal list**.
`Twice(0, 0, n)` calls `Twice(2, 1, n)`, so a lemma about the start values alone has no
induction hypothesis to call. Stated for every `c, i` with a `requires` that holds at all of
them (here `c == 2 * i`), it follows the recursion as in R1: the `requires` holds at the
recursive arguments (the probe), so the recursive call is allowed and gives the hypothesis. The
start is then one call, and its `requires` at the start values is checked by itself. In the
exercise, `SieveFrom` changes `marks` and `p` together; `FromInv` is the general lemma, `Inv` its
`requires`, and `SieveCorrect` the one call at the start. Placeholders: `Twice(c, i, n)` adds 2
to `c` once for each `i` below `n`.

| Experiment | Verifier |
|---|---|
| off R3 `requires i <= n && c == 2 * i` | ✗ postcondition `ensures Twice(c, i, n) == 2 * n` |
| probe `assert c + 2 == 2 * (i + 1);` | ✓ known |
| off R3 `R3_from(c + 2, i + 1, n);` | ✗ postcondition `ensures Twice(c, i, n) == 2 * n` |
| off R3 `R3_from(0, 0, n);` | ✗ postcondition `ensures Twice(0, 0, n) == 2 * n` |

Without the `requires`, the lemma claims `Twice(c, i, n) == 2 * n` for every `c`, which is false;
the invariant is what makes the general statement true.

## Part 3 · `ZeroRemTrans`

Statement: if `a % b == 0` and `b % c == 0` (with `b, c > 0`), then `a % c == 0`.

### A remainder of 0 from a chosen quotient

**R4 · `DivModUnique(x, m, q, 0);`** changes the **context** to `x % m == 0` (and `x / m == q`),
once its `requires` `x == q * m + 0` is proved at the call. The verifier checks that equation for
a `q` you give, from facts it knows (here `y == (y / m) * m`, the probe), but it never invents
`q`. In `ZeroRemTrans` the quotient comes from the two quotients you already have.
Placeholders: `x y: int`, `m > 0`, `y % m == 0` and `x == y * y`.

| Experiment | Verifier |
|---|---|
| probe `assert y == (y / m) * m;` | ✓ known |
| off R4 `DivModUnique(x, m, (y / m) * y, 0);` | ✗ out of resource `lemma R4_zero_rem(x: int, y: int, m: int)` |

## Part 4 · `StepInv`

Statement: if `Inv(marks, p)`, `p >= 2` and `p * p < |marks|`, then the marks after one pass
(`Cross(marks, p, p * p)` when `marks[p]`, else `marks`) satisfy `Inv(_, p + 1)`.

### Naming a witness

**R5 · `i :| P(i);`** (assign such that) changes the **context**: it gives `i` some value with
`P(i)`. The verifier must know that one exists, and a negated `forall` in the context is such an
`exists` (the second probe). In the guide that fact holds only inside the `if`: the same line
before the `if` is rejected with "cannot establish the existence of LHS values that satisfy the
such-that predicate" (the first probe). A lemma call needs the named value as its argument.
`var d :| P(d);` declares and names in one line; the guide declares `i` first, so that without
the step `i` keeps the value `0` and nothing says `s[0] % m == 0`. In `StepInv`'s case
"`marks[p]` is false", `Inv` at position `p` says that not every `d` below `p` leaves `p % d != 0`;
name such a `d`. Placeholders: `s: seq<int>`, `m > 0`, and the case "not every element has a
remainder `!= 0`".

| Experiment | Verifier |
|---|---|
| probe `i :\| 0 <= i < \|s\| && s[i] % m == 0;` | ✗ unknown |
| probe `assert exists t :: 0 <= t < \|s\| && s[t] % m == 0;` | ✓ known |
| off R5 `i :\| 0 <= i < \|s\| && s[i] % m == 0;` | ✗ assertion `assert (s[i] + 4 * m) % m == 0;` |

The first probe fails at the such-that line itself, before the `if`. In `StepInv`, deleting the
`var d :| …;` line instead makes the next use of `d` a resolution error: "unresolved identifier:
d".

### Lifting a one-position lemma

**W1 · R1 + a forall statement:** `R1_follow` is about one position `k`. A forall statement over
every `k`, calling it at `k`, proves the claim for all positions at once. Before the statement,
not even position 0 is known (the probe). In `StepInv`'s case "`marks[p]` is true", the forall
statement's `ensures` is `Inv`'s body at `p + 1` for one `k`, and its body calls `CrossSpec` at
`k` (plus R2 for the `k` at or past `p * p`).

| Experiment | Verifier |
|---|---|
| probe `assert \|s\| > 0 ==> Bump(s, 0)[0] > 0;` | ✗ assertion `assert \|s\| > 0 ==> Bump(s, 0)[0] > 0;` |
| off W1 `R1_follow(s, 0, k);` | ✗ forall postcondition `forall k \| 0 <= k < \|s\| ensures Bump(s, 0)[k] > 0 {` |

## Part 5 · `FromInv`

Statement: from any `marks` with `Inv(marks, p)` and `p >= 2`, `SieveFrom(marks, p)[k]` is true
exactly when `IsPrime(k)`, for every position `k`. It follows `SieveFrom` (R1, R3): `StepInv`
gives the recursive call's `requires`.

### Ruling out a case with one nonlinear fact

**R6 · `if e >= a { MulLe(a, e, b); }`** inside a forall statement changes the **context**: in the
case `e >= a`, the call adds `a * b <= e * b`, and with `f >= b` the product `e * f` is then too
big, so the case closes. Products of two variables are what the verifier rarely finds alone: in
the `if`, the call's `requires` `a <= e` holds. At `FromInv`'s stop, `p * p >= |marks|`, and a `d`
with `d * d <= k < |marks|` must be below `p`, which is the same kind of fact; then every `d` with
`d * d <= k` is one that `Inv` speaks of, which is `SqrtCutoff`'s `requires`. Which `MulLe` call
works is not always predictable (Traps). Placeholders: `n a b: int` with `a, b > 0` and
`n < a * b`.

| Experiment | Verifier |
|---|---|
| off R6 `if e >= a { MulLe(a, e, b); }` | ✗ out of resource `lemma R6_rule_out(n: int, a: int, b: int)` |

## Part 6 · `SieveCorrect`

Statement: for every `k <= n`, `Sieve(n)[k]` is true exactly when `IsPrime(k)`. `Sieve(n)` is
`SieveFrom` at `p = 2` on the start mask, so this is one `FromInv` call (R3, the start call).
`Inv` at `p = 2` holds by itself: no `d` satisfies `2 <= d < 2`.

## Traps

- **"Out of resource" is the expected first error in this topic,** once a step is in (here the
  empty bodies fail with located errors, except `ZeroRemTrans`). It does not mean the statement
  is false: the verifier gave up. The fix is one nonlinear fact per lemma, a case split, or a
  regrouping `assert`. Here: the same `DivModUnique` call written inside `StepInv`'s forall
  statement, instead of in `ZeroRemTrans`, costs about 0.9M of the 10M budget, and without the
  `MulLe` call for `p <= p * p` it runs out of resource even at 40M. As its own lemma it costs
  about 0.1M.
- **"No `d` below `p` divides `k`" is not the invariant.** `Cross` starts at `p * p`, not at
  `2 * p`, so `p` never clears a `k` below `p * p`: a prime `p` divides itself, yet `marks[p]`
  stays true. An `Inv` that counts every `d` with `2 <= d < p` against `k` is false after the
  pass for `p`: `StepInv` fails ("a postcondition could not be proved on this return path") and
  so does `FromInv` ("possible violation of postcondition of forall statement"). `Inv` needs a
  second condition on `d`, about where `Cross` starts (SKELETON step 2; the condition is in H2,
  the formula in H3).
- **`p <= p * p` is nonlinear.** In `StepInv`'s second case, the named divisor `d` of `p` must
  count against every `k >= p * p` that `p` divides, and that needs `p <= p * p`. Without the one
  `MulLe` call that gives it, `StepInv` still passes `./check`, whose learner limit is 10M
  resource units per lemma (`--resource-limit 10000000`), but it costs about 6M instead of about
  0.1M and fails the strict 5M limit the reference solution is held to.
- **Not every true `MulLe` call helps.** At `FromInv`'s stop, `MulLe(p, d, d)` alone runs out of
  resource; `MulLe(p, d, p)` alone verifies, and so do both together. If one call runs out,
  try the other order of factors.
- **Several answers work.** In `CrossSpec`, `ModAddMul(k - j - p, 1, p)` and
  `ModAddMul(k - (j + p), 1, p)` both verify. `ModAddMul(k - j, -1, p)` runs out of resource on
  its own and verifies with the regrouping assert `(k - j) + (-1) * p == k - j - p;` after it. In
  `StepInv` the toolkit call can be `ModAddMul(k - p * p, p, p)` or
  `ModAddMul(k, -(p as int), p)`; `ModAddMul(k, -p, p)` is rejected, because `-p` of a `nat` "might
  violate subset type constraint for 'nat'".
- **`{:induction false}`.** `SieveCorrect`, `CrossSpec` and `FromInv` carry it: Dafny's
  automatic induction is off, so each induction hypothesis is a recursive call you write.
  Without the attribute, Dafny supplies that call by itself: `CrossSpec` and `FromInv` then
  verify with their recursive calls deleted. The milestones are yours to change, but keep the
  attribute on these two: it is part of the exercise, and without it R1 and R3 are never
  practiced. The frozen `SieveCorrect` keeps it in any case.
- **The algorithm is frozen.** `Cross`, `SieveFrom` and `Sieve` are compiled functions in the spec.
  A statement about the result alone would also accept testing each `k` by trial division, so the
  exercise is a lemma about this algorithm. Your lemmas follow its recursion; you never change it.
- **`Inv` at the start is free.** For the start mask and `p = 2`, the inner `forall` over
  `2 <= d < 2` is empty, so `Inv(seq(n + 1, k => k >= 2), 2)` needs no step, if your `Inv` has
  that shape.
- **Euclidean, not truncating.** `-7 % 3 == 2` and `-7 / 3 == -3` in Dafny; C, Java and Rust give
  `-1` and `-2`. Every value here is `>= 0`, so the difference never shows, but the toolkit's
  lemmas are stated for Dafny's `%`.
- **A positive divisor in every `requires`.** `CrossSpec`'s `(k - j) % p` needs `p >= 1`, which is
  in its `requires`; every toolkit call must prove `m > 0` at its arguments.
- **No standard library.** `import opened Std.Arithmetic.DivMod` gives "module Std does not exist"
  under the checker's flags. The toolkit and `SqrtCutoff` are GIVEN below the spec, each under a
  banner naming the problem that proved it.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** It means the verifier found no proof with what
  it knows: look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a lemma that follows `F(s, j) = … F(s[j := v], j + 1)` | `lemma {:induction false} L(s, j, k) … decreases \|s\| - j { if j < \|s\| { L(s[j := v], j + 1, k); } }` | R1 |
| what an update does | `\|s[j := v]\| == \|s\|`, `s[j := v][j] == v`, other positions unchanged: all known | R1 |
| relate `(a + k * m) % m` and `a % m` | `ModAddMul(a, k, m);`, the multiple `k` chosen by hand | R2 |
| a lemma about a recursion that changes two values | state it for every state, with the invariant as `requires`; call it once at the start | R3 |
| `x % m == 0` from `x == q * m` | `DivModUnique(x, m, q, 0);` with your `q` | R4 |
| name a value that some fact says exists | `var d :\| P(d);` (a negated `forall` counts as an exists) | R5 |
| a `forall` over positions from a one-position lemma | `forall k \| 0 <= k < \|s\| ensures P(k) { L(…, k); }` | W1 |
| close an impossible case with a product | `if e >= a { MulLe(a, e, b); }` in the forall statement's body | R6 |
| `p <= p * p` | `MulLe(1, p, p);` | R6 |
| negate a `nat` argument | `-(p as int)` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
