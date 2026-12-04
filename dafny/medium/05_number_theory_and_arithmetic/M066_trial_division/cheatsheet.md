# M066 · Trial division up to sqrt(n): cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma or method **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, lemmas, `requires`/`ensures`, `if`, `while` loops with
invariants, `assert`, `var`. From M060 (division_is_unique): what the verifier knows about `/` and
`%`, a lemma call at chosen arguments, a branch closed by a call that contradicts what is known
there, and the mod toolkit (`MulLe`, `DivModUnique`, `ModAddMul`, `ModMul`), GIVEN here.
**New here:** a forall statement whose body has a case split, a bound on an unknown factor from
one `MulLe` call in the branch where the bound fails, a toolkit call that turns an equation into
a remainder fact, and a search loop with a nonlinear guard `d * d <= n` and an early `return`
that hands back the divisor it found as a witness.

**Symbols.** Integers only: no `real` anywhere. `IsPrime(n)` (the topic's shared ghost predicate)
says `n >= 2` and no `d` with `2 <= d < n` has `n % d == 0`. A *divisor* `k` of `n` here is a
`k >= 2` with `n % k == 0`; its *cofactor* is `j = n / k`, so `n == j * k`. `d * d <= n` means
`d` is at most the square root of `n`; nothing in the problem uses a real square root.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M066` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| Verification out of resource (L) | the verifier gave up on `L` within the resource limit. The statement may well be true: typically it would have to find a bound on a product, or a remainder from an equation, by itself. The error points at the name, not at a line | the `MulLe` call in the branch where the bound fails (R2); the toolkit call (R3) |
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what is known at the end of that path does not imply that `ensures`. On `ensures IsPrime(n)` a second related location points into `IsPrime`'s body: the `forall` part | a forall statement (R1); the call of `SqrtCutoff` |
| possible violation of postcondition of forall statement | the body of a forall statement does not prove its `ensures` for an arbitrary value of the bound variable | the step for the case the context does not cover (R1); a loop invariant that carries the covered case (R4) |
| this invariant could not be proved to be maintained by the loop | one pass of the body, from the invariant and the guard, does not give the invariant again | return early on a hit, so a pass that goes on has checked `d` (R4) |
| a precondition for this call could not be proved (+ related location: the `requires`) | at the arguments you passed, the called lemma's `requires` is not known | move the call into the branch where it holds (R2); establish the fact first (`n >= 2` before `SqrtCutoff`) |
| out-parameter 'w', which is subject to definite-assignment rules, might be uninitialized at this return point | some path never assigns `w` (Dafny names one unassigned out-parameter per return point) | `return false, …;` / `return true, …;` on every path |
| a call to a ghost predicate is allowed only in specification contexts | code (here `b := IsPrime(n);`) called the ghost `IsPrime` | compute the answer with the loop; `IsPrime` belongs in `ensures` and asserts |

---

## Part 1 · `SqrtCutoff`

Statement: if `n >= 2` and no `d` with `2 <= d` and `d * d <= n` has `n % d == 0`, then
`IsPrime(n)`. So trial division may stop at the square root. A divisor `k` with `k * k > n`
has a cofactor `j = n / k` with `n == j * k`, `2 <= j < k` and `j * j <= n`, and the `requires`
rules `j` out. Dafny's `%` is Euclidean (`-7 / 3 == -3`, `-7 % 3 == 2`, where C gives `-2` and
`-1`); here every number is nonnegative and every divisor `>= 2`, so it is the usual remainder.

### A forall statement with a case split

**R1 · `forall x | R(x) ensures Q(x) { if c { … } }`** changes the **goal**: inside the body, the
goal is `Q(x)` for one arbitrary `x` with `R(x)`. Afterwards the **context** holds
`forall x :: R(x) ==> Q(x)`. Only the case the context does not already cover needs a step: put
it in an `if` and leave the other case empty. A `forall` in the context (a `requires`, an
invariant) is used at `x` when a term of its *trigger* appears, here the `c * x` in the goal; in
the exercise the term is `n % k`. For the case `x >= m`, the `requires` answers at `x - m` as soon
as `c * (x - m)` appears (third probe); what is missing is the link between the remainders of
`c * x` and `c * (x - m)`, and `ModAddMul` gives it. Placeholders: `c: int`, `m > 0`, the
requires "no `x` in `0 .. m - 1` has `(c * x) % m == 1`", the goal the same for `0 .. 2m - 1`.

| Experiment | Verifier |
|---|---|
| probe `assert (c * m) % m != 1;` | ✗ out of resource `lemma R1_forall_cases` |
| probe `assert x < m ==> (c * x) % m != 1;` | ✓ known |
| probe `assert (c * (x - m)) % m != 1;` | ✓ known |
| off R1 `ModAddMul(c * (x - m), c, m);` | ✗ forall postcondition `forall x \| 0 <= x < 2 * m ensures (c * x) % m != 1 {` |

The first probe sits before the forall statement: there not even one instance of the goal is
known. In `SqrtCutoff` the forall statement runs over `k` with `2 <= k < n`, and the `if` holds
the case `n % k == 0 && k * k > n`.

### A bound on an unknown factor

**R2 · one `MulLe` call in the branch where the bound fails** changes the **context**. The
verifier knows `p == (p / m) * m + p % m` and `0 <= p % m < m`, but reading a lower bound on
`p / m` off that product is nonlinear when the bound `k` is a variable too. In the branch
`p / m < k`, `MulLe(p / m + 1, k, m)` gives `(p / m + 1) * m <= k * m <= p`, while
`p < (p / m) * m + m`: the branch is impossible, so after the `if` the bound is known. Outside
the branch the call's `requires` (`p / m + 1 <= k`) is not known. Placeholders: `m > 0`,
`k * m <= p`, the goal `k <= p / m`.

| Experiment | Verifier |
|---|---|
| probe `assert k <= p / m;` | ✗ out of resource `lemma R2_bound_a_factor` |
| probe `MulLe(p / m + 1, k, m);` | ✗ precondition `requires a <= b && c >= 0` |
| off R2 `MulLe(p / m + 1, k, m);` | ✗ out of resource `lemma R2_bound_a_factor` |
| probe `assert false;` | ✓ known |

The last probe sits inside the branch, after the call: the branch is impossible, so even `false`
verifies. In `SqrtCutoff` the same move gives each fact about the cofactor `j`: write down the
case where the fact fails, find the `MulLe` call whose `requires` holds there, and check on paper
that its `ensures`, read through `n == j * k`, contradicts a fact known there (`k * k > n`, or
`k < n`).

### A remainder from an equation

**R3 · a toolkit call on an equation `p == y * m + r`** changes the **context**. The verifier
knows the equation but not what it says about remainders by `m`: that is the uniqueness proved in
division_is_unique, and it never does it by itself. Write the number whose remainder you want as
(what is left) `+ y * m`; `ModAddMul` at (what is left, `y`, `m`) removes the multiple. The
verifier matches `r + 5 + y * m` with `p + 5` by itself. `DivModUnique` would also give a
remainder, but it needs `0 <= r < m`, which is not known here (the probe). Placeholders: `m > 0`,
`p == y * m + r`, the goal `(p + 5) % m == (r + 5) % m`.

| Experiment | Verifier |
|---|---|
| probe `DivModUnique(p, m, y, r);` | ✗ precondition `requires m > 0 && 0 <= r < m && x == q * m + r` |
| off R3 `ModAddMul(r + 5, y, m);` | ✗ out of resource `lemma R3_remove_a_multiple` |

In `SqrtCutoff`, after the bounds of R2, the `requires` at `j` says `n % j != 0`, and `n == j * k`
is known. The case closes once `n % j == 0` is known too, and that is one toolkit call. Either
lemma works there, because the remainder is 0.

## Part 2 · `IsPrimeTD`

Statement: return `b` with `b <==> IsPrime(n)` for every `n: nat`, and, when `b` is false and
`n >= 2`, a witness `w`: `2 <= w`, `w * w <= n` and `n % w == 0`. `IsPrime` is ghost, so code
cannot call it: compute the answer by trial division up to `d * d <= n`, then prove it with
`SqrtCutoff`. When `n < 2` or `b` is true, `w` is unconstrained (but must still be assigned).

### A search loop with a nonlinear guard

**R4 · `while d * d <= N` with `invariant forall e :: 0 <= e < d ==> !P(e)` and an early
`return`** changes the **goal list**. Dafny guesses the termination measure `N - d * d` from the
guard and proves that it decreases by itself. You prove the invariant on entry (nothing below 0)
and its maintenance: a pass that does not return has just checked `d`, so nothing below `d + 1`
hits. After the loop the **context** holds the invariant and the negated guard `d * d > N`; on
the early return, the hit at `d` and the guard. Inside the body the verifier even knows `d <= N`
from the guard. Placeholders: `N: nat`, the compiled predicate `EndsIn7(x)` ("the last decimal
digit of `x` is 7").

| Experiment | Verifier |
|---|---|
| off R4 `invariant forall e :: 0 <= e < d ==> !EndsIn7(e)` | ✗ postcondition `ensures !found ==> d * d > N && forall e :: 0 <= e < d ==> !EndsIn7(e)` |
| probe `assert d <= N;` | ✓ known |
| probe `assert d * d > N;` | ✓ known |

In `IsPrimeTD` the early return returns false on `n % d == 0`, with `d` as the witness `w`: the
guard gives `d * d <= n`. The verifier sees `d < n` and uses `d` as the divisor that refutes
`IsPrime(n)` by itself. Returning any other `w` there fails the witness `ensures`. After the loop, the facts are about
`d`, but `SqrtCutoff`'s `requires` is about every `e` with `e * e <= n`, and has no `d` in it.
Bridge them with R1: a forall statement over those `e`, where the case `e < d` is the invariant
and the case `e >= d` is impossible by R2 (`d * d > n` against `e * e <= n`).

## Traps

- **"Out of resource" is the expected first error in this topic.** It does not mean the statement
  is false: it means the verifier gave up. In `SqrtCutoff` every missing `MulLe` call and the
  missing toolkit call give it. The fix is one nonlinear fact per call (R2), a case split (R1),
  or the toolkit call (R3).
- **`n == j * k` does not give `n % j == 0`.** That direction needs the uniqueness of division,
  which the verifier never does by itself: one GIVEN toolkit call (R3).
- **Euclidean, not truncating.** `-7 % 3 == 2` and `-7 / 3 == -3` in Dafny. C, Java and Rust give
  `-1` and `-2`. Here every number is nonnegative, so the two agree.
- **A positive divisor in every `requires`.** `n % k` needs `k != 0`, and the toolkit lemmas need
  `m > 0` at their arguments. Inside `SqrtCutoff`, `k >= 2` comes from the forall statement's
  range, and `j > 0` from the bounds of step 4.
- **`IsPrime` is ghost.** `b := IsPrime(n);` is rejected before verification ("a call to a ghost
  predicate is allowed only in specification contexts").
- **The witness closes the cheap escapes, but the spec still cannot force the cutoff.** Without
  `w`, the one line `b := n >= 2 && forall d :: 2 <= d < n ==> n % d != 0;` would verify (Dafny
  compiles a bounded `forall` into a loop to `n`), and so would a `while d < n` loop. With `w`
  both fail on the witness `ensures`: a divisor found below `n` gives `n % w == 0` but not
  `w * w <= n`, and showing that some divisor is that small takes the cofactor argument, which
  is `SqrtCutoff`. What still
  verifies is that compiled `forall` for `b` plus a ghost `if` that calls `SqrtCutoff` when its
  `requires` holds (so its negation gives a small divisor) and a bounded `w :| …`. It is correct
  but checks every `d` below `n`: write the loop `while d * d <= n`, the point of the exercise.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a
  probe can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with
  what it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| prove `forall x :: R(x) ==> Q(x)` | `forall x \| R(x) ensures Q(x) { … }` | R1 |
| handle only the case the context does not cover | `forall x \| R(x) ensures Q(x) { if c { … } }` | R1 |
| use a `forall` fact at a value `t` | mention its trigger term at `t` (`n % t`, `t * t`); a call's `ensures` mentions terms too | R1 |
| a bound on an unknown factor | `if <bound fails> { MulLe(…); }`, with the call's `requires` true in that branch | R2 |
| `x * c <= y * c` from `x <= y`, `c >= 0` | `MulLe(x, y, c);` (GIVEN) | R2 |
| a remainder from `p == y * m + r` | `ModAddMul(r, y, m);` gives `(r + y * m) % m == r % m` | R3 |
| `x / m == q && x % m == r` from `x == q * m + r`, `0 <= r < m` | `DivModUnique(x, m, q, r);` (GIVEN) | R3 |
| a search up to the square root | `while d * d <= n invariant forall e :: 2 <= e < d ==> … { if … { return …; } d := d + 1; }` | R4 |
| facts after the loop | the invariant and `d * d > n` (the negated guard) | R4 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
