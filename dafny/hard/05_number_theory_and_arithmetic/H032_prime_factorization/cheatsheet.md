# H032 · Prime factorization by trial division: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method or lemma **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, lemmas, `requires`/`ensures`, `while` loops with invariants,
sequences and `s + [v]`, `if`, lemma calls. From division_is_unique: the verifier knows
`x == (x / m) * m + x % m` and `0 <= x % m < m` for `m > 0`, but not uniqueness; `MulLe` proves a
nonlinear fact on bare variables, called at the terms you need; a helper call goes in the branch
where its `requires` holds. **New here:** a two-component (lexicographic) `decreases` on a loop,
mentioning a term so that a `forall` fact is used at it, `DivModUnique` with remainder 0 at a
quotient you choose, the forall statement, a bound invariant that keeps a sequence sorted
under append, and moving a loop's nonlinear step into a helper lemma (Traps).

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny H032` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| Verification out of resource (L) | the verifier gave up on `L` within the resource limit. The statement may well be true: typically it would have to find a nonlinear fact, a remainder, or a missing invariant by itself. The error points at the name, not at a line | one nonlinear fact per helper call, a `DivModUnique` call (R3), a case split, or the missing invariant (R5) |
| cannot prove termination; try supplying a decreases clause for the loop | the measure Dafny guessed from the guard does not go down on some pass | write `decreases e1, e2` (R1) |
| decreases expression might not decrease | your `decreases` stays the same (or grows) on some path | a second component for that path (R1) |
| decreases expression must be bounded below by 0 at end of loop iteration | a one-component `decreases` goes down on a pass, but its value before the pass is not known to be `>= 0` | the fact that bounds it; often a `forall` fact used at the right term (R2) |
| decreases expression at index 1 must be bounded below by 0 at end of loop iteration | the same for the second component (counted from 0) of a `decreases e1, e2` | as above (R2) |
| this invariant could not be proved to be maintained by the loop | invariants + guard, then one pass, do not give this invariant again | a missing invariant (R5), or a call in the body that supplies the fact |
| a precondition for this call could not be proved (+ related location: the `requires`) | at the arguments you passed, the called lemma's `requires` is not known | other arguments, or move the call into the branch where it holds (W1) |
| possible violation of postcondition of forall statement | the body of a forall statement does not prove its `ensures` for an arbitrary value | the lemma call that proves it for one value (R4) |
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end of that path does not imply that `ensures` | the missing invariant, call or `assert` |
| result of operation might violate subset type constraint for 'nat' | an expression of type `nat` may be negative, e.g. `m - d` with `m: nat` | declare the variables `int` |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |
| Verification of 'L' timed out after 30 seconds | like out of resource: the prover was still searching after 30 seconds. Not a sign that the statement is false | the same fixes; in `Factor`, also another order of the invariants (Traps) |
| Prover error: Unexpected prover response (getting info about 'unknown' response): (:reason-unknown "…") | a note printed beside a real error: the prover gave up on part of the proof and Dafny asked it why. It is not an error of its own; the summary line does not count it | fix the `Error:` line next to it |

---

## Part 1 · `Factor`

Statement: for `n >= 1`, return a sequence `fs` of naturals whose product is `n`
(`Product(fs) == n`), every element prime (`IsPrime`), in ascending order. Integers only.
`IsPrime(p)`: `p >= 2` and no `d` with `2 <= d < p` has `p % d == 0`. `Product(s)` multiplies the
elements, peeling off the last one, with `Product([]) == 1`. Dafny's `%` is Euclidean: `x % b` is
in `0 .. b - 1` for a divisor `b > 0` even for negative `x` (`-7 / 3 == -3`, `-7 % 3 == 2`; C gives `-2` and
`-1`). Here every divisor is `>= 2` and every dividend positive. Trial division keeps the
unfactored part `m` and a candidate `d`: if `d` divides `m`, append `d` and set `m := m / d`;
otherwise try `d + 1`. The first `d` that divides `m` is prime, because every smaller candidate
was already divided out. That is the invariant "no `k` in `2 .. d - 1` divides `m`".

### Termination

**R1 · `decreases e1, e2`** on a loop changes the **goal list**: each pass must lower the pair
lexicographically. Either `e1` goes down (then `e2` may do anything, even grow), or `e1` stays the
same and `e2` goes down. The component that goes down must have been `>= 0` before the pass; its
new value may be negative. Without a `decreases`
clause Dafny guesses one from the guard (`h > 0` gives `h`), which a pass that leaves `h` alone
does not lower. Placeholders: a clock with hours `h` and minutes `mn`, both `nat`. A minute tick
lowers `mn`, an hour tick lowers `h` and resets `mn` to 59.

| Experiment | Verifier |
|---|---|
| off R1 `decreases h, mn` | ✗ termination `while h > 0` |

In `Factor` the two kinds of pass are "divide `d` out of `m`" (m shrinks) and "step `d`" (m stays,
so the other component must shrink, from a value `>= 0`).

### A `forall` fact used at one term

**R2 · mentioning a term (`assert Dist(t, t) == 0;`)** changes the **context**. A `forall` fact in
the context (a `requires`, an invariant) is used only at terms already in the proof that match its
pattern (its trigger). The loop's invariant "no position `k` below `d` is `t`" is a `forall` over
`Dist(k, t)`, and nothing in the loop mentions `Dist(t, t)`, so the verifier never applies it at
`k = t`. The assert puts the term in. The invariant at `k = t` then says `t` is not below `d`;
that is `d <= t`, so `t - d` is `>= 0` before `d := d + 1`, which is what the decreases check
needs (with the guard `d != t` it also gives `d < t`).
Placeholders: `Dist(a, b)`, the distance between positions `a` and `b` on a line; a target
`t >= 0`; the walking position `d`.

| Experiment | Verifier |
|---|---|
| off R2 `assert Dist(t, t) == 0;` | ✗ termination `decreases t - d` |
| probe `assert d < t;` | ✓ known |

The `off` row's message is "decreases expression must be bounded below by 0 at end of loop
iteration", the single-component form of the "at index 1" message `Factor` gives without its
step 5.

### Remainder 0 from a product

**R3 · `DivModUnique(x, m, q, 0);` at a quotient you choose** changes the **context**: `x % m == 0`
becomes known. Its `requires` `x == q * m + 0` is a goal, and the verifier checks such a small
polynomial identity by itself; it never finds the remainder of a product without the call. With
`x % m == 0` known it also knows `x == (x / m) * m`, so the quotient you pass may use `x / m`.
Placeholders: `m > 0`, `x` with `x % m == 0`, the goal `(3 * x) % m == 0`.

| Experiment | Verifier |
|---|---|
| probe `assert x == (x / m) * m;` | ✓ known |
| probe `assert (3 * x) % m == 0;` | ✗ out of resource `lemma R3_rem_zero` |
| off R3 `DivModUnique(3 * x, m, 3 * (x / m), 0);` | ✗ out of resource `lemma R3_rem_zero` |

The milestones `ZeroRemTrans` and `QuotientKeeps` are each one or two such calls. The work is
finding the quotient: write the dividend as (something) times the divisor, using what you know
about `a / b`, `b / c` or `m / d`.

### Facts for every k: the forall statement

**R4 · `forall x | R(x) ensures Q(x) { … }`** (a forall statement) changes the **context**: it
proves `Q(x)` for an arbitrary `x` with `R(x)`, using the body, and afterwards
`forall x :: R(x) ==> Q(x)` is known. A lemma call needs values for its arguments; inside the
statement `x` is one. Placeholders: `m > 0`; the fact `x / m <= x` for `x >= 0`, proved for one
`x` by division_is_unique's `MulLe(1, m, x / m)`.

| Experiment | Verifier |
|---|---|
| probe `assert forall x :: x >= 0 ==> x / m <= x;` | ✗ out of resource `lemma R4_forall` |
| off R4 `MulLe(1, m, x / m);` | ✗ forall postcondition `forall x \| x >= 0 ensures x / m <= x` |

### Keeping the list sorted

**R5 · a bound invariant `forall i :: 0 <= i < |s| ==> s[i] <= c`** changes the **goal list**: one
more invariant to keep, and the one that keeps "`s` is sorted" true when `c` is appended. Without
it the verifier knows `s` is sorted, but not how `s`'s elements compare with `c`, so `s + [c]` is
not known sorted. Placeholders: a value `c` that only grows, appended to `s` on every third pass.

| Experiment | Verifier |
|---|---|
| off R5 `invariant forall i :: 0 <= i < \|s\| ==> s[i] <= c` | ✗ invariant maintained `invariant forall i, j :: 0 <= i < j < \|s\| ==> s[i] <= s[j]` |

In `Factor` the appended value is `d`, and `d` only grows.

### Worked combination

**W1 · R4 + R3 + a case split:** if no number in `lo .. hi - 1` has remainder 0 mod `m`, then no
`x` with `3 * x` in that range does either. The forall statement takes an arbitrary `x` in range.
R3's lemma `R3_rem_zero` needs `x % m == 0`, which holds only in the bad case, so its call sits in
that `if`. There it gives `(3 * x) % m == 0`, and that term matches the `requires`' `forall` at
`y = 3 * x`, which says the opposite: the case is impossible. Outside the `if` the goal holds
already.

| Experiment | Verifier |
|---|---|
| probe `R3_rem_zero(x, m);` | ✗ precondition `requires m > 0 && x % m == 0` |
| off W1 `R3_rem_zero(x, m);` | ✗ forall postcondition `forall x \| lo <= 3 * x < hi ensures x % m != 0` |

The probe is the same call before the `if`, where `x % m == 0` is not known. `Factor` uses this
shape twice: for "no `k` in `2 .. d - 1` divides `q`" (the bad case is closed by `QuotientKeeps`
and the invariant for `m`), and inside the milestone `SmallestIsPrime` (closed by
`ZeroRemTrans` and its `requires`).

## Traps

- **"Out of resource" is the expected first error in this topic.** It does not mean the statement
  is false: the verifier gave up. Look for the nonlinear fact, the remainder or the missing
  invariant it would have to find, and supply it: one nonlinear fact per helper call, a case
  split, or a regrouping `assert`. In `Factor`, "out of resource" is what you see without the
  step 4 helper call, and, in some orders of the invariants, instead of an "invariant could not
  be proved to be maintained" message for a missing step (SKELETON checkpoints).
- **Euclidean, not truncating.** `-7 % 3 == 2` and `-7 / 3 == -3` in Dafny; C, Java and Rust give
  `-1` and `-2`. Nothing in this problem needs a sign split: every divisor is `>= 2`.
- **A positive divisor in every `requires`.** Every milestone that uses `%` states its divisors
  positive (`b > 0`, `c > 0`, `d >= 2`, `e >= 2`); without that, `x % m` is itself an error
  ("possible division by zero"). Each call must prove it at its arguments.
- **`m` and `d` must be `int`.** `var m, d := n, 2;` makes `m` a `nat`, and then `m - d` in the
  `decreases` clause is a `nat` expression that may be negative: "result of operation might
  violate subset type constraint for 'nat'". Write `var m: int, d: int := n, 2;`.
- **The `decreases` clause needs both components.** `decreases m` alone: "decreases expression
  might not decrease" (stepping `d` leaves `m` alone). `decreases m - d` alone runs out of
  resource. `decreases m, m - d` and `decreases m - d, m` both verify.
- **`d <= m` in the else branch comes from the invariant at `k = m`**, and the verifier does not
  use the invariant there until the term `m % m` is in the proof (R2). The decreases check needs
  `m - d >= 0` before `d := d + 1`, not after. Without it: "decreases
  expression at index 1 must be bounded below by 0".
- **Keep the divide step's arithmetic out of `Factor`.** "Nothing is lost" after the append
  needs `Product(fs + [d]) * q == Product(fs) * m`, and termination needs `q < m`: both
  nonlinear. Proved inline in `Factor` (with `MulLe(2, d, q)` in the loop body), the complete
  method ran out of resource in 156 of 240 orders of its invariants. In one helper lemma on bare
  `fs`, `m`, `d`, with `MulLe(2, d, m / d)` in its body, `Factor` verified in 239 of the 240. Inside
  the helper, `Product(fs + [d])` unfolds by itself: the verifier sees that `fs + [d]` without its
  last element is `fs`.
- **Order can matter.** With every step present, one order of the invariants (of 240) still
  stopped with "timed out after 30 seconds". If a complete `Factor` runs out of resource or times
  out, move the invariants around before you look for a missing step.
- **More than one proof works.** `QuotientKeeps` is `DivModUnique` for `m % (m / d)` plus
  `ZeroRemTrans`, or a single `DivModUnique` call at a quotient that writes `m` as a multiple of
  `e` directly. The milestones are optional: change or delete them.
- **The spec does not force trial division.** Any method that returns a sorted list of primes
  with product `n` passes; the GOAL suggests trial division because its invariants are the
  lesson.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with
  what it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a loop with two kinds of pass | `decreases e1, e2`: one pass lowers `e1`, the other keeps `e1` and lowers `e2` from a value `>= 0` | R1 |
| use a `forall` fact at one value `t` | mention its trigger term at `t`: `assert F(t) == v;` | R2 |
| `x % m == 0` from `x == q * m` | `DivModUnique(x, m, q, 0);` with `q` written out | R3 |
| `x == (x / m) * m` when `x % m == 0` | nothing: known | R3 |
| prove `forall x :: R(x) ==> Q(x)` | `forall x \| R(x) ensures Q(x) { L(x); }` | R4 |
| keep `s` sorted when appending `c` | `invariant forall i :: 0 <= i < \|s\| ==> s[i] <= c` | R5 |
| rule out a bad case for every `x` | `forall x \| R(x) ensures Q(x) { if !Q(x) { L(x); } }`, `L`'s `requires` true only there | W1 |
| a nonlinear fact (`q < d * q`) | one `MulLe` call on the right terms | |
| nonlinear facts in a big loop | a helper lemma on bare variables that ensures them; call it in the loop | |
| loop variables that are subtracted | declare them `int`, not `nat` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
