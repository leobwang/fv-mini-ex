# H033 · Uniqueness of prime factorization: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas, `requires`/`ensures`, `if`, `assert`, lemma calls,
`var x :| P(x);`, and an `exists` goal proved by asserting its body at a witness term. From M060
(division_is_unique): a nonlinear fact proved once in its own lemma and called at chosen
arguments. **New here:** turning a witness equation into a `%` fact with the GIVEN
`DivModUnique`, naming several values of a lemma's `exists` at once, a recursive lemma with an
out-parameter (`lemma … returns (j: nat)`) as an induction that also produces a witness, writing a
witness in the predicate's own factor order, sortedness at a named position, and a helper lemma
for a nonlinear fact about function-application terms.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors it causes |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny H033` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| Verification out of resource (L) | the verifier gave up on lemma `L` within the resource limit. The statement may well be true: typically it would have to find a nonlinear fact, a remainder, or a regrouping by itself. The error points at the lemma's name, not at a line | a toolkit call (R1); the nonlinear fact in its own lemma, called (R6) |
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end of that path does not imply that `ensures` | the missing call, witness or recursive call |
| a precondition for this call could not be proved (+ related location: the `requires`) | at the arguments you passed, the called lemma's `requires` is not known. A second related location, "this proposition could not be proved", pointing into `Divides`, means the missing part is the `exists` inside it | supply the fact first: a witness `assert` (R4), a name (R2), or move the call into the branch where it holds |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |
| cannot establish the existence of LHS values that satisfy the such-that predicate | a `:\|` line, where the `exists` it needs is not known | call the lemma whose `ensures` is that `exists` first (R2) |
| out-parameter 'j', which is subject to definite-assignment rules, might be uninitialized at this return point | some path of a `lemma … returns (j: nat)` never assigns `j` | assign `j` on every path: a recursive call's result, or a position you know (R3) |
| upper bound below lower bound or above length of sequence | a slice such as `fs[..\|fs\| - 1]` where `\|fs\| >= 1` is not known | handle the empty sequence first, and `return;` |

---

## Part 1 · `DivisorOfPrime` (milestone)

Statement: a positive divisor `g` of a prime `p` is `1` or `p`. `Divides(g, p)` is an `exists`:
`p == g * k` for some integer `k`. `IsPrime(p)` speaks about remainders: `p % d != 0` for every
`d` in `2 .. p - 1`. To use one against the other, the witness equation must become a remainder.

### From a witness equation to a remainder

**R1 · `DivModUnique(x, m, q, r);` at a named witness** changes the **context** to `x / m == q`
and `x % m == r`, after its `requires` (`m > 0`, `0 <= r < m`, `x == q * m + r`) are proved at
your arguments. With the witness named, the verifier knows the equation (`d + 1 == L * k + 1`
below) but never concludes the remainder from it: that is uniqueness of Euclidean division, which
it does not derive by itself, even with the witness in front of it. The order of the factors in
`x == q * m + r` does not matter; the verifier multiplies out. Placeholders: `Laps(d, L)` (a
distance `d` is `k` whole laps of a track of length `L >= 2`), with the goal `(d + 1) % L == 1`.

| Experiment | Verifier |
|---|---|
| off R1 `k :\| d == L * k;` | ✗ precondition `requires m > 0 && 0 <= r < m && x == q * m + r` |
| probe `assert (d + 1) % L == 1;` | ✗ out of resource `lemma R1_remainder` |
| off R1 `DivModUnique(d + 1, L, k, 1);` | ✗ out of resource `lemma R1_remainder` |

In the first row `k` is still the `0` it was declared with, so the call's third `requires` fails.
In `DivisorOfPrime` the remainder is `0`, since `Divides` has no `+ r`.

### Worked combination

**W1 · R1 + a bounded `forall` + `if`:** a branch closed by a contradiction. The requires say
`n % L == 0` for every `L` in `2 .. b - 1`; the goal is `!Laps(n - 1, c)` for such a `c`. Assume
the opposite in an `if`. Inside it, R1's call at `n - 1` gives `n % c == 1`. The term `n % c` is
exactly what the `forall` is written about, so the verifier instantiates it at `L = c` by itself
and gets `n % c == 0`. The branch is contradictory, and the goal holds there.

| Experiment | Verifier |
|---|---|
| probe `assert n % c == 0;` | ✓ known |
| off W1 `R1_remainder(n - 1, c);` | ✗ postcondition `ensures !Laps(n - 1, c)` |
| probe `assert false;` | ✓ known |

`DivisorOfPrime` has W1's shape: name `k`, split off the case `2 <= g < p`, and close it with one
`DivModUnique` call, whose `ensures` meets the `forall` inside `IsPrime(p)` at `d = g`. The cases
`g == 1`, `g == p` and `g > p` need no step.

## Part 2 · `EuclidPrime` (milestone)

Statement: a prime `p` that divides `a * b` divides `a` or `b`. The GIVEN `BezoutExists(p, a)`
gives a `g > 0` that divides `p` and `a`, with integers `x, y` such that `p * x + a * y == g`
(the predicate `Bezout` bundles those facts). `g` divides the prime `p`, so Part 1 says `g` is `1`
or `p`. If `g == p`, `p` divides `a`. If `g == 1`, `p * x + a * y == 1` is a Bezout certificate,
and the GIVEN `EuclidLemma` turns `Divides(p, a * b)` into `Divides(p, b)`.

### Naming the values of a lemma's `exists`

**R2 · `L(e);` then `x, y :| P(x, y);`** changes the **context**. After the call, `L`'s `ensures`
`exists h, b :: Halves(n, h, b)` is known, but its values have no names. The such-that line names
them all at once; afterwards only `Halves(n, h, b)` is known about them, and later lines can split
cases on them or pass them to other lemmas. Without the call, the such-that line is rejected:
"cannot establish the existence of LHS values that satisfy the such-that predicate". Placeholders:
`Halves(n, h, b)` (`n == 2 * h + b` with `b` 0 or 1), the GIVEN-style `Halve(n)`, and the goal
`Laps(n * (n + 1), 2)` (`n * (n + 1)` is even), split on `b`.

| Experiment | Verifier |
|---|---|
| probe `h, b :\| Halves(n, h, b);` | ✗ unknown |
| probe `assert exists h, b :: Halves(n, h, b);` | ✓ known |
| off R2 `h, b :\| Halves(n, h, b);` | ✗ assertion `assert n * (n + 1) == 2 * (h * (n + 1));` |

The first probe is the such-that line before the call. In the last row `h` and `b` keep the `0`
they were declared with, so the witness `assert` in the branch `b == 0` fails.

**Give the binders the types the `exists` declares.** `BezoutExists` says `exists g: nat, x: int,
y: int :: …`. In `EuclidPrime`, `var g: nat, x: int, y: int :| Bezout(p, a, g, x, y);` works, and
so does `var g: nat, x, y :| …`. With `g: int`, or with no types at all, the such-that line is
accepted, but the later `DivisorOfPrime(g, p)` call fails: "a precondition for this call could not
be proved".

## Part 3 · `PrimeInProduct` (milestone)

Statement: if a prime `p` divides the product of a sequence of primes, then `p` is one of them,
and the lemma returns its position `j`. `Product(s)` is `Product(prefix) * x` with `x` the last
element, so Part 2 says `p` divides the prefix's product or `x`. Prefix: the recursive call finds
`p` there. `x`: Part 1 says `p == x`. The empty sequence needs no case: `Product([]) == 1`, and the
verifier sees by itself that a prime does not divide `1`.

### A recursive lemma with an out-parameter

**R3 · `j := L(t);`, a recursive call of a lemma that `returns (j: nat)`,** changes the
**context**: `L`'s `ensures` at `t`, about the `j` it returns, become known. That is the induction
hypothesis, and `j` is the witness it produced. With `{:induction false}` nothing about smaller
sequences is known without the call. The call's `requires` at `t` is a goal, so the call sits in
the branch where it holds, and so is termination: `t = s[..|s| - 1]` is a slice of `s`, which
counts as smaller. Every path must assign `j`. Placeholders: `Sum(s)` (peeling the last element,
like `Product`), with `Sum(s) > 0`, and the goal "some element is positive": the call when the
prefix's sum is positive, else the last position.

| Experiment | Verifier |
|---|---|
| probe `assert exists i :: 0 <= i < \|t\| && t[i] > 0;` | ✗ unknown |
| off R3 `j := R3_find_positive(t);` | ✗ postcondition `ensures j < \|s\| && s[j] > 0` |
| probe `assert t[j] > 0;` | ✓ known |

The guide assigns `j := |s| - 1;` before the `if`, so without the call the path still assigns
`j` and only the postcondition fails. In `PrimeInProduct` the two cases come from Part 2's
disjunction: `if Divides(p, Product(t)) { … } else { … }`. Without the recursive call there you
see the postcondition error and "out-parameter 'j' … might be uninitialized".

## Part 4 · `FactorizationUnique`

Statement: two sequences of primes, each sorted in nondecreasing order, with the same product,
are equal. Induction on the sequences, peeling the last element of each, as `Product` does: the
last prime `p` of `fs` divides `Product(gs)`, so Part 3 finds it in `gs`, and sortedness makes it
at most `gs`'s last element `q`. The same the other way, so `p == q`. Cancel `p` from the two
products and call the lemma on the prefixes (R3: the induction hypothesis).

### A witness in the predicate's order

**R4 · `assert d == L * t;`, written in the predicate's own order,** changes the **context**.
`Laps(d, L)` is `exists k :: d == L * k`, and the verifier looks for `k` by matching `L * k`
against the terms in front of it. `Fact(n)` unfolds to `Fact(n - 1) * n` with no step (the first
probe), with `n` on the right, which does not match `n * k`. Restated as `n * Fact(n - 1)`, it
matches with `k = Fact(n - 1)`. The probe lemma asserts the unfolded order instead: true, and the
`exists` still fails. Placeholders: `Fact(n)` (`n!`, peeling the last factor, like `Product`),
`Laps`, `n >= 1`.

| Experiment | Verifier |
|---|---|
| probe `assert Fact(n) == Fact(n - 1) * n;` | ✓ known |
| off R4 `assert Fact(n) == n * Fact(n - 1);` | ✗ postcondition `ensures Laps(Fact(n), n)` |
| probe `lemma R4_other_order(n: nat) requires n >= 1 ensures Laps(Fact(n), n) { assert Fact(n) == Fact(n - 1) * n; }` | ✗ postcondition `ensures Laps(Fact(n), n)` |

`Divides(p, Product(s))` is the same: `Product(fs)` unfolds to `Product(fs') * p`, and `Divides`
wants `p * k`. Without that witness, the `PrimeInProduct` call's `requires` fails.

### Sortedness at a named position

**R5 · an out-parameter call `var j := L(s);` in a sorted context** changes the **context**: the
fact about `s[j]` is known at a named position, and the all-pairs sortedness
`forall i, j :: 0 <= i < j < |s| ==> s[i] <= s[j]` compares `s[j]` with the last element by
itself, also when `j` is the last position. Before the call no such position is known. The
all-pairs form gives any pair directly; no chain of neighbours is needed. The guide lemma carries
`{:induction false}`: without it Dafny proves it by automatic induction, and the call would be
redundant. Placeholders: a sorted `s: seq<int>` with `Sum(s) > 0`, the goal "the last element is
positive", and R3's lemma as the call.

| Experiment | Verifier |
|---|---|
| probe `assert s[\|s\| - 1] > 0;` | ✗ unknown |
| off R5 `var j := R3_find_positive(s);` | ✗ postcondition `ensures s[\|s\| - 1] > 0` |
| probe `assert s[j] <= s[\|s\| - 1];` | ✓ known |

In the exercise the call is `PrimeInProduct`: it gives `gs[j] == p`, and `p <= q` follows with no
further step. The second call, with `q` and `fs`, gives `q <= p`.

### A nonlinear fact about function-application terms

**R6 · a helper call `LtCancel(e1, e2, c);` at function-application terms** changes the
**context**: `e1 < e2` is known, and the nonlinear work was done once, in `LtCancel`'s own
context, on bare variables, where it needs an empty body. Written inline at `Fact(x)` and
`Fact(y)`, the same cancellation runs out of resource; the probe lemma states it on bare
variables, and there it verifies with an empty body. Which inline nonlinear claims about such
terms the verifier finds is hard to predict, so do not rely on it: a call works whatever the terms
are. Placeholders: `LtCancel(a, b, c)` (`c > 0 && a * c < b * c` gives `a < b`), `Fact`, `c >= 1`.

| Experiment | Verifier |
|---|---|
| probe `assert Fact(x) < Fact(y);` | ✗ out of resource `lemma R6_terms` |
| off R6 `LtCancel(Fact(x), Fact(y), c);` | ✗ out of resource `lemma R6_terms` |
| probe `lemma R6_bare(a: nat, b: nat, c: nat) requires c >= 1 && a * c < b * c ensures a < b { }` | ✓ known |

In `FactorizationUnique`, cancelling `p` from `Product(fs') * p == Product(gs') * p` inline runs
out of resource, whether you assert `Product(fs') == Product(gs')` or write no step. (A two-line
lemma with only that `requires` happens to verify it; inside `FactorizationUnique` it does not.)
Write a helper of your own on bare variables, above the lemma (outside the spec), and call it at
the products. Several forms work: the equality form (`a * c == b * c` gives `a == b`), or the
order form (`a * c <= b * c` gives `a <= b`) called twice, once each way.

## Traps

- **"Out of resource" is the usual error in this topic.** Here the empty stub gives postcondition
  errors first; out of resource appears later, for example without the cancel call. It does not
  mean the statement is false: it means the verifier gave up. Supply the missing fact: one nonlinear fact per lemma
  (R6), a toolkit call (R1), a case split, or a regrouping `assert`.
- **`Divides` is not `%`.** `Divides(d, n)` is an `exists`; `IsPrime` speaks about `%`. The step
  from one to the other is uniqueness of division, which the verifier never does by itself: even
  with the witness named, `n % d == 0` runs out of resource. Call `DivModUnique` (R1).
- **Euclidean, not truncating.** `-7 % 3 == 2` and `-7 / 3 == -3` in Dafny; C, Java and Rust give
  `-1` and `-2`. Here every number is a `nat`, so nothing needs a sign split.
- **A positive divisor in every `requires`.** `IsPrime`'s `n % d` is guarded by `2 <= d`, and
  each `DivModUnique` call must prove `m > 0` and `0 <= r < m` at its arguments.
- **`{:induction false}` on `FactorizationUnique` and `PrimeInProduct`.** Dafny's automatic
  induction is off, so the induction hypothesis is known only where you call the lemma on the
  prefixes (R3). An empty body fails with a postcondition error.
- **The witness's factor order matters** (R4). `assert Product(fs) == Product(fs') * p;` is true
  and does not give `Divides(p, Product(fs))`; `assert Product(fs) == p * Product(fs');` does.
- **Handle the empty sequences first.** `fs[..|fs| - 1]` on a possibly empty `fs` gives "upper
  bound below lower bound or above length of sequence". With both cases returned early, the mixed
  case (one empty, one not) needs no step: the nonempty product is at least 2.
- **Name `exists` values with their declared types** (Part 2). `var g: nat, …` after
  `BezoutExists`; with `g: int` the `DivisorOfPrime` call fails.
- **A passing `assert` becomes a known fact for the lines after it.** Run probes one at a time, or
  a probe can pass only because an earlier one was assumed.
- **"Could not be proved" does not mean false.** It means the verifier found no proof with what it
  knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| `x % m == r` from a witness equation `x == q * m + r`, `0 <= r < m` | `DivModUnique(x, m, q, r);` | R1 |
| close a branch whose `%` fact contradicts a known `forall` | the call that produces the `%` fact; nothing else | W1 |
| prove `!P(…)` | `if P(…) { …steps to a contradiction… }` | W1 |
| name the values of a lemma's `exists` | `L(e); var g: nat, x: int, y: int :\| Q(g, x, y);` (the declared types) | R2 |
| induction that returns a witness | `lemma {:induction false} L(s) returns (j: nat)`, and `j := L(s[..\|s\| - 1]);` in the branch where its `requires` hold | R3 |
| a witness for `exists k :: d == L * k` | `assert d == L * t;` with the factors in the predicate's order | R4 |
| compare a named position with the last element of a sorted sequence | nothing: the all-pairs sortedness does it once `s[j]` is a term | R5 |
| cancel a positive factor | a helper on bare variables with an empty body, such as `lemma LtCancel(a: int, b: int, c: int) requires c > 0 && a * c < b * c ensures a < b { }`, called at the big terms | R6 |
| a nonlinear fact about function applications (`Fact(x)`, `Product(s)`) | a helper lemma on bare variables, called at those terms | R6 |
| the induction hypothesis on shorter sequences | a call of the lemma itself on the prefixes, once its `requires` are known there | R3 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
