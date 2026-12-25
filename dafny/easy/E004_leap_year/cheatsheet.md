# E004 · Leap year: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma or predicate **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** E001–E003: methods, `ensures`, `if`, functions with an expression body, and the
operators `&& || !`. **New here:** lemmas (a proof, not code), `requires` (a precondition, which
adds `P` to the context), predicates, the remainder operator `%`, and test lemmas that check a
definition on concrete values.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny E004` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | the lemma's `ensures` does not follow from what the verifier knows; for a test lemma, the predicate gives a wrong answer on one of the listed values | find the value in that `ensures` that comes out wrong, and fix the rule of the predicate that decides it |
| related location: this proposition could not be proved (pointing into a predicate body) | the part of the body that made the predicate false on the failing value; a predicate that is wrongly true shows up only as the failing `ensures`, with no location in the body | that rule is the one to fix |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |
| Ambiguous use of && and \|\|. Use parentheses to disambiguate. | a parse error: Dafny does not let `&&` and `\|\|` stand side by side without parentheses | write `a && (b \|\| c)` or `(a && b) \|\| c`, whichever you mean |

---

## Part 1 · `IsLeap`

Statement: `IsLeap(y)` holds when `y` is divisible by 4, except century years (divisible by 100),
except centuries divisible by 400. `LeapTests` checks it on six years; `LeapPeriodic` checks that
it repeats every 400 years, for every integer `y`; `LeapRules` checks each rule on every `y`.

### Lemmas

**R1 · `lemma L(x: int) requires P ensures Q { }`** changes the **goal list**. A lemma is a proof,
not code: its `ensures` must hold for every `x` that satisfies its `requires`, and the `requires`
adds `P` to the **context**. With an empty body `{ }` the verifier must prove `Q` from `P` alone.
When it can, there is nothing to write. All three lemmas of the exercise are of this kind, with
frozen empty bodies. Placeholders: `x: int`, `requires x > 3`, `ensures 2 * x > 6`.

| Experiment | Verifier |
|---|---|
| off R1 `requires x > 3` | ✗ postcondition `ensures 2 * x > 6` |
| probe `assert x > 0;` | ✓ known |
| probe `assert x > 5;` | ✗ unknown |

`x > 0` follows from the `requires`, `x > 5` does not (`x` may be 4).

### Predicates and test lemmas

**R2 · `predicate P(x: int) { body }`** is a function returning `bool`. It changes the **context**
at every use: `P(e)` unfolds to the body with `x` replaced by `e`. A lemma whose `ensures` names
concrete values, such as `ensures P(15) && !P(12)`, is a **test**: its empty body verifies exactly
when the body gives those answers. Dafny lets a conjunction start with `&&` (and a disjunction with
`||`), one rule per line: `{ && 13 <= age && age <= 19 }` written over two lines. Placeholders: the
predicate `Teen(age)` = 13 to 19 inclusive, the test lemma `R2_tests`.

| Experiment | Verifier |
|---|---|
| off R2 `&& 13 <= age` | ✗ postcondition `ensures !Teen(12) && !Teen(20)` |
| off R2 `&& age <= 19` | ✗ postcondition `ensures !Teen(12) && !Teen(20)` |
| probe `assert Teen(15);` | ✓ known |
| probe `assert Teen(21);` | ✗ unknown |

Each rule is needed by one test value: without the lower bound `Teen(12)` holds, without the upper
bound `Teen(20)` holds. A failing probe on a predicate also points at the rule that made it false
(here `&& age <= 19`).

### Remainder

**R3 · `x % m`** for a constant `m > 0` is always in `0 .. m - 1`, also for negative `x`
(`-7 % 4 == 1`, because `-7 == 4 * (-2) + 1`; C would give `-3`). `x % m == 0` says "`m` divides
`x`". The verifier knows these facts by itself for a constant `m`. The step of this entry is the
hypothesis `requires x % 10 == 3` that the `%` facts are derived from; the `%` reasoning itself
needs no step of yours (the ✓ probes show this): from `x % 10 == 3` the verifier gets `x % 5 == 3`
and `x % 2 == 1` alone. Placeholders: `x: int`, `requires x % 10 == 3`.

| Experiment | Verifier |
|---|---|
| off R3 `requires x % 10 == 3` | ✗ postcondition `ensures x % 5 == 3` |
| probe `assert x % 2 == 1;` | ✓ known |
| probe `assert (x + 20) % 10 == 3;` | ✓ known |
| probe `assert -7 % 4 == 1;` | ✓ known |
| probe `assert -7 % 4 == -3;` | ✗ unknown |

Adding a multiple of `m` never changes `x % m` (the `x + 20` probe). That is why a lemma like
`LeapPeriodic` needs no proof from you, even for negative years.

### Worked combinations

**W1 · R1 + R2 + R3:** days are numbered `0, 1, 2, …` with `d % 7 == 0` a Monday. The market opens
Monday to Friday, except every 10th day. A rule with an exception is the rule `&&` the exception
negated: `&& d % 7 < 5 && d % 10 != 0`. `W1_tests` checks four days. `W1_period` is about every `d`:
`MarketDay(d) == MarketDay(d + 70)` verifies with an empty body, because 70 is a multiple of both 7
and 10.

| Experiment | Verifier |
|---|---|
| off W1 `&& d % 7 < 5` | ✗ postcondition `ensures !MarketDay(5) && !MarketDay(10)` |
| off W1 `&& d % 10 != 0` | ✗ postcondition `ensures !MarketDay(5) && !MarketDay(10)` |
| probe `assert MarketDay(d) == MarketDay(d + 7);` | ✗ unknown |
| probe `assert MarketDay(d) == MarketDay(d + 140);` | ✓ known |

The period lemma does not catch a missing rule (dropping one only makes the predicate repeat more
often); the test lemma does. The period must be a multiple of every divisor the predicate uses: 7
alone is not a period, because day 10 is closed and day 17 is open.

The exercise combines them: a predicate built from `%` rules (R2, R3), with an exception that has
an exception of its own, checked by a test lemma, a period lemma and a lemma with one `ensures` per
rule, whose bodies are empty (R1, W1).

## Traps

- **`&&` and `||` side by side need parentheses.** `a && b || c` is a parse error in Dafny
  ("Ambiguous use of && and ||"), not a precedence question. Which grouping you write decides
  which years are leap years.
- **The lemmas are the only check.** A predicate that is wrong on one test year fails with "a
  postcondition could not be proved" on the `ensures` line holding that year; the other `ensures`
  line may still pass. One that is wrong on other years only fails in `LeapRules`, on the rule it
  breaks (or with "Verification out of resource" there, when no counterexample is found in time).
- **`%` on a negative number is never negative** for a positive divisor: `-1 % 4 == 3`. Dafny's `%`
  is not C's.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a proof that needs no code | `lemma L(x: int) requires P ensures Q { }` | R1 |
| a yes/no definition | `predicate P(x: int) { … }` | R2 |
| check a definition on values | `lemma Tests() ensures P(15) && !P(12) { }` | R2 |
| one rule per line | `{ && rule1 && rule2 }` or `{ \|\| case1 \|\| case2 }`, split over lines | R2 |
| "m divides x" | `x % m == 0` | R3 |
| a rule with an exception | `rule && !exception` | W1 |
| mix `&&` and `\|\|` | parentheses: `a && (b \|\| c)` | W1 |
| a fact for every value, proved alone | `lemma L(x: int) ensures … { }` | R1, W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
