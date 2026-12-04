# E089 · Common divisors divide linear combinations: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas with `requires`/`ensures`, `assert`, `exists`, and
`ghost predicate` (a predicate that exists only for the verifier, so its body may quantify over
every `int`). **New here:** divisibility as an `exists` (`Divides`, the definition every later
number-theory problem uses), naming and supplying witnesses when the factor is a variable (so the
arithmetic multiplies unknowns), and combining two witnesses into one.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny E089` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`, and "this proposition could not be proved" on the predicate's `exists`) | the verifier found no witness for the `exists` inside the `ensures` | assert the `exists`'s body at a concrete term (R2) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it (here: the `:\|` line that makes the name mean something, R1) |
| Verification out of resource | the verifier gave up within the resource limit; with `%` or `/` by a variable it usually means a fact about remainders it cannot derive alone | state the fact you need as its own lemma, or avoid `%` (keep `Divides` as an `exists`) |
| cannot establish the existence of LHS values that satisfy the such-that predicate | a `:\|` asks for a value the context does not say exists | `:\|` only on a fact that is known, e.g. the body of an `exists` in a `requires` |
| unresolved identifier: i | a resolution error: `i` was never declared (the `:\|` line is missing), and nothing in the file is verified | declare it with `var i :\| …;` before the line that uses it |

---

## Part 1 · `DividesLinear`

Statement: if `d` divides `a` and `d` divides `b`, then `d` divides `a * x + b * y` for all
integers `x`, `y` (a *linear combination* of `a` and `b`). `Divides(d, n)` is the ghost predicate
`exists k :: n == d * k`: `n` is `d` times some integer. It is not `n % d == 0`, and it allows any
`d`: `Divides(0, n)` holds exactly when `n == 0`, and `Divides(-3, 6)` holds with `k = -2`.

### Obtaining a witness

**R1 · `k :| P(k);` (assign such that)** changes the **context**: afterwards `k` is a value with
`P(k)`. The verifier must know that such a value exists, otherwise the line itself fails ("cannot
establish the existence of LHS values …"). Placeholder: `Reach(p, o, s)` means position `p` is a
whole number of steps of length `s` away from the start `o`,
`ghost predicate Reach(p: int, o: int, s: int) { exists k :: p == o + s * k }`. From
`requires Reach(p, o, s)` the verifier knows `p == o + s * (something)`, but that something has no
name of its own. The `:|` line gives it one. Usually you declare and choose at once:
`var k :| p == o + s * k;`. In the guide, `k` is declared first (as `0`) only so that the file
still resolves with the step commented out. Other placeholders: `requires s > 0` (needed only by
the `%` probe), `ensures Reach(p + 2 * s, o, s)`, and the line after the step,
`assert p + 2 * s == o + s * (k + 2);` (an R2 step).

| Experiment | Verifier |
|---|---|
| probe `assert Reach(p, o, s);` | ✓ known |
| probe `assert p == o + s * k;` | ✗ unknown |
| off R1 `k :\| p == o + s * k;` | ✗ assertion `assert p + 2 * s == o + s * (k + 2);` |
| probe `assert (p - o) % s == 0;` | ✗ out of resource `lemma R1_such_that(p: int, o: int, s: int)` |

Before the step, `Reach(p, o, s)` is known but `k` is still `0`, so `p == o + s * k` is not. After
the step, `p - o == s * k` is known, yet "so `(p - o) % s == 0`" is beyond the verifier: a remainder
by a variable modulus needs a lemma (uniqueness of Euclidean division). That is why the exercise's
`Divides` is an `exists` and not a `%` test.

### Supplying a witness

**R2 · `assert P(t);` for a goal `exists k :: P(k)`** changes the **goal**: the verifier does not
invent a value for `k`, so you name a term `t`, even when `t` is just the name you obtained with
R1. Proving `P(t)` is then an ordinary goal, and here it is the easy part: the verifier substitutes
what it knows and multiplies out both sides, products of unknowns included
(`(o + s * k) * x == o * x + (s * x) * k`). Afterwards the **context** holds `P(t)`, from which
`exists k :: P(k)` follows. Placeholders: `x: int`, `ensures Reach(p * x, o * x, s * x)` (scaling a
track by `x` scales its start and its step), the witness `t = k`.

| Experiment | Verifier |
|---|---|
| off R2 `assert p * x == o * x + (s * x) * k;` | ✗ postcondition `ensures Reach(p * x, o * x, s * x)` |

### Worked combinations

**W1 · R1 + R2 with two hypotheses:** two positions `p`, `q` on the same track are a whole number
of steps apart, `Reach(p - q, 0, s)`; the start `o` cancels. One `var … :|` per hypothesis names
its witness (R1), then one `assert` supplies a single witness for the conclusion, a term in both
names (R2).

| Experiment | Verifier |
|---|---|
| probe `assert p == o + s * i && q == o + s * j;` | ✓ known |
| off W1 `assert p - q == s * (i - j);` | ✗ postcondition `ensures Reach(p - q, 0, s)` |

The exercise has the same shape: two hypotheses, two names, one combined witness.

## Traps

- **Names alone prove nothing.** After `var i :| a == d * i;` and `var j :| b == d * j;` the
  postcondition still fails: the verifier knows both equations but does not look for the number
  `k` with `a * x + b * y == d * k`. Write that term.
- **Witnesses do not add up by themselves.** Asserting `a * x == d * (i * x)` and
  `b * y == d * (j * y)` separately verifies, and the postcondition still fails. Even
  `assert Divides(d, a * x);` fails with only `i` in hand. The `exists` in the goal is about the
  whole sum, so it needs one witness for the whole sum.
- **Do not divide to find the witness.** `(a * x + b * y) / d` is rejected ("possible division by
  zero"): `d` may be `0`. Build the witness from the names `i` and `j`.
- **`Divides` is not `%`.** Even with `d > 0` and the witness named, `n % d == 0` does not follow by
  itself (the guide's `%` probe runs out of resource). Later problems in this topic get that
  bridge as a proved lemma.
- **"Out of resource" is a normal first error in this topic.** Number-theory goals multiply
  unknowns; when a proof runs out of resource, split it into one nonlinear fact per assert or lemma.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows: here, usually a missing witness term.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| name the witness of a known `exists k :: P(k)` | `var k :\| P(k);` | R1 |
| prove `exists k :: P(k)` | `assert P(t);` with a concrete term `t` | R2 |
| `Divides(d, a)` and `Divides(d, b)` in, one `Divides` out | one `var … :\|` per hypothesis, then `assert` the conclusion's body at one term in those names | W1 |
| a witness with a variable factor | write it multiplied out as you like; the verifier checks a small polynomial identity like this by itself | R2 |
| `n % d == 0` from `Divides(d, n)` | not automatic (out of resource); needs a lemma | R1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
