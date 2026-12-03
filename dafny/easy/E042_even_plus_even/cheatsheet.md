# E042 · Even plus even: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas with `requires`/`ensures`, `assert`, `exists`, and
`ghost predicate` (a predicate that exists only for the verifier, so its body may quantify over
every `int`). **New here:** naming the witness of a known `exists` with `:|` (assign such that),
and supplying a witness for an `exists` goal.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny E042` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`, and "this proposition could not be proved" on the predicate's `exists`) | the verifier found no witness for the `exists` inside the `ensures` | assert the `exists`'s body at a concrete term (R2) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it (here: the `:\|` line that makes the name mean something, R1) |
| cannot establish the existence of LHS values that satisfy the such-that predicate | a `:\|` asks for a value the context does not say exists | `:\|` only on a fact that is known, e.g. the body of an `exists` in a `requires` |
| unresolved identifier: i | a resolution error: `i` was never declared (the `:\|` line is missing), and nothing in the file is verified | declare it with `var i :\| …;` before the line that uses it |

---

## Part 1 · `EvenAdd`

Statement: if `a` and `b` are even, so is `a + b`, where `Even(n)` is the ghost predicate
`exists k :: n == 2 * k`.

### Obtaining a witness

**R1 · `k :| P(k);` (assign such that)** changes the **context**: afterwards `k` is a value with
`P(k)`. The verifier must know that such a value exists, otherwise the line itself fails ("cannot
establish the existence of LHS values …"). Placeholder: `Mult3(n)` means `n` is a multiple of 3,
`ghost predicate Mult3(n: int) { exists k :: n == 3 * k }`. From `requires Mult3(n)` the verifier
already knows that `n == 3 * (something)`, but that something has no name of its own. The `:|` line
gives it one. Usually you declare and choose at once: `var k :| n == 3 * k;`. In the guide, `k` is
declared first (as `0`) only so that the file still resolves with the step commented out. Other
placeholders: `ensures Mult3(n + 3)`, and the line after the step, `assert n + 3 == 3 * (k + 1);`
(an R2 step).

| Experiment | Verifier |
|---|---|
| probe `assert Mult3(n);` | ✓ known |
| probe `assert n == 3 * k;` | ✗ unknown |
| probe `var j :\| n + 3 == 3 * j;` | ✗ unknown |
| off R1 `k :\| n == 3 * k;` | ✗ assertion `assert n + 3 == 3 * (k + 1);` |
| probe `assert k == n / 3;` | ✓ known |

Before the step, `Mult3(n)` is known but `k` is still `0`, so `n == 3 * k` is not. The third probe
fails because `:|` cannot pick a value the context does not promise: "`n + 3` is a multiple of 3" is
the goal, not a known fact. After the step, `k` is pinned down: the only such value is `n / 3`.

### Supplying a witness

**R2 · `assert P(t);` for a goal `exists k :: P(k)`** changes the **goal**: the verifier does not
invent a value for `k`, so you name a term `t`. Proving `P(t)` is an ordinary goal, and afterwards
the **context** holds `P(t)`, from which `exists k :: P(k)` follows. The term is usually built from
names obtained with R1. Placeholders: `m: int`, `ensures Mult3(6 * m)`, the witness `t = 2 * m`.

| Experiment | Verifier |
|---|---|
| off R2 `assert 6 * m == 3 * (2 * m);` | ✗ postcondition `ensures Mult3(6 * m)` |

### Worked combinations

**W1 · R1 + R2:** the product of two perfect squares is a perfect square,
`Sq(n) = exists k :: n == k * k`. One `var … :|` per hypothesis names its witness (R1, the short
form), then one `assert` supplies the conclusion's witness as a term in those names (R2).

| Experiment | Verifier |
|---|---|
| off W1 `assert a * b == (i * j) * (i * j);` | ✗ postcondition `ensures Sq(a * b)` |

## Part 2 · `EvenTimes`

Statement: if `a` is even, so is `a * b` for every `b`. The same two moves as Part 1, with one
hypothesis: R1 once, then R2 with a witness built from the new name and `b`.

## Traps

- **The verifier knows the hypothesis's `exists`, but not a name for its witness.** Without a name,
  the only way to write the witness is through an expression like `a / 2` (the guide's probe
  `assert k == n / 3;` shows that this is the same number). `:|` gives it a name directly. Using a
  name you never declared, like `i` in `2 * (i + j)`, is a resolution error ("unresolved
  identifier"), and it stops all verification of the file.
- **It never invents the conclusion's witness.** With the names `i` and `j` in hand but no
  `assert`, `Even(a + b)` still fails ("a postcondition could not be proved"). Write the term.
- **`:|` only picks what is known to exist.** `var j :| n + 3 == 3 * j;` before the proof is done
  fails with "cannot establish the existence of LHS values that satisfy the such-that predicate".
- **A witness term can help a probe above it.** Dafny checks a whole lemma as one formula, so a term
  written anywhere in it is visible everywhere. `assert Mult3(6 * m);` placed just *before*
  `assert 6 * m == 3 * (2 * m);` verifies, because the term `3 * (2 * m)` is in the lemma; with that
  later line removed it fails. To see what a step adds, take the step out rather than probing above it.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows: here, usually a missing witness term.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| name the witness of a known `exists k :: P(k)` | `var k :\| P(k);` | R1 |
| prove `exists k :: P(k)` | `assert P(t);` with a concrete term `t` | R2 |
| `exists` in, `exists` out | one `var … :\|` per hypothesis, then `assert` the conclusion's body at a term in those names | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
