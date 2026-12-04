# M065 · Euclid's lemma and CRT uniqueness: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas, `requires`/`ensures`, `assert`, lemma calls, `var x :| P(x);`,
and an `exists` goal proved by asserting its body at a witness term. From M060: what the verifier
knows about `/` and `%`, and a nonlinear fact in a lemma of its own. From E089: the `Divides`
predicate and its witness `assert`. **New here:** a witness built from a Bezout certificate, a
witness that contains a quotient, a regrouping `assert` that makes a product of two numbers ONE
factor, a helper lemma that keeps a step out of a busy context, and naming witnesses before a
lemma call.

**Symbols.** Integers only: no `real` anywhere. `Divides(d, n)` means `n == d * k` for some
integer `k` (an `exists`, not `n % d == 0`). `m` and `n` are *coprime* (no common divisor but
`1` and `-1`); the exercise shows that by a *Bezout certificate*: integers `u`, `v` with
`m * u + n * v == 1`. *Euclid's lemma*: if `m` divides `n * k` and `m`, `n` are coprime, then `m`
divides `k`. The *Chinese remainder theorem* (CRT) says that for coprime `m, n > 0` the pair of
remainders (`x % m`, `x % n`) determines `x` in `0 .. m * n - 1`; this exercise proves the
"determines" half: uniqueness. `%` is Dafny's Euclidean remainder, in `0 .. m - 1` for `m > 0`
even when `x < 0` (`-7 % 3 == 2`, `-7 / 3 == -3`; C, Java and Rust give `-1` and `-2`).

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M065` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| Verification out of resource (L) | the verifier gave up on `L` within the resource limit. The statement may well be true: typically it would have to find a regrouping of a product, or the context holds too many facts for its search. The error points at the name, not at a line | write the regrouping as an `assert` (R3); move that step into a helper lemma of its own and call it (R4) |
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what is known at the end of that path does not imply that `ensures`. On a `Divides` goal: no witness term is in the proof | the witness `assert` (R1, R2); the missing call (W1) |
| a precondition for this call could not be proved (+ related location: the `requires`) | at the arguments you passed, the called lemma's `requires` is not known | the step that makes it known, before the call (W1) |
| assertion might not hold | the asserted fact is not known there. For a witness `assert`, usually the term is wrong | redo the algebra on paper |
| unresolved identifier: j | a name used before it is declared, e.g. a witness used before its `var j :\| …;` line. Nothing in the file is verified until it resolves | add the such-that line first (W1) |

---

## Part 1 · `EuclidLemma`

Statement: if `m * u + n * v == 1` and `m` divides `n * k`, then `m` divides `k`. On paper:
`k == k * 1 == k * (m * u + n * v) == m * (k * u) + (n * k) * v`, and `n * k` is a multiple of
`m`, so both parts are.

### A witness built from the certificate

**R1 · `assert p == a * (p * u) + b * (p * v);`** (a witness `assert`) changes the **goal**: the
`exists` goal now has a witness, and afterwards the context holds its body at the terms you
wrote, so the `exists` follows. The verifier multiplies out and uses the certificate in the
`requires` by itself (the first probe), but it never turns that into a witness: the terms are
yours to write. A wrong term is reported on the `assert` itself (the second probe: `u` where
`p * u` belongs). In the exercise there is one witness, `m` times a term, and the algebra also
uses the equation that names the witness of the hypothesis. Placeholders: `Walk(p, a, b)` says a
walker taking steps of length `a` and `b`, forward or back, can reach position `p`:
`exists i, j :: p == a * i + b * j`; `a * u + b * v == 1` is given.

| Experiment | Verifier |
|---|---|
| probe `assert p == p * (a * u + b * v);` | ✓ known |
| probe `assert p == a * u + b * (p * v);` | ✗ unknown |
| off R1 `assert p == a * (p * u) + b * (p * v);` | ✗ postcondition `ensures Walk(p, a, b)` |

### Worked combination

**W1 · name the witnesses, then call a lemma at them.** `u, v :| a * u + b * v == 1;` turns the
known `Walk(1, a, b)` into names, and the call `R1_scaled_certificate(p, a, b, u, v);` then has
its `requires` known and gives `Walk(p, a, b)`: if 1 is reachable, every position is. A name
proves nothing by itself (the probe sits between the two steps), and a name used before its
such-that line does not resolve. In `EuclidLemma`, the name is the witness `j` of
`Divides(m, n * k)`, and R1's kind of `assert` uses it. In `CrtUnique`, the names are the
witnesses of the `Divides` facts, and the call is `EuclidLemma`. Placeholders: as R1, with
`Walk(1, a, b)` given instead of the certificate.

| Experiment | Verifier |
|---|---|
| off W1 `u, v :\| a * u + b * v == 1;` | ✗ precondition `requires a * u + b * v == 1` |
| probe `assert Walk(p, a, b);` | ✗ unknown |
| off W1 `R1_scaled_certificate(p, a, b, u, v);` | ✗ postcondition `ensures Walk(p, a, b)` |

The guide declares `u, v` first (`var u, v := 0, 0;`) only so that the file still resolves when
the such-that line is off; in the exercise, `var j :| …;` declares and names in one line.

## Part 2 · `CrtUnique`

Statement: for `m, n > 0` with `m * u + n * v == 1`, two numbers `x`, `y` in `0 .. m * n - 1`
with `x % m == y % m` and `x % n == y % n` are equal. On paper: `m` and `n` both divide `x - y`;
by Euclid's lemma `m * n` divides it; and the only multiple of `m * n` strictly between
`-(m * n)` and `m * n` is `0`.

### A witness that contains a quotient

**R2 · `assert x == m * (x / m) + (x % m) * 1;`** changes the **goal** in the same way as R1: the
`exists` gets a witness. For `m > 0` the verifier knows `x == m * (x / m) + x % m` with no step
(the probe; M060 R1), so `x / m` is a term you may use in a witness. The `exists` still needs
the body written at the terms. In the exercise, two equal remainders cancel in `x - y`, and the
two quotients make the witness. Placeholders: `Walk` as in R1, `m > 0`; the walker takes `x / m`
steps of length `m` and one step of length `x % m`.

| Experiment | Verifier |
|---|---|
| probe `assert x == m * (x / m) + x % m;` | ✓ known |
| off R2 `assert x == m * (x / m) + (x % m) * 1;` | ✗ postcondition `ensures Walk(x, m, x % m)` |

### A regrouping assert

**R3 · `assert (c * a) * b == c * (a * b);`** changes the **context**: the regrouped form is
known. A product of three numbers can be grouped in several ways, and the verifier compares only
what is written. "A positive multiple of `p` is at least `p`" it proves by itself when `p` is ONE
factor (the first probe lemma). Written as `(c * a) * b`, the product `a * b` is not a factor, and
the bound fails. The regrouping is easy to prove (the first probe); the verifier just never writes
it for you. A single factor `p` gives a second bound fact for free (the second probe lemma): a
multiple `t * p` strictly between `-p` and `p` is `0`, whatever the sign of `t`. That is the
fact the exercise's last step needs, and there too the product of the two moduli has to become
one factor first.
Placeholders: `a b c: int`, all `> 0`, with `x == (c * a) * b` given; the probe lemmas have
their own `p > 0`, a multiplier `c > 0` or `t`, and the multiple `x` or `d`.

| Experiment | Verifier |
|---|---|
| probe `assert x == c * (a * b);` | ✓ known |
| off R3 `assert (c * a) * b == c * (a * b);` | ✗ postcondition `ensures x >= a * b` |
| probe `lemma R3_one_factor(p: int, c: int, x: int) requires p > 0 && c > 0 && x == c * p ensures x >= p { }` | ✓ known |
| probe `lemma R3_zero(p: int, t: int, d: int) requires p > 0 && -p < d < p && d == t * p ensures d == 0 { }` | ✓ known |

### A helper lemma for a busy context

**R4 · a call `R3_regroup(a, b, c, x - y);`** changes the **context**: the helper's `ensures` at
those arguments becomes known, and its body was proved once, in its own small context. The
verifier's search for a nonlinear fact gets slower with every fact in view. Below, the `requires`
carry three remainder facts and two `exists`, none needed for the goal: R3's `assert` written
here instead of the call runs out of resource (the probe lemma), while the call verifies.
Placeholders: as R3, plus `w: int`, `y >= 0`, remainder facts about `x`, `y`, `w`, and
`Walk(x, a, b)`, `Walk(y, a, b)`, with `x - y == (c * a) * b`.

| Experiment | Verifier |
|---|---|
| off R4 `R3_regroup(a, b, c, x - y);` | ✗ out of resource `lemma R4_busy_context` |
| probe `lemma R4_inline(x: int, y: int, a: int, b: int, c: int, w: int) requires a > 0 && b > 0 && c > 0 && y >= 0 && x % a == w % a && y % b == w % b && x % b == y % a && Walk(x, a, b) && Walk(y, a, b) && x - y == (c * a) * b ensures x >= a * b { assert (c * a) * b == c * (a * b); }` | ✗ out of resource `lemma R4_inline` |

`CrtUnique` uses the entries in the SKELETON's order: R2 once per modulus, then W1 (name a
witness, call `EuclidLemma` at it, name the witness of its `ensures`), then R3 inside an R4
helper. After the first two steps the context holds two remainder facts, three `Divides`
facts and the certificate: that is why the last step needs its own lemma. The call to
`EuclidLemma` needs no extra step for its `requires`: "`m` divides `n * l`" is known as soon as
"`m` divides `x - y`" and `x - y == n * l` are, because the two terms are equal.

## Traps

- **"Out of resource" is the expected first error in this topic.** It does not mean the statement
  is false: the verifier gave up. The fix is one nonlinear fact per lemma, a case split, or a
  regrouping `assert`. Here it appears in `CrtUnique` before its last step (in `EuclidLemma`, and
  on the empty bodies, the first error is a postcondition instead): the last step written
  inline, even with its regrouping `assert`, runs out of resource; the same `assert` in a helper
  lemma of its own verifies.
- **"Could not be proved" does not mean false** either. It means the verifier found no proof with
  what it knows: here, usually, no witness term for a `Divides`.
- **The step-3 helper must take `x - y` in the form you have, and regroup inside.** A helper whose
  `requires` asks for `x - y` as `(m * n) * t` verifies with an empty body, but then the
  regrouping has to be proved in `CrtUnique`, and that runs out of resource.
- **Several answers work.** Step 1 of `CrtUnique` may be a helper lemma called once per modulus,
  or one witness `assert` per modulus inline; both verify. The step-3 helper may regroup, or call
  the GIVEN `DivModUnique` at `m * n`: both verify. What matters is which facts each helper
  receives, not its exact signature.
- **A wrong witness term gives "assertion might not hold" on that `assert`,** and no
  postcondition error: a failed `assert` is assumed afterwards. Fix the first error first.
- **`Divides` is an `exists`, not `%`.** `Divides(m, x - y)` needs a witness; it does not follow
  from `x % m == y % m` without one, and the converse direction (`Divides(d, n) ==> n % d == 0`)
  runs out of resource without the GIVEN `DivModUnique`.
- **Euclidean, not truncating.** `-7 % 3 == 2` and `-7 / 3 == -3` in Dafny; C, Java and Rust give
  `-1` and `-2`. `x - y` may be negative, but `x / m` and `x % m` still decompose `x` with
  `0 <= x % m < m`, so the quotient witness needs no sign split.
- **A positive divisor in every `requires`.** Every `%` here has `m > 0` or `n > 0` in scope; a
  helper of yours that mentions `x % m` needs `m > 0` in its own `requires`, or `x % m` is itself
  an error ("possible division by zero").
- **No standard library.** `import opened Std.Arithmetic.DivMod` gives "module Std does not exist"
  under the checker's flags. `MulLe` and `DivModUnique` are GIVEN below a
  `// GIVEN (proved in division_is_unique)` banner. `MulLe` is there only because
  `DivModUnique`'s proof calls it; a proof of this exercise may use neither.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a `Divides(d, e)` / `exists` goal | `assert e == d * (term);` with the witness term written out | R1 |
| a witness from a certificate `m * u + n * v == 1` | `k == k * 1`, replace `1` by the certificate, multiply out on paper | R1 |
| a witness that uses a quotient | `x / m` is a term: `x == m * (x / m) + x % m` is known for `m > 0` | R2 |
| name the witness of a known `exists` | `var j :\| n * k == m * j;` | W1 |
| use a lemma whose `requires` is an `exists` you hold | name the witness, then call the lemma at it | W1 |
| make a product of two numbers ONE factor | `assert (c * a) * b == c * (a * b);` (regrouping) | R3 |
| "a multiple of `p` strictly between `-p` and `p` is 0" | known once `p` is one factor, in a small context | R3, R4 |
| a step that runs out of resource only in a busy proof | a helper lemma with just the facts it needs, called there | R4 |
| `x / M == q`, `x % M == r` from `x == q * M + r`, `0 <= r < M` | `DivModUnique(x, M, q, r);` (GIVEN) | M060 R1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
