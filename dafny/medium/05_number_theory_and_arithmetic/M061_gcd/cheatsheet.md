# M061 · GCD by Euclid: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, lemmas, `requires`/`ensures`, `while` loops with invariants,
`exists`, `ghost predicate`, `%` and `/`. **New here:** proving an `exists` with a witness (and the
quotient as a witness), naming the witness of an `exists` you know (`:|`), lifting a one-value
lemma to every value with a forall statement, and using a `forall` fact at one chosen value.

Symbols: `d divides n` (the exercise's `Divides(d, n)`) means `n == d * k` for some integer `k`,
the **witness**. `x / y` and `x % y` for `y > 0` are the quotient and remainder:
`x == y * (x / y) + x % y` with `0 <= x % y < y`.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M061` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`, and "this proposition could not be proved" on the predicate's `exists`) | the verifier found no witness for an `exists` it must prove | an `assert` that states the body at an explicit witness (R1) |
| possible violation of postcondition of forall statement | the body of the forall statement does not prove its `ensures` for an arbitrary value | call the one-value lemma inside the body (R3) |
| this invariant could not be proved to be maintained by the loop | invariant + guard, then one pass of the body, do not give the invariant again | a forall statement in the body that proves the one-pass fact for every value (R3, W2) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |
| unresolved identifier: k (a resolution error: nothing in the file is verified) | a witness name used without the line that declares it | unpack first: `var k :\| P(k);` (R2) |

---

## Part 1 · `Gcd`

Statement: return `g` that divides both `a` and `b`, such that every common divisor of `a` and `b`
divides `g`. The proof follows Euclid's loop `x, y := y, x % y`: the common divisors of `(x, y)`
never change.

### Witnesses for `exists`

**R1 · a witness for an `exists` goal** changes the **goal**. To prove `exists k :: P(k)` the
verifier needs a term `t` with `P(t)` in front of it; it does not invent one. `assert P(t);` puts
`P(t)` in the context, and the `exists` follows. With `/` and `%` the witness is often the quotient:
for a modulus `m > 0` the verifier already knows `x == m * (x / m) + x % m` and
`0 <= x % m < m`. Placeholders: `Cong3(a, b)` = "`a - b` is a multiple of 3", `x: int`.

| Experiment | Verifier |
|---|---|
| probe `assert Cong3(x, x % 3);` | ✗ unknown |
| probe `assert x == 3 * (x / 3) + x % 3;` | ✓ known |
| probe `assert 0 <= x % 3 < 3;` | ✓ known |
| off R1 `assert x - x % 3 == 3 * (x / 3);` | ✗ postcondition `ensures Cong3(x, x % 3)` |

**R2 · `var k :| P(k);`** (assign such that) changes the **context**: it names a `k` with `P(k)`.
The verifier checks that one exists, which an `exists k :: P(k)` in the context guarantees (here
the `requires`). The first probe shows that the `exists` is already known before the `:|` line, but
it gives no name to `k`. The toggled step is the repack that needs that name: from
`a - b == 3 * k`, the witness for `b - a` is the term `-k` (R1). Without the `:|` line, `k` does not
exist and the step would not even resolve. Placeholders: `a b: int` with `Cong3(a, b)`.

| Experiment | Verifier |
|---|---|
| probe `assert exists k :: a - b == 3 * k;` | ✓ known |
| probe `assert a - b == 3 * k;` | ✓ known |
| off R2 `assert b - a == 3 * (-k);` | ✗ postcondition `ensures Cong3(b, a)` |

### One value to every value

**R3 · `forall t | R(t) ensures Q(t) { L(t); }`** (a forall *statement*) changes the **context**: it
proves `Q(t)` for an arbitrary `t` with `R(t)`, by calling a lemma at `t`, and afterwards
`forall t :: R(t) ==> Q(t)` is known. A lemma about one value becomes a fact about every value.
Without the range `| R(t)` it proves `Q(t)` for every `t`, and `Q` may be an `<==>` (W2). Inside the
body, `R(t)` is known. Placeholders: `b: int`, the lemma `R2_unpack`.

| Experiment | Verifier |
|---|---|
| probe `assert forall t :: Cong3(t, b) ==> Cong3(b, t);` | ✗ unknown |
| probe `assert Cong3(t, b);` | ✓ known |
| off R3 `R2_unpack(t, b);` | ✗ forall postcondition `forall t \| Cong3(t, b) ensures Cong3(b, t)` |

**R4 · using a `forall` fact at one value** changes the **context**. A fact
`forall t :: A(t) <==> B(t)` in the context is used at a value `v` when `v`'s terms appear; to get
`A(v)` from it, the verifier must know `B(v)`. In R4 the goal `Cong3(a, x)` is the left side at
`t = a`, so the step supplies the right side `Cong3(a, a)` with witness `0` (R1). The exercise ends
the same way: the invariant at `d = x`, with "x divides x" and "x divides 0" supplied.
Placeholders: `a x: int` and the `requires forall t :: Cong3(t, x) <==> Cong3(t, a)`.

| Experiment | Verifier |
|---|---|
| off R4 `assert a - a == 3 * 0;` | ✗ postcondition `ensures Cong3(a, x)` |
| probe `assert Cong3(a, a);` | ✓ known |

### Worked combinations

**W1 · R2 + R1, both directions of an `<==>` about one value:** adding 3 to `x` does not change which
`t` are congruent to `x`. Each direction sits under an `if` on its left side: unpack that side's
witness `k` (R2), then repack the other side with a witness computed from `k` (R1: `k - 1` one way,
`k + 1` the other). The exercise's one-pass helper has this shape, with two facts to unpack per
direction and the quotient `x / y` in the witness.

| Experiment | Verifier |
|---|---|
| off W1 `assert t - (x + 3) == 3 * (k - 1);` | ✗ postcondition `ensures Cong3(t, x) <==> Cong3(t, x + 3)` |
| off W1 `assert t - x == 3 * (k + 1);` | ✗ postcondition `ensures Cong3(t, x) <==> Cong3(t, x + 3)` |

**W2 · a loop whose invariant is quantified over every value:** "the set of `t` congruent to `x`
never changes", `forall t :: Cong3(t, x) <==> Cong3(t, a)`. One pass keeps it by R3: a forall
statement calling W1 at every `t`, placed *before* `x` is updated, so it relates the old `x` to the
new one. After the loop, R4 uses the invariant at `t = a`. Without the invariant both postconditions
fail; without the forall statement's call, the forall statement itself fails.

| Experiment | Verifier |
|---|---|
| off W2 `invariant forall t :: Cong3(t, x) <==> Cong3(t, a)` | ✗ postcondition `ensures Cong3(a, x)` · ✗ postcondition `ensures forall t :: Cong3(t, a) ==> Cong3(t, x)` |
| off W2 `W1_step(t, x);` | ✗ forall postcondition `forall t ensures Cong3(t, x) <==> Cong3(t, x + 3)` |
| probe `assert Cong3(a, x);` | ✗ unknown |
| off W2 `assert a - a == 3 * 0;` | ✗ postcondition `ensures Cong3(a, x)` |

The probe after the loop is the point of R4: the invariant holds, but it is not used at `t = a`
until `Cong3(a, a)` is supplied. The exercise combines W1 (the helper for one `d`) and W2 (the
loop, with `x % y` in place of `x + 3` and two divisibility facts on each side).

## Traps

- **The verifier never invents a witness.** Every proof of `Divides(d, n)` in your code ends with
  an `assert n == d * (…)` at an explicit term (R1), including the trivial ones: `x == x * 1` and
  `0 == x * 0`.
- **`Divides` is a ghost predicate** (an `exists` over all integers), so there is no compiled
  shortcut and no automatic unfolding to a witness: unpack with `:|` (R2), repack with `assert` (R1).
- **The forall statement goes before `x, y := y, x % y`.** It must talk about the current `x` and
  `y`; after the update the names refer to the new values.
- **The invariant is about every `d` at once.** A fact about one fixed `d` (or about `gcd`, which
  the exercise does not define) is not enough to give the second postcondition.
- **`decreases y` is guessed.** For `while y != 0` with `y: nat` Dafny finds the measure by itself;
  writing it is harmless.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact (usually a witness), not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| prove `Divides(d, n)` | `assert n == d * (witness);` | R1 |
| quotient and remainder, `y > 0` | known: `x == y * (x / y) + x % y`, `0 <= x % y < y` | R1 |
| use a known `Divides(d, n)` | `var i :\| n == d * i;` | R2 |
| a fact for every `d` from a lemma for one `d` | `forall d ensures Q(d) { L(d); }` | R3 |
| "common divisors never change" | `invariant forall d :: … x … y … <==> … a … b …` | W2 |
| one pass of that invariant | a helper lemma for one `d`, one `if` per direction | W1 |
| use the invariant at the answer `x` | supply the other side: `Divides(x, x)`, `Divides(x, 0)` | R4 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
