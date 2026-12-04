# E091 · A composite witness: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas with `requires` and `ensures`, `assert`, ghost predicates, and
Dafny's `%` (the Euclidean remainder: with a positive modulus it lies in `0 .. modulus - 1`).
**New here:** the topic's shared `IsPrime`, refuting a forall with one concrete counterexample,
and why the counterexample must appear as the term the forall's body uses (its trigger).

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails), or the errors it causes |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny E091` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | the verifier found no counterexample to the forall inside the negated predicate; it tried only terms already in the proof | mention the counterexample as the forall's own term, e.g. `assert 21 % 7 == 0;` (R1, R2) |
| assertion might not hold | the asserted fact is not known there; for an `exists`, no witness term is in the proof yet | the step that supplies the witness (R1) |

---

## Part 1 · `NotPrime91`

Statement: `IsPrime(n)` is `n >= 2 && forall d :: 2 <= d < n ==> n % d != 0`: `n` is at least 2
and no `d` in `2 .. n - 1` divides it (`n % d` is Dafny's remainder; `d >= 2` there, so the
modulus is positive). It is the shared definition of this topic (number theory), a
`ghost predicate`, so only specs and proofs use it. Prove `!IsPrime(91)`. The lemma has no
parameters, so there is no induction and no `{:induction false}`.

### Refuting a forall

**R1 · `assert 21 % 7 == 0;` (a counterexample)** changes the **goal**: the negation of a forall
predicate, `!SevenFree(20, 30)`, unfolds to an exists, "some `x` with `20 <= x < 30` has
`x % 7 == 0`". The verifier never searches for that `x`, not even among ten candidates. The assert
hands it one: the forall at `x = 21` says `21 % 7 != 0`, and the assert contradicts it. The other
direction needs no step: a forall with literal bounds is checked by the verifier by itself
(`R1_holds`). Placeholders: `SevenFree(lo, hi) = forall x :: lo <= x < hi ==> x % 7 != 0` (no
multiple of 7 in `lo .. hi - 1`), `AllRem1(n, hi) = forall m :: 2 <= m < hi ==> n % m == 1`.

| Experiment | Verifier |
|---|---|
| probe `assert SevenFree(15, 21);` | ✓ known |
| probe `assert AllRem1(61, 7);` | ✓ known |
| probe `assert exists x :: 20 <= x < 30 && x % 7 == 0;` | ✗ unknown |
| off R1 `assert 21 % 7 == 0;` | ✗ postcondition `ensures !SevenFree(20, 30)` |

The third probe, before the step, is the goal written out as an exists: unknown until the witness
is mentioned.

### The witness is a term

**R2 · mentioning the term `21 % 7`** changes the **context**: a forall in the context is applied
only at terms that occur in the proof and match its body's shape, here `x % 7` (the trigger). So
what refutes the forall is the term, not the fact asserted about it: `var r := 21 % 7;` works as
well as the assert. A product `21 == 3 * 7`, or a variable known to equal 21, mentions no `_ % 7`
and does not help. A hypothesis that mentions `n % 7` does. Placeholders: `SevenFree` as in R1.

| Experiment | Verifier |
|---|---|
| off R2 `var r := 21 % 7;` | ✗ postcondition `ensures !SevenFree(20, 30)` |
| probe `lemma R2_product() ensures !SevenFree(20, 30) { assert 21 == 3 * 7; }` | ✗ unknown |
| probe `lemma R2_value(n: int) requires n == 21 ensures !SevenFree(20, 30) { }` | ✗ unknown |
| probe `lemma R2_hyp(n: int) requires 20 <= n < 30 && n % 7 == 0 ensures !SevenFree(20, 30) { }` | ✓ known |

### Worked combinations

**W1 · R1 + R2 with the modulus as the bound variable:** `!AllRem1(25, 6)` asks for a modulus `m`
in `2 .. 5` with `25 % m != 1`. The term to mention is `25 % m` at that `m`, which is 5. An
instance that is not a counterexample (`25 % 4 == 1` holds) is a term too, but the forall is true
there and refutes nothing. Placeholders: `AllRem1` as in R1.

| Experiment | Verifier |
|---|---|
| off W1 `assert 25 % 5 == 0;` | ✗ postcondition `ensures !AllRem1(25, 6)` |
| probe `lemma W1_not_a_witness() ensures !AllRem1(25, 6) { assert 25 % 4 == 1; }` | ✗ unknown |

The exercise is W1 on `IsPrime`: the bound variable `d` is the modulus, so the term is `91 % d`
at a divisor `d` of 91.

## Traps

- **The verifier does not factor 91.** `!IsPrime(91)` fails with an empty body even though 91 has
  only 89 candidates, and so does `!IsPrime(15)` (even `!IsPrime(4)`). It proves `IsPrime(13)`
  and `IsPrime(97)` with no step: a forall that holds is checked, a counterexample is never
  searched for.
- **`assert 91 == 7 * 13;` is not a witness.** It mentions no remainder `91 % d`, so the forall is
  never applied at 7 or 13 (R2's `R2_product` probe).
- **The witness must divide 91.** An assert about `91 % 2` (which is 1) mentions a term, but the
  forall holds there (W1's `W1_not_a_witness` probe). Either 7 or 13 works.
- **Symbolic cases can need no step.** A lemma such as "an even `n > 2` is not prime" verifies with
  an empty body: its `requires n % 2 == 0` already mentions the term `n % 2`. A literal `n`
  mentions nothing (R2's `R2_hyp` and `R2_value` probes).
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| prove a forall predicate holds on literal bounds | nothing: the verifier checks it by itself | R1 |
| refute a forall (prove `!P` for a forall predicate `P`) | `assert <body's term at the counterexample> == …;` | R1 |
| refute `IsPrime(n)` for a literal `n` | `assert n % d == 0;` with a literal divisor `d`, `2 <= d < n` | R1, W1 |
| make a forall apply at a value | mention the body's term there: `var r := 21 % 7;` or an assert about it | R2 |
| an exists goal | the witness term in the proof, then the exists follows | R1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
