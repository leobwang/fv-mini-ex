# E016 · A square witness: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, `requires`/`ensures`, recursive functions, and lemmas whose
empty body verifies (E004). **New here:** writing a lemma body as a proof, `assert` as a proof
step, and giving the verifier a **witness** for an existential `exists x :: P(x)` (a value `c`
with `P(c)`).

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny E016` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end of the lemma does not imply that `ensures`; for an `exists`, usually no witness term was seen | an `assert` that names the witness (R2), or a step that supplies the missing fact (R1) |
| assertion might not hold | the asserted fact is not known there: it is false (a wrong witness), or it needs a step first | check the value; add the step before it (R1) |

---

## Part 1 · `SquareWitness`

Statement: there is a positive integer `k` whose square is 144.

### The proof and its steps

**R1 · a lemma body, and `assert F;` as a proof step.** A lemma is a proof, not code: nothing
runs, and its `ensures` are the **goal list**. The body is the proof. `assert F;` adds a **goal**
(prove `F` here, from what is known so far) and then changes the **context**: `F` is known for the
lines after it. A step bridges a gap the verifier cannot cross in one go. In the guide that gap is
three unfoldings of the recursive `Tri` (the verifier unfolds about two by itself). Placeholders:
`n: nat`, `Tri(n) = 0 + 1 + … + n`.

| Experiment | Verifier |
|---|---|
| probe `assert Tri(n + 3) == Tri(n) + 3 * n + 6;` | ✗ unknown |
| probe `assert Tri(n + 3) == Tri(n + 1) + 2 * n + 5;` | ✓ known |
| off R1 `assert Tri(n + 1) == Tri(n) + n + 1;` | ✗ postcondition `ensures Tri(n + 3) == Tri(n) + 3 * n + 6` |

The second probe is two unfoldings, which the verifier does alone; the step adds the third.

### The witness

**R2 · a witness for `exists x :: P(x)`** changes the **context**. The verifier never guesses a
value for `x`. It tries only terms that already appear in the proof, and only those that match the
term inside the existential: `Tri(_)` in the guide, `k * k` (a number times itself) in the
exercise. `assert P(c);` for a concrete `c` puts that term in the proof and proves `P(c)`, and
then `exists x :: P(x)` follows with `x = c`. Placeholders: `Tri`, the target 10, the witness 4.

| Experiment | Verifier |
|---|---|
| probe `assert exists n: nat :: Tri(n) == 10;` | ✗ unknown |
| probe `assert Tri(3) == 10;` | ✗ unknown |
| off R2 `assert Tri(4) == 10;` | ✗ postcondition `ensures exists n: nat :: Tri(n) == 10` |

Before the step the existential is unknown, though `Tri(4) == 10` is a fact the verifier could
compute: nobody mentioned `Tri(4)`. A wrong witness (`Tri(3)` is 6) is simply a false assert.

### Worked combinations

**W1 · R1 + R2:** a witness that depends on the parameter `n`. The value `j = n + 4` works, but
`Tri(n + 4) == Tri(n) + 4 * n + 10` is four unfoldings away, so a step comes first (R1). The second
assert then names the witness and proves the existential's body at it (R2).

| Experiment | Verifier |
|---|---|
| off W1 `assert Tri(n + 2) == Tri(n) + 2 * n + 3;` | ✗ assertion `assert Tri(n + 4) == Tri(n) + 4 * n + 10;` |
| probe `assert Tri(n + 4) == Tri(n + 2) + 2 * n + 7;` | ✓ known |
| off W1 `assert Tri(n + 4) == Tri(n) + 4 * n + 10;` | ✗ postcondition `ensures exists j: nat :: Tri(j) == Tri(n) + 4 * n + 10` |
| probe `assert exists j: nat :: j > n && Tri(j) == Tri(n) + 4 * n + 10;` | ✓ known |

The last probe adds a second condition `j > n`. Nothing more is needed: once the term `Tri(n + 4)`
is in the proof, `n + 4 > n` is plain arithmetic. The same holds in the exercise for `k > 0`.

The exercise needs R2 once, with a product instead of `Tri`: one assert, at the witness, that
contains the witness times itself.

## Traps

- **The term matters, not the fact.** The verifier matches the witness against the term inside
  the existential (`k * k`). Asserting only `k > 0` at the witness leaves the postcondition
  unproved; asserting only the `k * k == 144` part at the witness verifies.
- **The negative root fails.** It satisfies `k * k == 144` but not `k > 0`. Asserting the whole
  body at it gives "assertion might not hold" on the `k > 0` conjunct; asserting only its
  `k * k == 144` part gives the postcondition error on the `ensures`.
- **A wrong witness is a false assert:** "assertion might not hold" on that line.
- **`assert exists k :: …` as the body does not help.** It is the same question as the `ensures`,
  and fails for the same reason, now as "assertion might not hold" on that assert.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact (here: the missing term), not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| prove a lemma | write proof steps in its body; its `ensures` are the goals | R1 |
| a fact the verifier cannot reach in one go | `assert F;` before the line that needs it | R1 |
| prove `exists x :: P(x)` | `assert P(c);` for a concrete witness `c` | R2 |
| an existential with two conditions | assert the conditions at `c`; the term inside the `exists` must appear | R2, W1 |
| a witness that depends on a parameter | `assert P(n + 4);` (any expression), after the steps it needs | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
