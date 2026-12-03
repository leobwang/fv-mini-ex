# E050 · Reveal inside assert-by: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas, `requires`/`ensures`, `assert F;`, a lemma call `L(x);`. From
E049: an `opaque function` has its body hidden, and the statement `reveal F();` makes the body
known from that line on. **New here:** `assert P by { … }`, a proof that is scoped to one assertion.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny E050` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end does not imply that `ensures` | an `assert … by` (or a lemma call) that supplies the missing fact |
| assertion might not hold (pointing at `assert P by {`) | the block's statements do not prove `P` | the missing `reveal F();` or lemma call inside the block |
| assertion might not hold (pointing at a plain `assert`) | the fact is not known there; a reveal inside an earlier block does not reach it | give that assert its own `by { reveal F(); }` |
| rbrace expected (a parse error, nothing is verified) | a `;` after the block's closing brace: `assert P by { … };` | delete the `;`: the block ends the statement |
| lbrace expected (a parse error) | `assert P by reveal F();` without braces | the block needs braces: `by { reveal F(); }` |

---

## Part 1 · `ClampSum`

Statement: `Clamp(x)` is `x` limited to the range 0 to 10, and it is `opaque`. Prove
`Clamp(5) + Clamp(20) == 15`, revealing `Clamp` only inside `assert … by` blocks.

### A proof scoped to one assertion

**R1 · `assert P by { … }`** changes the **goal**: `P` must be proved, and the statements in the
block are the proof. Inside the block they add to the context as usual: here `reveal Grade();`
makes `Grade`'s body known. At the closing brace all of that is dropped again, and the **context**
after the block gains `P` alone. So an opaque function stays opaque outside the block, and each
fact you want from its body needs its own block (or one block whose `P` is the conjunction). The
block sees the outer context (the `requires`, earlier asserts). There is no `;` after the closing
brace. Placeholders: the opaque `Grade(score)`, 1 for a score of at least 50, else 0.

| Experiment | Verifier |
|---|---|
| probe `assert Grade(70) == 1;` | ✗ unknown |
| off R1 `reveal Grade();` | ✗ assertion `assert Grade(70) == 1 by {` |
| probe `assert Grade(20) == 0;` | ✓ known |
| probe `assert Grade(30) == 0;` | ✗ unknown |

Before the block `Grade` is hidden, so `Grade(70) == 1` is unknown. Inside, after the reveal, even
`Grade(20) == 0` is known. After the block only the asserted `Grade(70) == 1` is: `Grade(30) == 0`
is unknown again, because the reveal did not leak.

### Worked combinations

**W1 · R1 versus a top-level reveal.** `reveal Grade();` as a statement of its own proves the same
kind of fact, but from that line to the end of the lemma the body is known for every argument.

| Experiment | Verifier |
|---|---|
| off W1 `reveal Grade();` | ✗ postcondition `ensures Grade(80) == 1` |
| probe `assert Grade(10) == 0;` | ✓ known |

Compare with R1's last probe: the same kind of fact is ✓ here and ✗ there. A top-level reveal also
verifies the exercise; the scoped form is the habit that keeps large proofs fast, because the
solver does not carry a revealed body (or a lemma's facts) into goals that do not need it.

**W2 · R1 + a lemma call.** The block may hold any proof, here the call `PassFrom50(s - 10);`, and
it sees the outer `requires s >= 60`. Without the call the block proves nothing about `Grade`.

| Experiment | Verifier |
|---|---|
| probe `assert s - 10 >= 50;` | ✓ known |
| off W2 `PassFrom50(s - 10);` | ✗ assertion `assert Grade(s - 10) == 1 by {` |

The exercise uses R1 twice: one block for `Clamp(5)`, one for `Clamp(20)`. After both, the two values
are known and the sum in the `ensures` is arithmetic.

## Traps

- **The checker cannot force the scoped form.** A top-level `reveal Clamp();` verifies too (W1), and
  so does one block for the whole sum, `assert Clamp(5) + Clamp(20) == 15 by { reveal Clamp(); }`.
  The exercise asks for one block per value; that is on you, not on `./check`.
- **A reveal inside a block does not reach past it.** After `assert Clamp(5) == 5 by { reveal Clamp(); }`,
  a plain `assert Clamp(20) == 10;` gives "assertion might not hold" (R1's last probe).
- **No `;` after the block.** `assert P by { … };` is the parse error "rbrace expected". The braces are
  required: `by reveal Clamp();` is "lbrace expected".
- **`reveal Clamp;` also parses** (without parentheses) and verifies the same at this pin; this
  repository writes `reveal Clamp();`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| one fact from an opaque body, the body hidden afterwards | `assert P by { reveal F(); }` (no `;` after `}`) | R1 |
| several facts from one block | `assert P && Q by { reveal F(); }` | R1 |
| the body known from here to the end of the lemma | `reveal F();` on its own line (it leaks) | W1 |
| a lemma's ensures used for one assertion only | `assert P by { L(x); }` | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
