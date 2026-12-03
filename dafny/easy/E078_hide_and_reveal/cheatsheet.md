# E078 · Hide and reveal statements: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: functions, lemmas, `requires`/`ensures`, `assert`. **New here:** the
statements `hide *;` (forget every function body) and `reveal F, G;` (bring named bodies back).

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny E078` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | the `ensures` mentions a function whose body is hidden, so the verifier knows it only by name | `reveal` every function the `ensures` needs (R2) |
| assertion might not hold | the asserted fact is not known there; after `hide *;` that includes every fact that needs a function body | reveal the function, or move the `assert` above `hide *;` |

---

## Part 1 · `DoubleSquare`

Statement: `Sq(x) = x * x` and `Dbl(x) = 2 * x` are ordinary functions on an `int` `x`. Prove
`Dbl(Sq(x)) == 2 * x * x`. The body's first statement, `hide *;`, is frozen: from there on the
verifier knows no function body, so the empty proof fails. The learner adds one statement after it.

### Hiding

**R1 · `hide *;`** changes the **context**. Normally the verifier knows the body of every
non-recursive function, so `Triple(x)` simply is `3 * x`. From the statement `hide *;` on, it knows
no function body at all, not even at a constant argument. It still knows each function's signature
and the function's own `ensures` clause. `hide F;` hides one function only. Hiding is how large
proofs stay fast: the verifier does not spend time on definitions the proof does not need.
Placeholders: the guide's `Triple(x) = 3 * x`, `Inc(x) = x + 1`, and `Halve(n) = n / 2` with
`ensures Halve(n) <= n`.

| Experiment | Verifier |
|---|---|
| probe `assert Triple(2) == 6;` | ✓ known |
| probe `assert Triple(x) == 3 * x;` | ✗ unknown |
| probe `assert Inc(5) == 6;` | ✗ unknown |
| probe `assert Halve(n) <= n;` | ✓ known |

The first probe sits above `hide *;`: there the body is known. The middle two sit below it: no
body, not even `Inc(5)`. The last one survives because `Halve(n) <= n` is Halve's own `ensures`,
which is part of its signature, not of its body.

### Revealing

**R2 · `reveal F, G;`** changes the **context**: the bodies of `F` and `G` are known again, and
every other function stays hidden. It undoes `hide`, one name at a time; the order of the names
does not matter. Write it right after `hide *;`. `reveal F();` with parentheses, the form you will
meet for `opaque` functions, also works after `hide` (measured). Placeholders: `Triple` and `Inc`,
and the goal `Triple(x) + Inc(x) == 4 * x + 1`.

| Experiment | Verifier |
|---|---|
| off R2 `reveal Triple, Inc;` | ✗ postcondition `ensures Triple(x) + Inc(x) == 4 * x + 1` |
| probe `assert Triple(7) == 21;` | ✓ known |
| probe `assert Halve(9) == 4;` | ✗ unknown |

After the reveal, `Triple`'s body holds at every argument (7 here). `Halve` was not named, so its
body stays hidden: only its `ensures` is known.

### Worked combinations

**W1 · R1 + R2 on a nested call:** the goal `Inc(Triple(x)) == 3 * x + 1` needs the body of the
outer function and of the inner one. Here each reveal is its own line, so each can be toggled.
`reveal Triple, Inc;` is the same as the two lines together.

| Experiment | Verifier |
|---|---|
| off W1 `reveal Triple;` | ✗ postcondition `ensures Inc(Triple(x)) == 3 * x + 1` |
| off W1 `reveal Inc;` | ✗ postcondition `ensures Inc(Triple(x)) == 3 * x + 1` |

Either reveal alone leaves the same error as none: the verifier needs every body on the way from
`Inc(Triple(x))` to `3 * x + 1`. The exercise has the same shape: two functions, one inside the
other.

## Traps

- **Reveal every function the goal mentions.** In the exercise, revealing only `Dbl` or only `Sq`
  leaves the same postcondition error as the empty body (measured).
- **A function's `ensures` is not hidden.** `hide *;` removes bodies only. If the goal follows from
  the functions' `ensures` clauses, no reveal is needed (R1, the `Halve` probe).
- **Where the reveal sits.** Write it right after `hide *;`, at the top level of the body. Dafny 4.11
  is not consistent about the lines above a reveal, or after a block that contains one (all
  measured): in a lemma with an `ensures`, a reveal also counts for an `assert` above it; a reveal
  inside `if false { … }` still counts for the postcondition; but an `assert` after a block
  `{ reveal F; }` does not see `F`'s body. Do not rely on any of these.
- **Two shortcuts also pass.** `reveal *;` brings every body back at once, and a helper lemma with
  the same `ensures`, proved outside `DoubleSquare` (where nothing is hidden) and called after
  `hide *;`, also verifies (both measured). They are accepted, but the point is to name exactly the
  functions the proof needs, which is how `hide` keeps large proofs fast.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| forget every function body from here on | `hide *;` | R1 |
| forget one function's body | `hide F;` | R1 |
| bring named bodies back | `reveal F, G;` right after the `hide` | R2 |
| the same, one line per function | `reveal F;` then `reveal G;` | W1 |
| a goal with nested calls `F(G(x))` | reveal both `F` and `G` | W1 |
| facts that survive `hide` | each function's own `ensures` | R1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
