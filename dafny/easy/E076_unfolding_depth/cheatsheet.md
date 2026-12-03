# E076 · Unfolding depth: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: recursive functions with an `if … then … else` body, lemmas with
`ensures`, `assert`, and `calc` chains (E018). **New here:** how many levels the verifier unfolds a
recursive function on a symbolic argument (its *fuel*), an intermediate `assert` as an unfolding
hint, and the `{:fuel F, k}` attribute.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny E076` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | at the end of the lemma, what the verifier knows does not imply that `ensures`; for a recursive function, often because the calls in it are more than two unfoldings apart | an `assert` that mentions a middle call (R2), or a calc (W1) |
| assertion might not hold | the asserted fact is not known there; an unfolding hint that itself spans more than two levels fails this way | a hint closer to a call the verifier already reaches |
| the calculation step between the previous line and this line could not be proved | one `calc` step is more than two unfoldings long | insert a line in the middle of that step |

---

## Part 1 · `Pow2Plus4`

Statement: `Pow2(n)` is `2` to the power `n` (`Pow2(0) = 1`, `Pow2(n) = 2 * Pow2(n - 1)`). Prove
`Pow2(n + 4) == 16 * Pow2(n)` for every natural number `n`. Unfolding the definition four times
from `Pow2(n + 4)` gives `16 * Pow2(n)`; no induction is needed.

### How far the verifier unfolds

**R1 · unfolding depth (fuel)** sets what is in the **context**. Every call of a recursive function
on a symbolic argument (`Triple(n + 2)`, not `Triple(5)`) that is written in the goal or in an
`assert` comes with its definition unfolded **two levels**: from `Triple(n + 2)` the verifier knows
`Triple(n + 2) == Triple(n + 1) + 3` and `Triple(n + 1) == Triple(n) + 3`, and stops at
`Triple(n)`. It never unfolds upwards (from `Triple(n)` to `Triple(n + 1)`). So a two-level fact
verifies with an empty body; a three-level fact is out of reach; and a fact about every `n`, such as
`Triple(n) == 3 * n`, needs induction, which unfolding never replaces. Dafny calls this budget
*fuel*. Placeholders: `Triple(n) = 3 + … + 3` (`n` times), the lemma's
`ensures Triple(n + 2) == Triple(n) + 6`.

| Experiment | Verifier |
|---|---|
| probe `assert Triple(n + 3) == Triple(n) + 9;` | ✗ unknown |
| probe `assert Triple(n) == 3 * n;` | ✗ unknown |

### Closing the gap

**R2 · an intermediate `assert`** changes the **context** twice. First it is a goal of its own,
proved with the two levels of R1, so it may span at most two levels. Then it is known, and every
call written in it brings its own two levels of unfolding. In `R2_middle`, the goal's
`Triple(n + 4)` reaches `Triple(n + 2)`; the assert mentions `Triple(n + 2)`, which reaches
`Triple(n)`; four levels in all. What matters is that the middle call is *written in an assert*:
in `R2_middle`, even `assert Triple(n + 2) >= 0;` would do, while `var x := Triple(n + 2);`
would not (both measured in a scratch file). Prefer the equation: it says why the hint helps. Placeholders: the lemma's `ensures Triple(n + 4) == Triple(n) + 12`.

| Experiment | Verifier |
|---|---|
| probe `assert Triple(n + 4) == Triple(n + 1) + 9;` | ✗ unknown |
| off R2 `assert Triple(n + 2) == Triple(n) + 6;` | ✗ postcondition `ensures Triple(n + 4) == Triple(n) + 12` |

The probe is a hint that is too long: three levels down from `Triple(n + 4)`, one past its reach.

**R3 · `{:fuel F, k}`** on a lemma changes the **context** inside that lemma only: calls of `F`
unfold `k + 1` levels instead of two. For four levels `k = 3` is needed (`k = 2` fails, measured).
The exercise's lemma header is frozen, so the attribute can only go on a helper lemma of your own
with the same `ensures`, which `Pow2Plus4` then calls. Use it sparingly: more fuel makes every
proof in that lemma slower. Placeholders: the lemma's `ensures Triple(n + 4) == Triple(n) + 12`,
attribute line `{:fuel Triple, 3}`.

| Experiment | Verifier |
|---|---|
| off R3 `{:fuel Triple, 3}` | ✗ postcondition `ensures Triple(n + 4) == Triple(n) + 12` |

### Worked combinations

**W1 · R1 + R2 as a calc:** one line every two levels. Each calc step is proved on its own, with
only R1's two levels, so the lines in between play the part of R2's middle call. Removing a middle
line leaves a four-level step, and that step fails.

| Experiment | Verifier |
|---|---|
| off W1 `== Triple(n + 4) + 6;` | ✗ calc step `== Triple(n + 2) + 12;` |
| off W1 `== Triple(n + 2) + 12;` | ✗ calc step `== Triple(n) + 18;` |

The exercise needs R2 once: from `Pow2(n + 4)` the verifier reaches `Pow2(n + 2)`, and one assert
relating `Pow2(n + 2)` to `Pow2(n)` closes the remaining two levels. W1 and R3 are the other two
ways to write the same proof.

## Traps

- **"Could not be proved" does not mean false.** `Pow2(n + 4) == 16 * Pow2(n)` is true; the
  verifier only stopped unfolding after two levels.
- **The hint must be within reach too.** `assert Pow2(n + 3) == 8 * Pow2(n);` spans three levels and
  fails with "assertion might not hold".
- **Which middle call matters.** An assert about `Pow2(n + 1)` (`Pow2(n + 1) == 2 * Pow2(n)`)
  verifies, but leaves `Pow2(n + 2)` to `Pow2(n + 1)` unbridged: the postcondition still fails. The
  middle call must be one the goal's call reaches, `Pow2(n + 2)`.
- **No `{:induction false}` here.** Dafny's automatic induction does not prove this lemma (it finds
  no trigger for an induction hypothesis about `Pow2(n + 4)`), so the empty body already fails for
  the right reason.
- **`{:fuel}` cannot go on `Pow2Plus4`.** Its header is in the frozen spec; put it on a helper (R3).
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| know how far `F(n + k)` unfolds | two levels, down to `F(n + k - 2)`; never upwards | R1 |
| bridge a recursive call more than two levels away | `assert F(n + 2) == … F(n) …;`, a middle call within two levels of both ends | R2 |
| the same, written as a chain | `calc { F(n + 4); == … F(n + 2) …; == … F(n) …; }` | W1 |
| more unfolding in one lemma | `lemma {:fuel F, 3} Helper(n: nat) ensures …` (k + 1 levels), then call `Helper(n);` | R3 |
| check a fact is within reach | `assert` it: two-level facts verify with no help | R1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
