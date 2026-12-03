# E077 · Lemma call inside an expression: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is function **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** functions and lemmas, `requires`/`ensures`, calling a lemma as a statement in a method
or lemma body (its `ensures` becomes known), and that `/` on `nat` rounds down. **New here:** a
lemma call or an `assert` placed before the expression of a *function* body (`L(a); e`), the
division-by-zero check, and `assert P by { … }` in the same place.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny E077` checks that. In the guide, the
obligation "the divisor is positive" is a `requires d > 0` on a function `Quot(x, d) = x / d`, so a
missing fact shows as a precondition error at the call. In the exercise the same obligation comes
from the `/` itself (R2).

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| possible division by zero | at this `x / d`, the context does not imply `d != 0` | bring in the fact that `d` is positive: a lemma call before the expression (R1) |
| function precondition could not be proved (+ related location: the callee's `requires`) | at this call, the context does not imply the callee's `requires` | the same: a lemma call (R1) or `assert … by` (R3) before the expression |
| assertion might not hold | the asserted fact is not known at that point | call the lemma that proves it, inside `by { … }` or before the `assert` |
| Verification out of resource (+ the function's name) | the verifier gave up on the function, here because `assert Pow2(n) > 0;` asks for a fact that needs induction | do not assert such a fact bare: call the lemma that proves it |

---

## Part 1 · `Share`

Statement: `Pow2(n)` is `2^n`, and the frozen lemma `Pow2Pos(n)` proves `Pow2(n) > 0`.
`Share(total, n)` is `total / Pow2(n)`: `total` split among `2^n` people, rounded down. Its
signature and its result expression are frozen in two spec regions; the one missing line, in the
gap between them, must make the division verify. `if`, `match` and `var` are banned (Traps).

### Bringing a lemma's fact into a function

**R1 · `L(a); e`** (a lemma call before the expression of a function body) changes the **context**
of `e`: the lemma's `requires` at `a` become goals, and its `ensures` at `a` are known while `e` is
checked. A function body is a single expression, not a block of statements, so this prefix form is
how a lemma's fact gets into a function. `assert P; e` may stand in the same place. Placeholders:
the opaque `Den(n) = n + 1` (its body is hidden, so `Den(n) > 0` is known only through the lemma
`DenPos(n)`), and `Quot(x, d)`, which `requires d > 0`.

| Experiment | Verifier |
|---|---|
| probe `assert Den(n) > 0;` | ✗ unknown |
| off R1 `DenPos(n);` | ✗ precondition `Quot(x, Den(n))` |
| probe `assert Den(n) >= 1;` | ✓ known |

The two probes sit before and after the call: the fact is unknown before it and known after it.

### The obligation a division creates

**R2 · `x / d`** changes the **goal list**: the verifier must prove `d != 0` at the `/`, from what it
knows there. If it cannot, it reports "possible division by zero", pointing at the `/`. That is the
exercise's stub error. In `R2_Divide` the lemma call (R1) comes first, so the division after it is
fine; a probe placed before the call fails. Placeholders: as R1, with the division written out.

| Experiment | Verifier |
|---|---|
| probe `assert x / Den(n) >= 0;` | ✗ unknown |
| probe `assert x / Den(n) == Quot(x, Den(n));` | ✓ known |

The first probe fails with "possible division by zero" (and an assertion failure as well): before
`DenPos(n);` the divisor is not known to be nonzero. After the call, the division is well defined
and equals `Quot`'s.

### Saying which fact you need

**R3 · `assert P by { L(a); } e`** changes the **context** of `e` too, but only by `P`: whatever
the block learns (all of the lemma's `ensures`) stays inside the braces. Use it to name the one fact
the expression needs. Placeholders: as R1, with the lemma `DenAbove(n)`, which `ensures Den(n) > n`
(so also `> 0`).

| Experiment | Verifier |
|---|---|
| probe `assert Den(n) > 0 by { }` | ✗ unknown |
| off R3 `assert Den(n) > 0 by { DenAbove(n); }` | ✗ precondition `Quot(x, Den(n))` |
| probe `assert Den(n) > n;` | ✗ unknown |

The first probe is an empty block: the fact must still be proved, and nothing proves it. The last
probe sits after the step: `Den(n) > n` was known inside the block, but only `Den(n) > 0` came out.

### Worked combinations

**W1 · R1 twice:** a lemma call gives its fact only at the argument it is called with. Two groups,
of sizes `Den(a)` and `Den(b)`, need two calls, both before the expression.

| Experiment | Verifier |
|---|---|
| off W1 `DenPos(a);` | ✗ precondition `Quot(x, Den(a))` |
| off W1 `DenPos(b);` | ✗ precondition `+ Quot(x, Den(b))` |

The exercise is R2 then R1: the stub's error is R2's obligation at `total / Pow2(n)`, and the line
in the gap is R1's lemma call at the same `n`. R3's form works too.

## Traps

- **A function body has no statement block.** `{ Pow2Pos(n); total / Pow2(n) }` is the only shape:
  the call ends with `;` and the expression follows. A method-style block with `return` does not
  parse in a function.
- **A bare `assert Pow2(n) > 0;` does not work.** The fact needs an induction, which the verifier
  does not do outside a lemma; in the gap, the verification of `Share` runs out of resources. The
  lemma `Pow2Pos` already did the induction: call it.
- **The call must be at the right argument.** `Pow2Pos(n)` gives `Pow2(n) > 0` for that `n` only;
  `Pow2Pos(0)` leaves the division unproved (W1).
- **The facts stay in the function.** The call makes the body verify; callers of `Share` learn
  nothing from it about `Pow2`.
- **Why `if`, `match` and `var` are banned.** `if Pow2(n) == 0 then 0 else` in the gap is a guard
  that verifies without the lemma, and `var n := 0;` (or `var Pow2 := …;`) shadows a name so the
  frozen `total / Pow2(n)` means something else. Both verify (probed) and both skip the lesson.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| use a lemma's `ensures` inside a function | `function F(…): T { L(a); e }` | R1 |
| an assertion inside a function | `{ assert P; e }` | R1 |
| know what `x / d` needs | `d != 0` at the `/`, else "possible division by zero" | R2 |
| bring in one fact only | `{ assert P by { L(a); } e }` | R3 |
| facts at several arguments | one call per argument: `L(a); L(b); e` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
