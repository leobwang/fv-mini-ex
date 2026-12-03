# E049 · Opaque function: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: functions with an expression body, `if … then … else` expressions,
lemmas with `ensures`, calling a lemma (E032), chained comparisons `0 <= e <= 10`. **New here:**
`opaque function` and the `reveal F();` statement.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny E049` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | at the end of the lemma, what the verifier knows does not imply that `ensures`; with an opaque function in it, usually because the body was never revealed | `reveal F();` before the end, or call a lemma that states the fact |
| assertion might not hold | the asserted fact is not known there; for an opaque `F`, a fact about `F`'s value asked before `reveal F();` (or outside the block that holds it) | move the `reveal` above the assert, into the same block |

---

## Part 1 · `ClampRange`

Statement: `Clamp(x)` is `0` when `x < 0`, `10` when `x > 10`, and `x` otherwise. Prove that it
always lies between `0` and `10`, both included.

### Hiding and revealing a definition

**R1 · `opaque function F` and `reveal F();`** An opaque function's body is **not** in the
**context**. The verifier knows only that `F` is a function (equal arguments give equal results):
not what it computes, not even on a literal such as `F(-4)`. The statement `reveal F();` changes the
**context**: from that line to the end of the enclosing block `{ … }`, the body is known, as for an
ordinary function, and the verifier unfolds it by itself. Opaque functions keep proofs fast and
stable: a large definition is unfolded only where a proof asks for it. Placeholders: the opaque
`Abs(x) = if x < 0 then -x else x`, the lemma's `ensures Abs(x) >= 0`.

| Experiment | Verifier |
|---|---|
| probe `assert Abs(x) == Abs(x + 0);` | ✓ known |
| probe `assert Abs(-4) == 4;` | ✗ unknown |
| off R1 `reveal Abs();` | ✗ postcondition `ensures Abs(x) >= 0` |
| probe `assert Abs(x) == if x < 0 then -x else x;` | ✓ known |

Before the reveal, `x + 0 == x` and "a function gives equal results on equal arguments" are enough
for the first probe, but nothing says what `Abs(-4)` is. After it, the body is a known equation.

### Worked combinations

**W1 · R1 + a lemma call:** reveal once, inside a lemma, and let every other proof use only that
lemma. The reveal in `R1_reveal` stays in `R1_reveal`: a caller gets its `ensures` (`Abs(a) >= 0`)
and never `Abs`'s body.

| Experiment | Verifier |
|---|---|
| off W1 `R1_reveal(a);` | ✗ postcondition `ensures Abs(a) + Abs(b) >= 0` |
| off W1 `R1_reveal(b);` | ✗ postcondition `ensures Abs(a) + Abs(b) >= 0` |
| probe `assert Abs(a) == if a < 0 then -a else a;` | ✗ unknown |

This is how the topics use opaque functions: one small lemma reveals the definition and states the
fact; everything else calls that lemma.

The exercise needs R1 alone: reveal `Clamp` at the start of `ClampRange`, and the verifier checks
both bounds on each branch of the `if … then … else`. W1 is how a later proof would use `ClampRange`.

## Traps

- **Order matters.** `reveal Clamp();` helps only the lines after it. Written after
  `assert 0 <= Clamp(x);`, that assert fails with "assertion might not hold".
- **A reveal is local to its block.** Inside `if b { reveal Abs(); … }`, the body is known in that
  branch only; an `assert Abs(-3) == 3;` after the `if` fails.
- **A reveal does not travel through a lemma call.** A caller of a lemma that reveals `F` learns only
  the lemma's `ensures` (W1).
- **Two errors for one missing step.** The chain `0 <= Clamp(x) <= 10` is two facts, and an empty
  body gets one postcondition error for each `<=`.
- **Spellings.** `reveal Clamp;` (no parentheses) is accepted at the pin too, and so is the older
  attribute form `function {:opaque} Clamp`; the problem uses `opaque function` and `reveal Clamp();`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| hide a function's body from every proof | `opaque function F(x: int): int { … }` | R1 |
| use the body in one proof | `reveal F();` before the first line that needs it | R1 |
| use the body in one branch only | `reveal F();` inside that branch's `{ … }` | R1 |
| use a fact about `F` without its body | call a lemma that reveals `F` and states the fact | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
