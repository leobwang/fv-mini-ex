# E047 · Ghost parameter as a promise: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, `requires`/`ensures`, `while` loops with `invariant` and
`decreases`, ghost variables (`ghost var`), function types such as `nat -> int` and lambdas
`n => 2 * n + 5`. **New here:** a `ghost` method parameter (erased at run time, usable in
specifications), and its mirror image, a `ghost` out-parameter.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails), or the errors a broken line gives |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny E047` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| cannot prove termination; try supplying a decreases clause for the loop | the guard (here `f(i) != x`, `!ready(t)`) is not a comparison, so Dafny guessed no measure | `decreases e` with a value that shrinks every pass: the distance to the promised point |
| decreases expression must be bounded below by 0 at end of loop iteration | the measure `w - i` may be negative: nothing says `i <= w` | an invariant `i <= w` (or one that implies it) |
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows after the loop does not imply that `ensures` | the invariant that carries the fact through the loop |
| a precondition for this call could not be proved (+ related location: the `requires`) | the caller's ghost argument does not keep the promise | pass a value for which the `requires` holds |
| ghost variables such as w are allowed only in specification contexts (a **resolution** error: nothing is verified until it is gone) | compiled code reads `w`, as in `i := w;` | use `w` only in `invariant`, `decreases`, `assert`, ghost variables and lemma calls |
| assignment to non-ghost variable is not allowed in this context, because the statement is in a ghost context (resolution) | a compiled assignment sits under a branch on `w`, as in `if w == 0 { i := 1; }`: the branch is ghost, so it may not change compiled state | branch on compiled values only |

---

## Part 1 · `FindIndex`

Statement: `f: nat -> int` is an endless row of values; the caller promises, by the ghost argument
`w`, that `f(w) == x`. Return the first index `i` with `f(i) == x`: `f(i) == x`, and `f(k) != x` for
every `k < i`. `w` is erased, so only the specifications of the loop may use it.

### The promise

**R1 · `ghost w: nat` as a method parameter** changes the **context**: inside the method `w` is a
value like any other in specifications (`invariant`, `decreases`, `assert`), and the `requires`
about it is known. Compiled code may not read it: that is a resolution error (table above), so it
cannot be a probe. The caller passes an argument, which must satisfy the `requires` and is then
erased: the promise costs nothing at run time. Its typical use is a **termination measure** for a
loop whose guard Dafny cannot measure. Placeholders: `ready: nat -> bool` (the signal), the start
time `now`, `ghost deadline` with `ready(deadline)`, the result `t`.

| Experiment | Verifier |
|---|---|
| probe `assert ready(deadline);` | ✓ known |
| off R1 `invariant t <= deadline` | ✗ termination `decreases deadline - t` |
| off R1 `decreases deadline - t` | ✗ termination `while !ready(t)` |
| probe `assert t < deadline;` | ✓ known |

Inside the body `t < deadline` is known: the guard says the signal is off at `t`, the promise says
it is on at `deadline`, and the invariant says `t <= deadline`. That is why one more step keeps
`t <= deadline`, and why `deadline - t` shrinks and stays at least 0.

### Worked combinations

**W1 · R1 on the way out: `returns (t: nat, ghost waited: nat)`.** A ghost out-parameter may be
assigned from compiled values (`waited := waited + 1;`), the `ensures` may mention it, and it is
erased. Like any variable a loop changes, it is forgotten by the loop unless an invariant ties it to
compiled state. Placeholders: as R1, plus the ghost result `waited`.

| Experiment | Verifier |
|---|---|
| off W1 `invariant t == now + waited` | ✗ postcondition `ensures ready(t) && t == now + waited` |
| probe `assert waited <= deadline - now;` | ✓ known |

**W2 · the caller's side.** `var t, w := W1_count(r => r >= 5, 2, 7);` passes `7` for the ghost
parameter; the caller proves the `requires` at that value (`ready(7)`, true for `r >= 5`). A ghost
out-parameter can only land in a ghost variable, so `w` is ghost: printing it, or assigning it to a
compiled variable, is a resolution error. The promise says the signal comes on by time 7, not when.

| Experiment | Verifier |
|---|---|
| probe `assert t >= 5;` | ✓ known |
| probe `assert w == 3;` | ✗ unknown |
| probe `var u := R1_wait(r => r >= 5, 2, 3);` | ✗ precondition `requires now <= deadline && ready(deadline)` |

`w == 3` is unknown because W1's `ensures` does not say the signal is caught at its first time;
FindIndex's second `ensures` is exactly that extra promise. The last probe breaks the promise: the
signal is off at time 3.

The exercise combines them: a loop with a compiled guard `f(i) != x` and compiled steps, whose
termination measure and bound mention only the ghost `w` (R1); a "no earlier index" invariant for
the second `ensures`; and a frozen caller that keeps the promise (W2).

## Traps

- **Compiled code may not depend on `w`.** `i := w;` and `if w == 0 { i := 1; }` are resolution
  errors (two different messages, both in the table above), and while one is present nothing is
  verified. A branch or loop on `w` with no compiled assignment inside is accepted, as ghost code
  that does nothing at run time. The loop must find `x` by testing `f(i)`; `w` only proves that it
  stops.
- **`decreases *` is not a way out.** It needs `decreases *` on the method, which the frozen
  signature does not have ("a possibly infinite loop is allowed only if the enclosing method is
  declared (with 'decreases *') to be possibly non-terminating").
- **`invariant i <= w` is implied by the "no earlier index" invariant.** If `i > w`, the instance
  `k = w` says `f(w) != x`, against the promise. Dropping it still verifies; dropping both gives
  "decreases expression must be bounded below by 0".
- **The promise is not the answer.** `w` is *some* index holding `x`; the first one may be earlier.
  Returning `w` would be wrong even if it compiled.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a parameter only the proof may use | `method M(…, ghost w: nat)` + `requires P(w)` | R1 |
| terminate a loop with an unmeasurable guard | `invariant i <= w` `decreases w - i` | R1 |
| a result only the proof may use | `returns (r: nat, ghost g: nat)` | W1 |
| keep a ghost result in step with compiled state | `invariant r == now + g` | W1 |
| call with a ghost argument | `var r, g := M(…, 7);` (prove `P(7)`; `g` becomes ghost) | W2 |
| "no earlier index holds x" | `invariant forall k :: 0 <= k < i ==> f(k) != x` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
