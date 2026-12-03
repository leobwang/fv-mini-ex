# M005 · Ackermann: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is the lemma, function or method
**Rn** there. Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: functions, lemmas, `requires`/`ensures`, `if`, `while` loops.
**New here:** induction by a recursive lemma call under `{:induction false}`, calling a lemma at a
computed argument, and lexicographic `decreases` on functions and loops.

The **Ackermann function** `Ack(m, n)` is the classic function that terminates but is not
primitive recursive (it cannot be computed with only `for` loops whose bounds are fixed before
each loop starts): each level `m` iterates the level below. `Ack(1, n) = n + 2` and
`Ack(2, n) = 2n + 3` are its first two closed forms (`Ack(3, n) = 2^(n+3) − 3` already grows
exponentially).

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M005` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end of the lemma does not imply that `ensures` | the missing lemma call: the induction hypothesis (R1) or a lemma at a computed value (R2) |
| assertion might not hold | the asserted fact is not known there | the lemma call that would supply it |
| cannot prove termination; try supplying a decreases clause | a recursive call is not shown to make the default measure (the parameters, in order) smaller | a `decreases` clause in the right order (R3), or a call on a smaller argument |
| cannot prove termination; try supplying a decreases clause for the loop | the measure Dafny guessed from the guard does not go down in every pass | a `decreases` clause on the loop (R4) |
| decreases expression might not decrease | the measure you wrote does not go down in some pass | another measure, or the components in another order |
| decreases expression at index k must be bounded below by 0 at end of loop iteration | often comes together with "might not decrease" when the components are in the wrong order, even when every component is a `nat` and cannot go negative (as in `Drain` with `decreases n, m`) | reorder the components; that fixes both errors |
| value does not satisfy the subset constraints of 'nat' | an argument such as `n - 1` may be negative where a `nat` is expected | make the call only in the case `n > 0` |

---

## Part 1 · `Ack1`

Statement: `Ack(1, n) == n + 2` for every `n`, with automatic induction turned off.

**R1 · a recursive lemma call `L(n - 1);`** changes the **context**: `L`'s `ensures` at `n - 1`
becomes known, and that is the induction hypothesis. The verifier unfolds a recursive function
one level by itself (`Twice(n) == Twice(n - 1) + 2` is known for free), but it knows nothing about
`Twice(n - 1)` until the call. The call terminates because `n - 1 < n` (a lemma's default
`decreases` is its parameters); make it only in the case `n > 0`, where `n - 1` is a `nat`.
`{:induction false}` turns Dafny's automatic induction off: the last two probes show the same
lemma proved with an empty body without the attribute, and failing with it. Placeholders:
`Twice(n) = 2n` defined recursively, `n: nat`.

| Experiment | Verifier |
|---|---|
| probe `assert Twice(n) == Twice(n - 1) + 2;` | ✓ known |
| probe `assert Twice(n - 1) == 2 * (n - 1);` | ✗ unknown |
| off R1 `R1_TwiceIs(n - 1);` | ✗ postcondition `ensures Twice(n) == 2 * n` |
| probe `assert Twice(n) == 2 * n;` | ✓ known |
| probe `lemma R1_Auto(n: nat) ensures Twice(n) == 2 * n { }` | ✓ known |
| probe `lemma {:induction false} R1_NoAuto(n: nat) ensures Twice(n) == 2 * n { }` | ✗ postcondition `ensures Twice(n) == 2 * n` |

The first two probes are the point of R1: unfolding is free, the hypothesis is not.

## Part 2 · `Ack2`

Statement: `Ack(2, n) == 2 * n + 3` for every `n`, again with automatic induction off. Unfolded
once, `Ack(2, n)` is `Ack(1, Ack(2, n - 1))`: the closed form of `Ack(1, ·)` is needed at a value
that is itself an `Ack` call.

**R2 · a lemma call at a computed argument, `L(F(x));`** changes the **context**: a lemma is a fact
about every value of its parameter, so it can be called at any expression, including a function's
result. Afterwards `L`'s `ensures` with `F(x)` substituted is known. Here `Twice(Twice(n))` needs
the closed form of `Twice` twice: at `n`, and at the value `Twice(n)`. Placeholders: `Twice`,
`n: nat`.

| Experiment | Verifier |
|---|---|
| off R2 `R1_TwiceIs(n);` | ✗ postcondition `ensures Twice(Twice(n)) == 4 * n` |
| probe `assert Twice(Twice(n)) == 2 * Twice(n);` | ✗ unknown |
| off R2 `R1_TwiceIs(Twice(n));` | ✗ postcondition `ensures Twice(Twice(n)) == 4 * n` |

### Worked combination

**W1 · R1 + R2:** `Doublings(n) == Pow2(n)`, where `Doublings(n)` applies `Twice` to the previous
value, `Twice(Doublings(n - 1))`. The induction hypothesis gives the inner value (R1); the closed
form of `Twice` at that value gives the outer step (R2). Both calls are needed.

| Experiment | Verifier |
|---|---|
| off W1 `W1_DoublingsIs(n - 1);` | ✗ postcondition `ensures Doublings(n) == Pow2(n)` |
| off W1 `R1_TwiceIs(Doublings(n - 1));` | ✗ postcondition `ensures Doublings(n) == Pow2(n)` |

`Ack2` has the same shape, with `Ack(1, ·)` for `Twice` and `Ack1` for `R1_TwiceIs`.

## Part 3 · `Drain`

Statement: the loop is given; add a termination measure so that Dafny proves it ends. Each pass
lowers `n`, or lowers `m` and resets `n` to 100.

**R3 · `decreases a, b` on a function** changes the **goal list**: every recursive call must make
the pair `(a, b)` smaller **lexicographically**: `a` goes down (and `b` may then be anything, even
larger), or `a` stays the same and `b` goes down. Without a clause, Dafny uses the parameters in
the order they are written, here `(c, r)`; that fails, because the call `R3_Laps(4, r - 1)` raises
`c`. `Ack`'s frozen `decreases m, n` is this clause: the call `Ack(m - 1, Ack(m, n - 1))` lowers `m`
and may pass any second argument. Placeholders: `R3_Laps(c, r)`.

| Experiment | Verifier |
|---|---|
| off R3 `decreases r, c` | ✗ termination `R3_Laps(4, r - 1)` |

**R4 · `decreases a, b` on a loop** changes the **goal list**: every pass of the body must make the
pair smaller lexicographically, and each component must stay bounded below (`>= 0`). Without a
clause Dafny guesses a measure from the guard only (`while r > 0` gives `r`), and a pass that only
lowers `c` does not lower `r`. Placeholders: `rows cols: nat`, locals `r, c`.

| Experiment | Verifier |
|---|---|
| off R4 `decreases r, c` | ✗ termination `while r > 0` |

### Worked combination

**W2 · R3 + R4:** a clock counting down hours, minutes and seconds. When the seconds run out, a
minute is taken and the seconds reset to 59; when the minutes run out too, an hour is taken and
both reset. The triple decreases lexicographically, with the slowest-changing variable first.

| Experiment | Verifier |
|---|---|
| off W2 `decreases h, m, s` | ✗ termination `while h > 0 \|\| m > 0 \|\| s > 0` |

## Traps

- **`{:induction false}` on both spec lemmas.** Dafny would otherwise prove `Ack1` by automatic
  induction with an empty body (as the probe `R1_Auto` does for `Twice`). With it off, the
  hypothesis exists only if you call the lemma yourself.
- **The recursive call must be on a smaller argument, in the right case.** `Ack1(n);` gives
  "cannot prove termination; try supplying a decreases clause"; `Ack1(n - 1);` outside `if n > 0`
  gives "value does not satisfy the subset constraints of 'nat'".
- **Unfolding is free, the hypothesis is not** (R1). The verifier sees `Ack(1, n) == Ack(1, n - 1) + 1`
  by itself, but not the value of `Ack(1, n - 1)`.
- **Call the helper lemma at the value that appears** (R2): in `Ack2` that is `Ack(2, n - 1)`, the
  inner call, not `n` or `n - 1`.
- **The base case of `Ack2` needs nothing.** The verifier evaluates `Ack(2, 0) = Ack(1, 1) = 3` by
  itself; no `Ack1(1)` call is needed there.
- **Order matters in a lexicographic measure.** In `Drain`, `n` jumps up to 100 when `m` goes down,
  so `n` cannot come first: `decreases n, m` gives "decreases expression might not decrease" and
  "decreases expression at index 0 must be bounded below by 0 at end of loop iteration". The second
  error does not mean `n` can go negative (it is a `nat`); `decreases m, n` fixes both.
- **Dafny's guess for a loop uses only the guard.** For `while m > 0 || n > 0` it finds no measure
  at all: "cannot prove termination; try supplying a decreases clause for the loop".
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| induction hypothesis at `n - 1` | `if n > 0 { L(n - 1); }` in lemma `L` | R1 |
| see that automatic induction is off | `lemma {:induction false} L(n: nat) …` with an empty body fails | R1 |
| a lemma's fact at a function's value | `L(F(x));` | R2 |
| induction plus a helper at the inner value | `L(n - 1); H(F(n - 1));` | W1 |
| recursion where the 2nd argument may grow | `decreases a, b` on the function, `a` the one that always shrinks or stays | R3 |
| a loop where one variable resets upward | `decreases a, b` on the loop, the resetting variable second | R4 |
| three nested counters | `decreases h, m, s` | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
