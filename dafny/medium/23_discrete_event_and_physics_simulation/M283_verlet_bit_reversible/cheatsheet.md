# M283 · Integer position Verlet is bit-exactly time-reversible: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is the lemma whose name starts with
**Rn** there (W1 is the pair `W1_rev_front` and `W1_rev_twice`). Toggle its step and watch the same
errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: functions, lemmas, `requires`/`ensures`, datatypes, sequences and
slices `s[..k]`, proof by induction with a recursive lemma call. **New here:** a parameter that is
itself a function (`f: int -> int`), a lemma that peels a recursive function at its other end,
choosing the arguments of a lemma call, and a pair of witnesses for an `exists`.

**Symbols.** **Position Verlet** is a rule for moving a particle in fixed time steps. It keeps the
last two positions in place of a velocity. A **force field** gives the push at each position. A step
rule is **time-reversible** when flipping the velocity and stepping on leads back along the same
path.

| Name | Meaning |
|---|---|
| `S(prev, cur)` | the last two positions; `cur - prev` plays the part of the velocity |
| `f: int -> int` | the force field: any function from a position to a push |
| `Fwd(f, s)` | one step: `S(cur, 2 * cur - prev + f(cur))` |
| `Flip(s)` | the two positions swapped, so the velocity `cur - prev` changes sign |
| `Run(f, s, n)` | the state after `n` steps from `s`; the recursion peels off the last step |
| `PV(x, v)` | a position and a velocity (second lemma only) |
| `Damp(p)` | one step with drag: `v' = v - v / 4`, then `x` moves by `v'` |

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M283` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end of the lemma does not imply that `ensures` | a lemma call that supplies the fact (R2, R3), or a pair of witnesses (R4) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it, or other witnesses (R4) |
| value does not satisfy the subset constraints of 'nat' | `n - 1` is passed as a `nat`, and `n` may be 0 there | put the calls under `if n > 0` |
| cannot prove termination; try supplying a decreases clause | the recursive call does not make the lemma's parameters smaller, compared in order | call the lemma at the same `f` and `s`, with `n - 1` |
| Verification out of resource (or: timed out) | the verifier gave up; the statement may still be true | other witnesses (see Traps) |

---

## Part 1 · `Reversible`

Statement: run `n` steps from `s`, flip, and run `n` more steps with the same force field. The
result is `Flip(s)`, exactly, for every `f`, `s` and `n`.

The steps cancel in pairs from the middle: the first step of the way back undoes the last step of
the way out, the second undoes the last but one, and so on.

### A parameter that is a function

**R1 · `f: int -> int`** changes the **context**. The type says that `f` is a function from `int`
to `int`; `f(x)` applies it. About an arbitrary `f` the verifier knows only that equal arguments
give equal results. That is enough to cancel two calls. In the exercise, a step adds `f` at the
current position and the step that undoes it subtracts `f` at the same position, so one step out
and one step back cancel for every force field, with no proof step. Placeholders: `f: int -> int`,
`x z: int` two names for one number, `y: int` anything.

| Experiment | Verifier |
|---|---|
| off R1 `requires x == z` | ✗ postcondition `ensures y + f(x) - f(z) == y` |
| probe `assert f(2 * x - z) == f(x);` | ✓ known |
| probe `assert f(x) == x;` | ✗ unknown |

### Peeling the other end

**R2 · a lemma about the other end, proved by a recursive call** changes the **context**. A
recursive function is defined at one end: `Rep` peels off its last copy, `Run` its last step. The
same fact at the other end is true but not known, because it is about everything in between. State
it as a lemma and prove it by induction: the recursive call adds the fact for `n - 1`.
Dafny often makes that call by itself (**automatic induction**). For `R2_other_end` it does not
manage to; for the lemma you need in the exercise it does. So try an empty body first, and write
the call if that fails. Placeholders: `c: int`, `n: nat`; `Rep(c, n)` is `c` written `n` times.

| Experiment | Verifier |
|---|---|
| probe `assert Rep(c, n + 1) == Rep(c, n) + [c];` | ✓ known |
| probe `assert Rep(c, n + 1) == [c] + Rep(c, n);` | ✗ unknown |
| off R2 `if n > 0 { R2_other_end(c, n - 1); }` | ✗ postcondition `ensures Rep(c, n + 1) == [c] + Rep(c, n)` |

### Choosing the arguments of a lemma call

**R3 · `L(e1, e2);`** changes the **context**: the `ensures` of `L`, with `e1` and `e2` in place of
its parameters, becomes known. The verifier does not call a lemma of yours by itself, even when it
is proved just above. Choose the arguments by matching: write down the term in your goal, put
`L`'s left or right side over it, and read off what each parameter must be. An argument may be any
expression, such as `c + d` here or a whole state in the exercise. Placeholders: `c d: int`,
`n: nat`.

| Experiment | Verifier |
|---|---|
| probe `assert Rep(c + d, n + 2) == [c + d] + Rep(c + d, n + 1);` | ✗ unknown |
| off R3 `R2_other_end(c + d, n + 1);` | ✗ postcondition `ensures Rep(c + d, n + 2) == [c + d] + Rep(c + d, n + 1)` |

### Worked combination

**W1 · R2 + R3:** reversing a sequence twice gives it back, `Rev(Rev(s)) == s`. `Rev` takes the last
element first. (Both lemmas carry `{:induction false}`, which turns off automatic induction, so that
you can see the recursive calls. Without the attribute Dafny makes them by itself.)

- **What is in the way.** With `k = |s| - 1`, the inner `Rev` puts the last element `s[k]` in front
  (the first probe). The outer `Rev` peels its argument at the back, so it does not reach that
  front element (the second probe).
- **The lemma about the other end** (`W1_rev_front`, R2): a front element of the argument ends up at
  the back. Its own induction needs one more step, an `assert` that compares two slices element by
  element.
- **The call** (R3): the argument of the outer `Rev` is `[s[k]] + Rev(s[..k])`, so `x` is `s[k]` and
  the rest is `Rev(s[..k])`. After it the third probe is known.
- **The induction hypothesis** turns `Rev(Rev(s[..k]))` into `s[..k]`.

| Experiment | Verifier |
|---|---|
| off W1 `assert ([x] + s)[..k + 1] == [x] + s[..k];` | ✗ postcondition `ensures Rev([x] + s) == Rev(s) + [x]` |
| off W1 `W1_rev_front(x, s[..k]);` | ✗ postcondition `ensures Rev([x] + s) == Rev(s) + [x]` |
| probe `assert Rev(s) == [s[k]] + Rev(s[..k]);` | ✓ known |
| probe `assert Rev([s[k]] + Rev(s[..k])) == Rev(Rev(s[..k])) + [s[k]];` | ✗ unknown |
| off W1 `W1_rev_front(s[k], Rev(s[..k]));` | ✗ postcondition `ensures Rev(Rev(s)) == s` |
| probe `assert Rev(Rev(s)) == Rev(Rev(s[..k])) + [s[k]];` | ✓ known |
| off W1 `W1_rev_twice(s[..k]);` | ✗ postcondition `ensures Rev(Rev(s)) == s` |

The exercise has the same plan: a lemma about the other end, its call at a compound argument, and
the induction hypothesis.

## Part 2 · `DampNotReversible`

Statement: two different states have the same successor under `Damp`. A function that undoes the step
would have to return both of them for one input, so there is none, and the rewind of Part 1 is
impossible. The cause is the rounding in `v / 4`, not the drag itself: with real numbers in place of
integers, the same formula maps different states to different states.

**R4 · an `assert` at a pair of witnesses** changes the **context**. To prove
`exists a, b :: a != b && F(a) == F(b)` you supply the pair. The verifier tries only terms already
in the proof, and here it needs `F` applied to both values, so naming the pair with `var` is not
enough. Assert the equation. The rest of the body, `a != b`, is computed from the concrete
numbers, and so are divisions such as `139 / 100`. Placeholders: `Price(pounds, pence)`;
`RoundUp` rounds up to whole pounds, so 2.40 and 2.70 both become 3.

| Experiment | Verifier |
|---|---|
| probe `assert a != b;` | ✓ known |
| probe `assert (40 + 99) / 100 == 1;` | ✓ known |
| off R4 `assert RoundUp(a) == RoundUp(b);` | ✗ postcondition `ensures exists a: Price, b: Price :: a != b && RoundUp(a) == RoundUp(b)` |

## Traps

- **The induction hypothesis alone does not fit.** `Reversible(f, s, n - 1)` is about a way back of
  `n - 1` steps that starts at the flipped state after `n - 1` steps. Your way back starts one step
  further out. The verifier does not connect the two, and the postcondition still fails (R2).
- **Your lemma belongs on the way back.** Called at the start `s` it says something true about the
  way out, and the postcondition still fails. The state to use is the one where the second run
  starts (R3).
- **Keep `s` fixed in the recursive call.** `Reversible(f, Fwd(f, s), n - 1)` peels the way out at
  its first step. The parameters are compared in order, and `Fwd(f, s)` is not a part of `s`:
  "cannot prove termination".
- **`n - 1` needs `n > 0`.** Both calls stand under the `if`. At `n = 0` there is nothing to write.
- **`Flip` alone goes back only one position.** `Flip(S(prev, cur))` is `S(cur, prev)`: the particle
  is at `prev` again, with its velocity reversed. To go further back, take `Flip` and then steps.
- **`/` rounds down for a positive divisor.** `3 / 4 == 0` and `-1 / 4 == -1`, so `v - v / 4` takes
  nothing from the velocities 0 to 3.
- **A true pair on which the verifier gives up.** The velocities 0 and -1 at the same position also
  have the same successor, but the assert ends in "Verification out of resource" or a timeout. Take
  positive velocities.
- **"Exactly" is about integers.** With floating-point numbers each step rounds `next`, and the way
  back does not undo the rounding.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| cancel two calls of an unknown function | nothing, once the verifier knows the arguments are equal | R1 |
| peel a recursive function at its other end | a lemma of your own, by induction (often an empty body) | R2 |
| use a lemma at a compound argument | `L(e1, e2);`, matching `L`'s `ensures` against the goal | R3 |
| an operation done twice gives the start back | the other-end lemma, then the induction hypothesis | W1 |
| induction on a step count | `if n > 0 { … }` with the recursive call at `n - 1` | R2 |
| "this function forgets something" | assert that it maps two different values to one | R4 |
| try a checkpoint | copy the file, run `tools/check-file <copy>` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
