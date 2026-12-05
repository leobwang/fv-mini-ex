# E130 · 24-bit PSN classification: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there (with the
function above it). Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: functions and lemmas with `requires`/`ensures`, datatypes with plain
constructors, `const`, hex literals with `_`, and Euclidean `%` (E123: `0 <= x % m < m` even for
a negative `x`). **New here:** the topic's wire-PSN model (a true count `t` travels as
`t % PSN_MOD`), InfiniBand's half-space rule for classifying a PSN against the ePSN, a function
whose body is checked by given lemmas, and `%` on a difference as a distance around a circle.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny E130` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | in a given lemma such as `Agrees` or `Tests`: your function's body gives a different `Kind` there, for some input the `requires` allow | work the body out by hand on the failing case (a tie, a wrap past 0, `p == e`) and fix that branch |
| function precondition could not be proved (+ related location: the function's `requires`) | the function is applied to an argument not known to be in range | a `requires` on the caller, or apply it to `x % PSN_MOD` (R1) |
| assertion might not hold | the asserted fact is false, or not known, at that point | the step that would supply it |

A lemma reports one failing `ensures` per return path: when the first `ensures` of `Tests` fails,
the second is assumed and not reported. Fix the first error first.

---

## Part 1 · `Classify24`

Statement: InfiniBand RC (reliable connected) transport, responder side, and only its PSN check.
Every request packet carries a 24-bit PSN (packet sequence number). The true count `t` of a
long-lived queue pair travels as `t % PSN_MOD`, with `PSN_MOD = 2^24` (`0x100_0000`), so a wire
PSN is an int in `[0, PSN_MOD)`. Picture them on a circle: after `PSN_MOD - 1` comes `0`. The
responder keeps `e`, the ePSN (expected PSN): the PSN of the next request it will execute.
`PSN_HALF = 2^23` (`0x80_0000`), half the circle.

The IB rule splits the circle in half around `e`. `p == e`: `Expected`, execute it. `p` is one of
the `PSN_HALF` PSNs just before `e` (`e - 1`, `e - 2`, …, `e - PSN_HALF`, going backwards past
`0` when needed): `Duplicate`, a retransmission of a request already executed, which the responder
acknowledges again without executing it twice. Anything else: `Ahead`, so packets in between were
lost, and the responder answers with a NAK sequence error carrying `e`.

`ClassifyInt(t, e)` is the same rule on true counts, where nothing wraps: equal, less, greater.
Write the body of `Classify24(p, e)`, a compiled function on wire PSNs. The given lemmas, whose
empty bodies are frozen, are the checks. `Agrees(t, e)` says `Classify24` on the wire PSNs
`t % PSN_MOD` and `e % PSN_MOD` equals `ClassifyInt(t, e)` whenever `t` lies at most `PSN_HALF`
before `e` and less than `PSN_HALF` after it (`-PSN_HALF <= t - e < PSN_HALF`): that window holds
exactly `PSN_MOD` true counts, one for each wire PSN. `Tests` checks two packets across the wrap.
With the right body the verifier proves both lemmas with no steps.

### A function and its checks

**R1 · a function with `requires` and a body** changes the **context**: wherever `F(t)` appears,
the verifier knows it equals the body at `t`, and on literals it works the body out by itself. A
lemma about `F` with an empty body is therefore a check of `F`'s body, and a lemma with literal
arguments (like `Tests`) is a unit test. The `requires` adds a **goal** at every application
`F(t)`, in code and in specs alike: `Agrees` may apply `Classify24` to `t % PSN_MOD` because
Euclidean `%` puts that in range. Placeholders: `Toward(h)`, the turn from north to heading
`h` in `[0, 360)`: `Hold` at `0`, `Right` below `180`, `Left` from `180` on.

| Experiment | Verifier |
|---|---|
| off R1 `requires 0 < h < HALF_TURN` | ✗ precondition `ensures Toward(h) == Right` · ✗ postcondition `ensures Toward(h) == Right` |
| probe `assert Toward(90) == Right;` | ✓ known |
| probe `assert Toward(180) == Left;` | ✓ known |
| probe `assert Toward(400) == Left;` | ✗ precondition `assert Toward(400) == Left;` |

Without the `requires`, `Toward(h)` in the `ensures` has no range for `h` (the precondition
error), and `h` could be `200`, which turns `Left` (the postcondition error). The tie at exactly
`180` falls on whichever side the body's comparison puts it: here `<` sends it `Left`.

### Distance around a circle

**R2 · `(b - a) % FULL`** (Euclidean `%` on a difference) changes the **context**: it is the
distance from `a` forward to `b` around a circle of `FULL` values, in `0 .. FULL - 1` even when
`b < a`. Taking `% FULL` of `a` and `b` first changes nothing, so it is also the distance between
the wire values of two true counts. When the true difference already lies in `0 .. FULL - 1`,
the `%` leaves it alone; outside that range the wrap loses whole turns. Placeholders: `FULL = 360`
degrees, gyro angles `a`, `b` (any ints; the compass shows `a % FULL`).

| Experiment | Verifier |
|---|---|
| off R2 `requires 0 <= b - a < FULL` | ✗ postcondition `ensures (b % FULL - a % FULL) % FULL == b - a` |
| probe `assert (10 - 350) % FULL == 20;` | ✓ known |
| probe `assert 0 <= (a - b) % FULL < FULL;` | ✓ known |
| probe `assert (b % FULL - a % FULL) % FULL == (b - a) % FULL;` | ✓ known |
| probe `assert a % FULL <= b % FULL;` | ✗ unknown |

The last probe is why plain `<` on wire values is wrong: `b` can be ahead of `a` while its wire
value is smaller (350 then 10). The distance never has that problem.

### Worked combination

**W1 · R1 + R2:** `Steer(h, g)`, the turn from heading `h` to target `g`. The clockwise distance
`(g - h) % FULL` decides: below `HALF_TURN` is `Right`, the rest, the exactly-opposite heading
included, is `Left`. `SteerInt` says the same on gyro angles, `W1_agrees` checks `Steer` against
it inside a half-turn window (`b` at most `HALF_TURN` behind `a`, less than `HALF_TURN` ahead),
and `W1_tests` checks turns across north and the tie. Like `Agrees`, the lemmas have empty bodies.

| Experiment | Verifier |
|---|---|
| off W1 `else if (g - h) % FULL < HALF_TURN then Right` | ✗ postcondition `ensures Steer(a % FULL, b % FULL) == SteerInt(a, b)` · ✗ postcondition `ensures Steer(350, 10) == Right` |
| off W1 `requires -HALF_TURN <= b - a < HALF_TURN` | ✗ postcondition `ensures Steer(a % FULL, b % FULL) == SteerInt(a, b)` |
| probe `assert (b % FULL - a % FULL) % FULL != HALF_TURN;` | ✗ unknown |
| probe `assert b - a == -HALF_TURN ==> (b % FULL - a % FULL) % FULL == HALF_TURN;` | ✓ known |

The first step's row shows the checks catching a missing branch. The second shows why the window
is there: two angles a full turn apart show the same heading, so outside a window of `FULL` true
differences no function of the wire values can agree. The probes are the tie: at the window's
closed end the distance is exactly `HALF_TURN`, and the body must send it to the side the window
says (`b < a`, so `Left`). In the exercise the closed end is `t - e == -PSN_HALF`: the oldest
duplicate.

## Traps

- **The tie.** `t - e == -PSN_HALF` is inside the window of `Agrees`, and there the distance from
  `p` forward to `e` is exactly `PSN_HALF`. It must be a `Duplicate`, so that comparison is `<=`,
  not `<`. With `<`, `Agrees` fails and `Tests` still passes.
- **Plain comparison on wire PSNs.** `p < e` calls `0xFF_FFFF` (just before `0` on the circle)
  `Ahead` of `0`. Compare distances, never raw wire values (R2's last probe).
- **The distance 0.** `(e - p) % PSN_MOD` is `0` when `p == e`, and `0 <= PSN_HALF`. Test
  `p == e` first, or the expected packet comes out a `Duplicate`.
- **Which direction.** `(e - p) % PSN_MOD` is how far `p` lies before `e`; `(p - e) % PSN_MOD` is
  how far it lies after. Either works if the comparison and the tie are adjusted:
  `(p - e) % PSN_MOD < PSN_HALF` is `Ahead`.
- **The lemma bodies are frozen.** You cannot add proof steps to `Agrees` or `Tests`; the body of
  `Classify24` alone must make them verify. With a correct body they need none.
- **`ClassifyInt` is ghost.** `Classify24` gets only wire PSNs, so it could not call it anyway: the
  true counts are lost on the wire.
- **Use `int` and `%`, not `bv24`.** Bit-vector conversions in proofs run out of resources.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a function with a range precondition | `function F(x: int): T requires 0 <= x < M { … }` | R1 |
| a body that picks one of several constructors | `if c1 then A else if c2 then B else C` | R1 |
| a unit test of a function | `lemma Tests() ensures F(3) == B { }` | R1 |
| bring a true count onto the wire | `t % PSN_MOD` (always in `[0, PSN_MOD)`, so `F(t % PSN_MOD)` is allowed) | R1, R2 |
| distance from `a` forward to `b` on a circle of `M` values | `(b - a) % M`, in `0 .. M - 1` | R2 |
| the wrap does not change a distance | `(b % M - a % M) % M == (b - a) % M` (known, no step) | R2 |
| classify by half spaces | test equality first, then `distance < half` / `<= half`, chosen by the window's closed end | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
