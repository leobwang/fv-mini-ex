# M141 · QUIC packet-number decoding: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method or lemma **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods with `requires`/`ensures`, `if`/`else`, `const`, functions,
`assert`, and `forall` in specs. **New here:** QUIC packet-number truncation and decoding
(RFC 9000 Appendix A.3), what the verifier knows about `%` with a literal modulus, a
closest-point postcondition (a `forall` over every competitor), and range edges in such a
postcondition.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M141` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `forall` of the closest-candidate `ensures`) | on some path the returned number is not the closest one with that low byte: a move by one window is missing, or goes the wrong way | compare the candidate's distance from `expected` with `HALF` in both directions (R2) |
| a postcondition could not be proved on this return path (+ related location: the `<` of `0 <= pn < LIMIT`) | a move up can leave the packet-number range | take the move up only when its result is below `LIMIT` (R3) |
| a postcondition could not be proved on this return path (+ related location: the `0 <=` of `0 <= pn < LIMIT`) | a move down can go below 0 | take the move down only when its result is at least 0 (R3, W1) |
| a postcondition could not be proved on this return path (+ related location: `pn % W == truncated`) | the low byte of the result is wrong | build the candidate as in R1, and move only by whole windows `W` |
| out-parameter 'pn', which is subject to definite-assignment rules, might be uninitialized at this return point | some path never assigns `pn` | give every branch of the `if` an assignment |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `Decode`

Statement: QUIC numbers packets `0, 1, 2, …` in each packet-number space (a connection has
three, Initial, Handshake and Application Data, each starting at 0, and a sender may skip
numbers), always below `LIMIT = 2^62`, but a packet header carries only the low bits of its number. Here the field is one byte
(`pn_nbits = 8`), so a packet numbered `x` carries `truncated = x % W`, with the window
`W = 2^8 = 256` and `HALF = W / 2 = 128`. The receiver remembers `largest`, the largest packet
number it has received (`-1` before the first), and expects `expected = largest + 1` next.
`Decode` recovers a full packet number from `truncated`: among all packet numbers `q` (so
`0 <= q < LIMIT`) with `q % W == truncated`, return one closest to `expected`. `Abs` is the
absolute value, so `Abs(q - expected)` is the distance from `q` to `expected`.

The given lemma `Recovers` says why closest is right: if the true number `x` is less than `HALF`
from `expected`, every candidate at least as close as `x` with the same low byte is `x` itself.
So decoding is correct as long as the sender never lets a packet number drift `HALF` or more away
from what the receiver expects (RFC 9000 §17.1 makes the sender choose a field wide enough for
that). It is the same half-space rule as RFC 1982 serial numbers (E112).

The exercise is code, not proof: with the literal `W`, every arithmetic fact the verifier needs is
one it finds by itself (R1). What must be right is the algorithm and its edges, and the
postcondition that fails tells you which part is wrong (*Reading the verifier output*).

### Low bits with `%`

**R1 · `x % K` with a literal (or `const`) `K`** changes nothing by itself: the **context**
already knows the facts below, with no step. Dafny's `%` is never negative, even for negative `x`
(`-3 % 10` is `7`, unlike C), so `x - x % K` is the multiple of `K` at or below `x`: `x` with its
last digit cleared. Adding `d < K` then puts `d` in that digit. This is the integer form of
RFC 9000's bit masking `(expected & ~mask) | truncated`. With a variable modulus `m`, the same
facts are nonlinear arithmetic, and the verifier often fails on them; the problem's `W` is a
`const` for that reason. This entry has no step. Placeholders: `K = 10`, `x: int`, a digit `d` in
`[0, K)`, a variable `m > 0`.

| Experiment | Verifier |
|---|---|
| probe `assert 0 <= x % K < K;` | ✓ known |
| probe `assert (x - x % K) % K == 0;` | ✓ known |
| probe `assert x - K < x - x % K <= x;` | ✓ known |
| probe `assert (x - x % K + d) % K == d;` | ✓ known |
| probe `assert (x + K) % K == x % K;` | ✓ known |
| probe `assert (-3) % K == 7;` | ✓ known |
| probe `assert 0 <= x % m < m;` | ✓ known |
| probe `assert (x - x % m) % m == 0;` | ✗ unknown |

The last probe is the contrast: the fact that is free with `K` is not proved with `m`.

### The closest point

**R2 · a closest-point postcondition `forall q :: Ok(q) ==> Gap(r, x) <= Gap(q, x)`** changes the
**goal list**: one goal that covers every competitor `q` at once, checked on every path through
the body. With a literal `K`, the verifier proves it by itself, so the work is the code: a path
that returns a farther point fails this postcondition. In the guide, `r` starts at the multiple of
ten at or below `x` (R1), and the step rounds up when `x` is more than half a window above it.
The `<=` in the postcondition allows ties: when two points are equally close, either is a right
answer. Placeholders: `K = 10`, `Gap(a, b)` (the distance between `a` and `b`), `x: int`,
`Ok(q)`: `q` is an allowed answer (in the guide, `q % K == 0`).

| Experiment | Verifier |
|---|---|
| off R2 `if x % K > K / 2 { r := r + K; }` | ✗ postcondition `ensures forall q :: q % K == 0 ==> Gap(r, x) <= Gap(q, x)` |
| probe `assert Gap(r, x) <= K / 2;` | ✓ known |
| probe `assert x % K == 5 ==> Gap(r + K, x) == Gap(r, x);` | ✓ known |

The first probe is why the answer is closest: it is at most half a window away, and every other
multiple of ten is at least half a window away. The second is a tie: at `x % K == 5` both
neighbours are 5 away, and the guide keeps the lower one.

### Range edges

**R3 · a range in the postcondition** (`0 <= r < M`, and only in-range `q` in the `forall`)
changes the **goal list**: the range is one more goal. Near an edge, the nearest point can fall
outside the range. Then the closest point inside it is the neighbour on the other side, and the
code must say so. When it does not, it is the range postcondition that fails, not the closest-point
one: the out-of-range point is closer than every in-range `q`. Placeholders: `M = 100`, `x` in
`[0, M)`.

| Experiment | Verifier |
|---|---|
| probe `assert r < M;` | ✗ unknown |
| off R3 `if r >= M { r := r - K; }` | ✗ postcondition `ensures 0 <= r < M && r % K == 0` |

The probe sits before the step: after rounding, `x = 97` gives `r = 100`, one past the range.

### Worked combinations

**W1 · R1 + R2 + R3:** the multiple of ten in `[0, M)` closest to **any** `x`, below or above
the range. Round with R1 and R2, then bring the result back inside, one edge at a time: each edge
has its own step, and each missing step breaks the same range postcondition (at a different
half of it).

| Experiment | Verifier |
|---|---|
| off W1 `if r >= M { r := M - K; }` | ✗ postcondition `ensures 0 <= r < M && r % K == 0` |
| off W1 `if r < 0 { r := 0; }` | ✗ postcondition `ensures 0 <= r < M && r % K == 0` |

The exercise uses all three: a first candidate from R1 (with `truncated` instead of `0` in the
low byte), the closest-point decision of R2 (in both directions: the first candidate can be above
`expected` as well as below), and an edge condition for each direction as in R3 and W1. W1 pulls
the result back after the fact; checking the edge before a move works as well.

## Traps

- **Both directions.** `expected - expected % W + truncated` can be up to `W - 1` below or above
  `expected`, depending on whether `truncated` is below or above `expected % W`. Moving only up
  (or only down) fails the closest-candidate postcondition.
- **The upper edge.** Dropping the condition that the move up stays below `LIMIT` (in the RFC:
  `candidate < 2^62 - W`) breaks `pn < LIMIT`: the postcondition error points at the `<` of
  `0 <= pn < LIMIT`. Near `LIMIT` the neighbour above is not a packet number, so the candidate
  itself is the closest valid one.
- **The lower edge.** Dropping the condition that the move down stays at least 0 (in the RFC:
  `candidate >= W`) breaks `0 <= pn`. This edge is real: right after the start
  (`largest = -1`, `expected = 0`), any `truncated > HALF` puts the candidate more than `HALF`
  above `expected`.
- **Ties are free.** When the candidate is exactly `HALF` from `expected`, it and its neighbour are
  equally close; the `<=` in the `ensures` accepts either. So `<=` versus `<` in the `HALF`
  comparisons does not matter. In the edge conditions it can: `candidate <= LIMIT - W` instead of
  `candidate < LIMIT - W` lets the move up reach `LIMIT` itself, and breaks `pn < LIMIT`.
- **No bit masks.** Dafny's `int` has no `&` or `|`. Clearing the low byte is `x - x % W`, and
  putting `truncated` in it is `+ truncated` (R1). Dafny's `%` is never negative, so this holds
  for every `x`.
- **Keep `W` a literal.** The verifier proves every `%` fact here because `W` is a `const` equal to
  a literal. With a variable window, the same proofs need nonlinear helper lemmas (R1's last
  probe).
- **The decoding is only as good as the sender.** `Recovers` needs the true number less than `HALF`
  from `expected`. A packet that arrives `HALF` or more out of place decodes to the wrong number,
  with no error: the receiver cannot tell.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| clear the last digit of `x` (base `K`) | `x - x % K`, the multiple of `K` at or below `x` | R1 |
| put digit `d` there | `x - x % K + d`, then `(…) % K == d` is known | R1 |
| `%` of a negative number | never negative: `(-3) % K == 7` | R1 |
| "r is a closest point to x" | `forall q :: Ok(q) ==> Gap(r, x) <= Gap(q, x)` in the `ensures` (`Ok(q)`: `q` is an allowed answer) | R2 |
| round to the nearest multiple | `if x % K > K / 2 { r := r + K; }` after R1 | R2 |
| a tie between two neighbours | nothing: `<=` accepts either | R2 |
| stay inside `[0, M)` after a move | `if r >= M { r := r - K; }` (R3), or a check before the move | R3, W1 |
| one condition per edge | `if r >= M { r := M - K; }` and `if r < 0 { r := 0; }` | W1 |
| which part of the code is wrong | the related location of the failed `ensures` | |
| why closest decoding is correct | `Recovers`: true number less than `HALF` from `expected` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
