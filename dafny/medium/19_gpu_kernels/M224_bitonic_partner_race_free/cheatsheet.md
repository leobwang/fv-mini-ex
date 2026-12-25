# M224 · Bitonic compare-exchange partners via xor: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas with `requires`/`ensures`, datatypes, sets and set
comprehensions, `forall` in specs, helper lemmas called from a proof. **New here:** the topic's
race model (Access, Conflict, RaceFree), bit vectors (`bv8`, `^`, `as` conversions), `opaque`
functions and `reveal`, keeping int/bit-vector crossings in small lemmas, the `forall`
statement that lifts a per-thread lemma to every thread, and witnesses for an `exists` over a set
comprehension.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M224` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path, with "Related location: this proposition could not be proved" at `forall a, b :: a in ph && b in ph ==> !Conflict(a, b)` | some pair of writes in the phase could not be shown conflict-free: the verifier lacks a fact about their addresses | the missing fact about Partner at the threads of the pair, inside a `forall` statement over pairs (R5, W1) |
| a postcondition could not be proved on this return path (related location: your helper's `ensures`) | the helper's fact does not follow from what is known; for a conversion helper, usually a missing `reveal` | `reveal ToBv(), ToInt();` (R1), or the crossing lemma call that supplies it (R4) |
| Verification out of resource | the verifier gave up: here, int and bit-vector arithmetic mixed in one proof | keep each crossing in its own small lemma (R1, R2), and compose without revealing (R4) |
| a precondition for this call could not be proved | a lemma's `requires` does not hold at the call; for the bv8-to-int helper, usually "the argument is below 128" | add `ToBv(t) < 128` to the int-to-bv8 crossing lemma's `ensures`; R3's bit fact then gives `ToBv(t) ^ j < 128` by itself |
| possible violation of postcondition of forall statement (related location: the `exists` in `Written`) | in the body, no access was named that writes the cell | assert the writing access is in the step (R6) |
| assertion might not hold | the asserted fact is not known there; on a membership assert, the thread you named is not known to be active | the fact that makes it active (here, `Partner(t, j) != t`) |

---

## Part 1 · `BitonicRaceFree`

Statement: in one step of bitonic sort with compare distance `j` (a power of two, 1 to 64),
thread `t` (0 <= t < 128) computes its partner `Partner(t, j) = ToInt(ToBv(t) ^ j)`, which is
`t` with the one bit that is set in `j` flipped (`j = 2^k` flips bit `k`). When the partner
is above `t`, the thread is *active* and compare-exchanges `s[t]` and `s[Partner(t, j)]`, so it
may write both. `BitonicStep(j)` is the set of these writes, built from two set comprehensions
(own cells `Own(t) = t`, partner cells).
Prove that no two of them conflict: different threads, same cell.

*Bit vectors:* `bv8` is the type of 8-bit patterns. `^` is bitwise xor: a bit of `x ^ j` is 1
exactly where `x` and `j` differ. `t as bv8` turns an int in `0 .. 255` into its pattern, and
`x as int` turns a pattern back. In the exercise the two conversions are the opaque functions
`ToBv` and `ToInt`.

### Opaque conversions

**R1 · `reveal Byte(), Num();`** changes the **context**. An `opaque function` is a black box:
the verifier knows its signature (and `ensures`, if any) but not its body, not even
`Num(5) == 5`. After the reveal both bodies are known on every path below it. Going from `bv8`
to `int` and back is then automatic: `Num(x)` is in `0 .. 255`, and `Byte(Num(x)) == x`.
Placeholders: `x: bv8`; `Byte(n) = n as bv8`, `Num(x) = x as int` (the exercise's `ToBv`,
`ToInt`).

| Experiment | Verifier |
|---|---|
| probe `assert Num(5) == 5;` | ✗ unknown |
| off R1 `reveal Byte(), Num();` | ✗ postcondition `ensures 0 <= Num(x) < 256 && Byte(Num(x)) == x` |
| probe `assert Num(200) == 200;` | ✓ known |

**R2 · `assert n % 256 == n;`** changes the **context**. `n as bv8` keeps `n` modulo 256, so
`Num(Byte(n))` is `n % 256`. The verifier knows that, but not that `n % 256 == n` for
`0 <= n < 256`, and it searches until it runs out of resource. The assert hands it that fact.
In the exercise the range is `0 <= t < 128`, where the round trip also verifies without the
step, but slowly (about a fifth of the budget); with it, almost at once. Placeholders: `n: int`
with `0 <= n < 256`.

| Experiment | Verifier |
|---|---|
| off R2 `assert n % 256 == n;` | ✗ out of resource `lemma R2_round_trip(n: int)` |

### Bits come for free

**R3 · facts about `bv8` values** change nothing: the verifier decides them bit by bit, so a true
one needs no step. Xor twice with the same mask is the identity, and two values below 128 (top
bit clear) xor to a value below 128. A false one fails: `x ^ m != x` needs `m != 0`, which
`ValidJ(j)` gives in the exercise. No step: every probe is either known or unknown.
Placeholders: `x m: bv8`, both below 128.

| Experiment | Verifier |
|---|---|
| probe `assert (x ^ m) ^ m == x;` | ✓ known |
| probe `assert x ^ m < 128;` | ✓ known |
| probe `assert x ^ m != x;` | ✗ unknown |

### Composing the crossings

**R4 · lemma calls with the conversions kept opaque** change the **context**.
`Mate(Mate(t, m), m) == t` crosses from int to bv8 and back at `t` (R2), and from bv8 to int
and back at `Byte(t) ^ m` (R1). Called as lemmas, the two crossings are equations about the
opaque `Byte` and `Num`. With R3's `(x ^ m) ^ m == x` the rest is rewriting, so the lemma
verifies quickly. Revealing the conversions here instead puts int and bit-vector arithmetic into
one proof, and the verifier runs out of resource: that is the probe. Placeholders: `t: int`
with `0 <= t < 256`, `m: bv8` with `m != 0`, `Mate(t, m) = Num(Byte(t) ^ m)` (the exercise's
`Partner`).

| Experiment | Verifier |
|---|---|
| probe `reveal Byte(), Num();` | ✗ out of resource `lemma R4_mate_twice(t: int, m: bv8)` |
| off R4 `R2_round_trip(t);` | ✗ postcondition `ensures Mate(Mate(t, m), m) == t` |
| off R4 `R1_back(Byte(t) ^ m);` | ✗ postcondition `ensures 0 <= Mate(t, m) < 256` · ✗ postcondition `ensures Mate(Mate(t, m), m) == t` · ✗ postcondition `ensures Mate(t, m) != t` |

In the exercise the bv8-to-int crossing has the precondition `x < 128`, so that the partner
stays inside the block. At `ToBv(t) ^ j` that is R3's bit fact, given `ToBv(t) < 128`: let the
int-to-bv8 crossing ensure that too.

### From one thread to every thread

**R5 · `forall t | P(t) ensures Q(t) { L(t); }`** changes the **context**. A lemma call gives
its fact for ONE thread. The `forall` statement proves `Q` for an arbitrary `t` (its body runs
once, on a fresh `t`), and afterwards `forall t :: P(t) ==> Q(t)` is known. The statement can
range over several variables: over two arbitrary accesses `x`, `y` of a set, its body can call the
lemma at the thread of each, which no single call outside could name (W1). Placeholders: `m: bv8` with `m != 0`, the
lemma `R4_mate_twice` as `L`.

| Experiment | Verifier |
|---|---|
| off R5 `forall t \| 0 <= t < N ensures 0 <= Mate(t, m) < 256 && Mate(Mate(t, m), m) == t { R4_mate_twice(t, m); }` | ✗ postcondition `ensures forall t :: 0 <= t < N ==> 0 <= Mate(t, m) < 256 && Mate(Mate(t, m), m) == t` |

### Worked combination

**W1 · R4 + R5:** a "swap with your mate" step of 90 workers is `Clean`. Worker `t` is active
when `Mate(t, m) > t` and then stores into `Me(t) = t` and `Mate(t, m)`. Two different workers
clash only when two mate cells are equal, or an own cell is another active worker's mate cell.
So take two arbitrary stores `x`, `y` of the step in a `forall` statement (R5), and state
"`Mate` is its own inverse" (R4) at the worker of each. The verifier rules out both cases by
itself: equal mate cells give equal workers (apply `Mate` to both), and `t == Mate(u, m)` gives
`Mate(t, m) == u < t`, so `t` is not active. It also splits the set-comprehension cases by itself,
so the one `forall` statement is the whole proof.

| Experiment | Verifier |
|---|---|
| off W1 `R4_mate_twice(x.who, m);` | ✗ forall postcondition `ensures !Clash(x, y)` |
| off W1 `R4_mate_twice(y.who, m);` | ✗ forall postcondition `ensures !Clash(x, y)` |

The exercise's step is W1's with 128 threads and a power-of-two `j`, so the partners stay
inside the block: your crossing lemmas carry the bound 128 instead of 256.

## Part 2 · `BitonicCovers`

Statement: every cell `a` in `0 .. 127` is `Written`: some access `Access(t, a, true)` is in
`BitonicStep(j)`. So the step leaves no element out of the compare-exchange. `Written` is an
`exists`, and a `forall` statement over the cells (R5's construct, on one variable) lets you
handle one arbitrary cell `a`.

### Naming the witness

**R6 · `assert F(t) in (set k | R(k) :: F(k));` before an `exists` goal** changes the
**context**. The verifier never invents a witness: it tries only terms already in the proof.
Asserting that a concrete element is in the set puts it there, and the `exists` follows. The
membership itself is proved when the element is written as the comprehension writes it,
`F(t)`: `Op(3, DblUp(3), true)` is known to be in `HalfStep()`, `Op(3, 7, true)` is not. With
two comprehension parts, a case split decides which part holds the element. Placeholders:
`HalfStep()` (worker `t < 45` stores into `Dbl(t) = 2t` and `DblUp(t) = 2t + 1`), `Stored(ops, c)`
(some Op stores into `c`).

| Experiment | Verifier |
|---|---|
| probe `assert Op(3, 7, true) in HalfStep();` | ✗ unknown |
| probe `assert Op(3, DblUp(3), true) in HalfStep();` | ✓ known |
| off R6 `assert Op(c / 2, Dbl(c / 2), true) in HalfStep();` | ✗ forall postcondition `forall c \| 0 <= c < N ensures Stored(HalfStep(), c) {` |
| off R6 `assert Op(c / 2, DblUp(c / 2), true) in HalfStep();` | ✗ forall postcondition `forall c \| 0 <= c < N ensures Stored(HalfStep(), c) {` |

In the exercise the two cases are "`a` is its own thread's cell" (thread `a` is active) and
"`a` is its partner's partner cell" (thread `Partner(a, j)` is active, because its partner is
`a`, which is above it). The second case needs `Partner(a, j) != a`, so put that into your
Partner helper's `ensures` as well.

## Traps

- **Revealing the conversions where you compose them runs out of resource.** With only
  `reveal ToBv(), ToInt();` in the Partner helper, the verifier mixes int and bit-vector
  arithmetic and gives up (R4's probe shows the same thing). Reveal only inside the two small
  crossing lemmas; call them from the helper.
- **Opaque means nothing is known.** Without the reveal, the verifier cannot even evaluate
  `ToInt(5)`. A crossing lemma without its reveal fails on its own `ensures`.
- **The partner must stay inside the block.** `Partner(Partner(t, j), j)` needs
  `0 <= Partner(t, j) < BLOCK` before it even makes sense. That rests on `ToBv(t) < 128` and the
  bit fact of R3. Without `ToBv(t) < 128` in the int-to-bv8 crossing lemma, the call of the
  bv8-to-int one fails its precondition.
- **One call is one thread.** `PartnerFacts(0, j);` (or any single call) in the race lemma
  leaves the same postcondition error as no call: the threads that matter are the ones behind
  two arbitrary accesses of the set, so the call goes inside a `forall` statement (R5).
- **Range over the pairs, not over the threads.** Lifting the helper to every thread
  (`forall t | 0 <= t < BLOCK ensures … { PartnerFacts(t, j); }`) is a true fact and may verify, but
  the verifier must then pick the two threads of each pair by itself. With another random seed of
  the solver it usually fails. Naming `a.tid` and `b.tid` leaves nothing to pick (W1).
- **A reveal in the race lemma runs out of resource too.** `reveal ToBv(), ToInt();` as the
  whole body of `BitonicRaceFree` gives "Verification out of resource" on it. The
  helper, called at both threads of a pair, is what the race lemma needs.
- **`ValidJ` is used only for `0 < j < 128`.** The proof needs `j != 0` (so the partner is not
  the thread itself) and `j < 128` (so the partner stays in the block). Bitonic sort runs only
  powers of two, which the spec states, but nothing in the proof uses the single set bit.
- **The model counts both writes of a compare-exchange.** The kernel swaps only when the pair
  is out of order and reads both cells. Counting both writes always covers that: a read
  conflicts only where the same thread's write to the same cell already would, and fewer writes
  cannot create a conflict.
- **Race freedom is about the phase, not the order.** The proof never runs the threads. It is
  the license to run the phase synchronously: every thread reads memory as it was before the
  phase, and all writes land together.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** Look for the missing fact (a lifted fact, a
  bound, a `reveal`, or a witness).

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| use the body of an opaque function | `reveal ToBv(), ToInt();` | R1 |
| bv8 to int and back | `reveal` both; `ToBv(ToInt(x)) == x` follows | R1 |
| int to bv8 and back, `0 <= t < 256` | `reveal` both; `assert t % 256 == t;` | R2 |
| a fact about xor of `bv8` values | nothing: bit facts are automatic (`(x ^ j) ^ j == x`, `x ^ j < 128`) | R3 |
| a fact about `ToInt(ToBv(t) ^ j)` | call the two crossing lemmas, no `reveal` | R4 |
| a per-thread lemma as a fact about every thread | `forall t \| P(t) ensures Q(t) { L(t, j); }` | R5 |
| race freedom of a phase built from comprehensions | `forall x, y \| x in S && y in S ensures !Conflict(x, y) { L(x.tid, j); L(y.tid, j); }` with "the partner function is its own inverse" as `L` | R5, W1 |
| an `exists w :: X(w) in S` goal | `assert X(t) in S;` for a concrete `t`, written as `S` writes its elements | R6 |
| a witness that depends on a case | `if C { assert X(t1) in S; } else { assert X(t2) in S; }` | R6 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
