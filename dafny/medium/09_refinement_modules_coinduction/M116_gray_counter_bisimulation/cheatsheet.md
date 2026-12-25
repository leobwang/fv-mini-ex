# M116 · Gray-code counter matches a binary counter: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** E103 (`Stream<T>`, `Nth`, `Map`, a corecursive function driven by a state, a
`greatest lemma {:induction false}` that proves two streams equal by a call at the arguments the
tails start at), M112 (a `greatest predicate`, a greatest lemma that proves one by a call at the
next state, a `requires` on a greatest lemma), and Dafny basics: datatypes, functions, lemmas,
`requires`/`ensures`. **New here:** bit-vector types (`bv3`) and their operators, a plain lemma
about one start state proved through a greatest lemma about every state, and a **simulation
relation**: the `requires` of a greatest lemma that relates the states of two machines, so the
lemma can prove that the two machines give the same stream.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails); a probe that is a whole declaration or a call lists its errors instead |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny M116` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures` only) | in a plain lemma about a start state: nothing in the body proves the infinite claim | one call of a helper greatest lemma at the start state (R2) |
| the same, with "this proposition could not be proved" at `OneBitSteps(s.tail)` in the predicate's body | the predicate was unfolded once; the head part is proved, the tail part is not. In a plain lemma this is the same "no helper yet" as the row above | in the helper, the recursive call at the next state (R2, W1) |
| the same, with "this proposition could not be proved" at `Cons(head: T, tail: Stream<T>)` in the `codatatype` declaration | an equality of two streams: the heads are equal, the tails are not shown equal. Either the call is missing or at the wrong states, or the helper has no `requires` and is false | the call at the next states of both machines; a simulation relation in the `requires` (R3) |
| a precondition for this call could not be proved (+ related location: one conjunct of the helper's `requires`) | at the recursive call: one step of both machines does not keep that conjunct, so the relation is too weak (or `b` was not advanced). At the start call: the relation is false at the start pair | add the conjunct that makes the step keep it (R3, W2), or fix the start arguments / the polarity |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `Hamming1`

Statement: the hardware state is `HW(g, p)`, a 3-bit Gray register `g: bv3` and a phase
flip-flop `p`. Each cycle, `Step` flips bit 0 of `g` when `p` is false; when `p` is true it flips
bit 1 if bit 0 of `g` is set and bit 2 if it is clear (from reset that is the bit left of `g`'s
lowest set bit, and `100` wraps to `000`); `p` toggles.
From reset `HW(0, false)` the register counts `000, 001, 011, 010, 110, 111, 101, 100, 000, …`.
`GrayOut(h)` is `g` at every cycle, and `OneBitSteps(s)` says that consecutive values of `s` differ
in exactly one bit (`Pop(x)` counts the 1 bits of `x`, so `Pop(a ^ b) == 1` is "one bit differs").
That is what an async FIFO needs: a pointer read in the other clock domain halfway through a
change is either the old value or the new one. Prove `OneBitSteps(GrayOut(HW(0, false)))`.

### Bit-vectors

**R1 · `bvN` values and their operators** change the **goal**: a goal about bit-vectors is
decided bit by bit, so a true fact needs no proof steps. `x: bv3` is a 3-bit value `0..7`; `^` is
bitwise xor, `&` bitwise and, `>>` shift right, and `+` wraps modulo 8 (`7 + 1 == 0`). A
non-recursive function whose body tests bits (the guide's `Low`, the exercise's `Pop`, `Step` and
`FromGray`) unfolds wherever it is applied and is decided the same way. What the verifier cannot
do is prove a fact that is false for some `x`: then it needs a `requires` that rules those `x`
out. `x ^ 1 == x + 1` holds exactly when bit 0 of `x` is clear (no carry). Placeholders:
`x: bv3`, `Low(x)` = bit 0 of `x` as a number.

| Experiment | Verifier |
|---|---|
| off R1 `requires x & 1 == 0` | ✗ postcondition `ensures x ^ 1 == x + 1` |
| probe `assert (x ^ 4) ^ 4 == x;` | ✓ known |
| probe `assert (7 as bv3) + 1 == 0;` | ✓ known |
| probe `assert (x >> 1) & 4 == 0;` | ✓ known |
| probe `assert Low(x ^ 1) + Low(x) == 1;` | ✓ known |
| probe `assert x ^ 2 == x + 2;` | ✗ unknown |

The last probe is false when bit 1 of `x` is set (`2 ^ 2 == 0`, but `2 + 2 == 4`). In the exercise,
the head part of `OneBitSteps` at `GrayOut(h)` is `Pop(h.g ^ Step(h).g) == 1`: `Step` and `Pop`
unfold, `h.g ^ (h.g ^ flip)` is `flip`, and `flip` is 1, 2 or 4 whatever `p` is. All of that is
bit-level, so it needs no step.

### From one start state to every state

**R2 · a plain lemma about one start state** changes the **goal list** only through a call. It
cannot be proved by unfolding: `Rising(Up(0))` is an infinite claim. A greatest lemma with no
parameter does not help either: its recursive call can only be at the same, only, state, which
gives the statement again and not the tail (the probe). So prove a greatest lemma about **every**
state, whose call moves to the next state (M112), and make the start lemma one call of it at the
start state. Placeholders: the guide's `codatatype IStream<T> = SCons(hd: T, tl: IStream<T>)`,
`Up(n) = n, n + 1, …`, and `Rising(s)` (every element `<` the next).

| Experiment | Verifier |
|---|---|
| off R2 `R2_from(n + 1);` | ✗ postcondition `ensures Rising(Up(n))` |
| off R2 `R2_from(0);` | ✗ postcondition `ensures Rising(Up(0))` |
| probe `greatest lemma {:induction false} R2_fixed() ensures Rising(Up(0)) { R2_fixed(); }` | ✗ postcondition `R2_fixed()` |

Both `off` rows also give the related location "this proposition could not be proved" at
`Rising(s.tl)` in the predicate's body: in a plain lemma, the verifier still unfolds the
predicate once before giving up. In the exercise, the stub's error points to `OneBitSteps(s.tail)`
for the same reason.

## Part 2 · `Equiv`

Statement: `FromGray(g) = g ^ (g >> 1) ^ (g >> 2)` decodes a 3-bit Gray code to the binary number
it stands for, and `BinCount(b)` is the plain binary counter `b, b + 1, …` (modulo 8). Prove that
the Gray counter from reset, decoded at every cycle, is the binary counter from 0:
`Map(FromGray, GrayOut(HW(0, false))) == BinCount(0)`. Two different machines give the same
stream; the proof relates their states.

### A simulation relation

**R3 · a simulation relation in the `requires` of a greatest lemma** changes the **context** and
the **goal list**. To prove that two machines give the same stream, give the greatest lemma one
parameter per machine state: `(x, y)` for `Cache`, `n` for `Up`. "The same stream from every pair
of states" is false (`Cache(0, 5)` is not `Up(0)`), so a `requires R(states)` restricts the lemma
to the related pairs. In the body, `R` is context. The recursive call is at the **next** states of
both machines, and there the verifier must prove `R` again, so `R` must hold at the start pair
(the start lemma's call) and be kept by one step of both machines (the recursive call). Usually
`R` has two kinds of conjunct: a **coupling** (the outputs agree: `x == n`) and facts that make
the step right (the stored copy is right: `y == n + 1`). Placeholders: `Cache(x, y)`, a register
`x` with a stored copy `y` of its next value, which outputs `x` and moves to `(y, y + 1)`;
`x y n: int`.

| Experiment | Verifier |
|---|---|
| off R3 `requires x == n && y == n + 1` | ✗ postcondition `ensures Cache(x, y) == Up(n)` |
| off R3 `R3_sim(y, y + 1, n + 1);` | ✗ postcondition `ensures Cache(x, y) == Up(n)` |
| probe `greatest lemma {:induction false} R3_weak(x: int, y: int, n: int) requires x == n ensures Cache(x, y) == Up(n) { R3_weak(y, y + 1, n + 1); }` | ✗ precondition `R3_weak(y, y + 1, n + 1);` |
| off R3 `R3_sim(0, 1, 0);` | ✗ postcondition `ensures Cache(0, 1) == Up(0)` |
| probe `R3_sim(0, 2, 0);` | ✗ precondition `requires x == n && y == n + 1` |

Without the `requires`, or without the call, the related location is the constructor
`SCons(hd: T, tl: IStream<T>)`: the tails are not shown equal. With the coupling only (`R3_weak`)
the error moves to the call: at the next pair `(y, y + 1)` and `n + 1`, the coupling would be
`y == n + 1`, which nothing says. That is the sign of a relation that is too weak: not a false
lemma, but a step that does not keep the relation. `R3_sim(0, 2, 0)` fails at the start instead.

In the exercise, the helper's parameters are a Gray state and a binary count, and its `ensures`
is the decoded Gray stream equal to the binary counter from that count. The coupling says the
count is what the register decodes to. The coupling alone fails at the recursive call (the
precondition error, related location: the coupling): from a state whose `p` is wrong, `Step`
flips the wrong bit and the decoded value is not `b + 1`. The missing conjunct is about `p` (W2).

## Worked combinations

The objects of Part W: `Car(v, c)` is a 2-bit counter `v: bv2` with a flip-flop `c` that caches
"bit 0 of `v` is set", that is, "the next increment carries". It does not add: it xors, with 3
(flip both bits) when `c` says there is a carry, and with 1 (flip bit 0) otherwise; `c` toggles.
`Wrap4(b)` is the plain counter `b, b + 1, …` modulo 4, and `Changes(s)` says every element differs
from the next.

**W1 · R1 + R2:** from reset, `Car`'s output changes every cycle: `Changes(Car(0, false))`. The
property holds from **every** state, even one whose `c` is wrong: `v` is xored with 1 or 3, never
0, so the head part is a bit-vector fact (R1) whatever `c` is. The helper over every state needs no
`requires`; its call is at the next state, and the reset lemma calls it once (R2).

| Experiment | Verifier |
|---|---|
| off W1 `W1_from(v ^ (if c then 3 else 1), !c);` | ✗ postcondition `ensures Changes(Car(v, c))` |
| off W1 `W1_from(0, false);` | ✗ postcondition `ensures Changes(Car(0, false))` |

`Hamming1` is W1 with `HW` for `(v, c)`, `Step(h)` for the next state and `OneBitSteps` for
`Changes`.

**W2 · R1 + R2 + R3:** from reset, `Car` is the plain counter: `Car(0, false) == Wrap4(0)`. From a
state whose `c` is wrong the equality is false (`Car(0, true)` jumps from 0 to 3), so the helper
over the pair `(v, c)` and `b` needs a simulation relation (R3): the coupling `v == b`, and the
cached flag is right, `c == (v & 1 == 1)`: here it is a copy of the register's own bit 0. Keeping
it is a bit-vector fact (R1): xor with 3 when bit 0 is set, or with 1 when it is clear, is `+ 1`,
and bit 0 of the next `v` is the opposite of bit 0 of `v`.

| Experiment | Verifier |
|---|---|
| off W2 `requires v == b && c == (v & 1 == 1)` | ✗ postcondition `ensures Car(v, c) == Wrap4(b)` |
| off W2 `W2_from(v ^ (if c then 3 else 1), !c, b + 1);` | ✗ postcondition `ensures Car(v, c) == Wrap4(b)` |
| probe `greatest lemma {:induction false} W2_weak(v: bv2, c: bool, b: bv2) requires v == b ensures Car(v, c) == Wrap4(b) { W2_weak(v ^ (if c then 3 else 1), !c, b + 1); }` | ✗ precondition `W2_weak(v ^ (if c then 3 else 1), !c, b + 1);` |
| off W2 `W2_from(0, false, 0);` | ✗ postcondition `ensures Car(0, false) == Wrap4(0)` |

`Equiv` has W2's shape: a pair of states, a relation made of a coupling and a flag conjunct, and
one call at the next states of both machines. What changes is what the flag tracks. The Gray
register's `p` plays `c`'s role (it is the flag `Step` reads to pick the bit), but it is **not** a
copy of the register's bit 0: a Gray code's bit 0 is not the count's bit 0 (trace the reset run
and compare). Finding the right conjunct is the exercise; SKELETON · Equiv step 2 says what it
must say, and HINTS H3 says how to write it. Once it is right, no `assert` is needed in the
helper. At the call, the precondition at `(Step(h), b + 1)` is a bit-level goal: `Step` and
`FromGray` unfold (neither is recursive), and the coupling and the phase in the context decide it
bit by bit (R1). The tail equation then matches the call's postcondition as it stands:
`GrayOut(h)` unfolds to `Cons(h.g, GrayOut(Step(h)))`, so the left side's tail is
`Map(FromGray, GrayOut(Step(h)))`, and `BinCount(b)`'s tail is `BinCount(b + 1)`.

## Traps

- **`{:induction false}` on your helpers.** Without it, Dafny's own coinduction proves
  `OneBitFrom` with an empty body, and `EquivFrom` too once its `requires` is right. Write the
  attribute and the call, so you see what is proved. The relation is the part Dafny does not find
  for you: a helper with the coupling only, or with no `requires`, fails with or without the
  attribute.
- **A greatest lemma about the reset state alone does not work** (R2's probe). `Hamming1` and
  `Equiv` are plain lemmas on purpose: the helper over every state (or every related pair) is the
  exercise.
- **A call at the same states fails.** `EquivFrom(h, b)` gives the statement again, not the tails'
  equality: the counter comes back to a state only after 8 cycles, and the verifier unfolds about
  two levels by itself.
- **Advance both machines.** `EquivFrom(Step(h), b)` fails with "a precondition for this call could
  not be proved", related location the coupling: `FromGray(Step(h).g)` is `b + 1`, not `b`.
- **The coupling alone is too weak.** The error is at the recursive call, not at the `ensures`:
  the step does not keep the relation. Add the phase conjunct, not a different call.
- **Mind the phase's polarity.** A phase that says the count is even when `p` is true gives two
  precondition errors: at `Equiv`'s call (related location: the phase, false at reset, where `p`
  is false and the count is 0) and at the recursive call (related location: the coupling, because
  the wrong phase makes `Step` flip the wrong bit).
- **`p` is not a copy of `g`'s bit 0.** Copying W2's flag literally (`p` says bit 0 of `g` is set)
  gives two "a precondition for this call could not be proved" errors at the recursive call, one
  with related location the coupling and one with related location the phase: the reset trace
  `000, 001, 011, …` has bit 0 set at `011`, where `p` is false again.
- **Parenthesize shifts.** Dafny's `^`, `&` and `|` bind tighter than `>>`, so `g ^ g >> 1` means
  `(g ^ g) >> 1`, which is 0; `assert g ^ g >> 1 == g ^ (g >> 1);` fails. The frozen `FromGray`
  has its parentheses; write yours the same way.
- **The errors point into the frozen code.** "This proposition could not be proved" at
  `OneBitSteps(s.tail)` or at `Cons(head: T, tail: Stream<T>)` is about your helper or your call;
  `Step`, `FromGray` and the predicate are not the problem.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a 3-bit value, xor, and, shift, wrapping add | `x: bv3`, `x ^ y`, `x & 1`, `x >> 1`, `x + 1` (mod 8) | R1 |
| prove a bit-level fact | nothing: it is decided bit by bit; add a `requires` if it is false for some `x` | R1 |
| a plain lemma about the reset state | one call `Helper(reset)` of a greatest lemma about every state | R2 |
| a property from every state | `greatest lemma {:induction false} H(h) ensures P(Out(h)) { H(Step(h)); }` | R2, W1 |
| two machines give the same stream | `greatest lemma {:induction false} S(h, b) requires R(h, b) ensures OutA(h) == OutB(b) { S(StepA(h), StepB(b)); }` | R3, W2 |
| the simulation relation `R(h, b)` | coupling (outputs agree) `&&` whatever the step needs to be right (a cached flag) | R3, W2 |
| relation too weak | "a precondition for this call could not be proved" at the recursive call | R3 |
| relation false at the start | the same error at the start lemma's call | R3 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
