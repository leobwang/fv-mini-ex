# M109 · Descriptor ring with free-running indices: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is the declaration marked **Rn** there
(R1's steps are a `requires` in `StackSpec` and the `const` line of `CellStack`; R2's are the two
lines of `CellStack.Inv`). Toggle its step and watch the same errors appear. Generic annotations
are in [`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** E102 (an interface as an `abstract module` with bodiless functions and an abstraction
function, an implementation that `refines` it, the same parameter names, no added `requires`) and
Dafny basics: datatypes, sequences, `s[k := v]`, the datatype update `d.(f := v)`, functions and
lemmas. **New here:** a constant left open in the interface and given its value in the
implementation; a data invariant `Inv` that you design, one conjunct per obligation; an
abstraction function that must be total because it cannot take a `requires`; building a sequence
with `seq(n, i => e)`; and slot indices `n % Cap` taken from counters that are never wrapped.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M109` checks that. To try a design of your
own, verify a scratch copy: `.toolchain/dafny/dafny verify --resource-limit 10000000 --cores 1 <file>`.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path, at a body in `Ring4` (+ related location: an `ensures` in `BoundedQueueSpec`) | that body breaks a contract it inherited. A second related location "this proposition could not be proved" points at the line of **your** `Inv` that fails for the result | fix the body; or, if the related location is an `Inv` line that should hold, look at the body that builds the result |
| a postcondition could not be proved on this return path, at a `{}` lemma of `Nic` (+ related location: its `ensures`) | your `Inv` or a body does not match the device's view of the fields | change `Inv` or the body that clause reads (`Init`, `Enq`, `Front`, `Deq`) |
| index out of range | a slot index is not known to be in `0 .. Cap - 1`. Inside a `seq` lambda, `i` may be any `int` (R4) | the slot-count line of `Inv` (R2) and a `% Cap` on the index (R5) |
| sequence size might be negative | the length `n` of a `seq(n, …)` is not known to be `>= 0` (R4) | the line `cons <= prod` of `Inv`, and the guard (R3) |
| value does not satisfy the subset constraints of 'nat' | `prod - cons` is stored in a `nat` (`Size`'s result) where it is not known to be `>= 0` | the line `cons <= prod` of `Inv` |
| function precondition could not be proved | a function is applied where its `requires` is not known: in an abstract module, often a fact about the open constant (R1) | add the fact as a `requires` of the lemma (as `FirstInFirstOut` does with `Cap >= 2`) |
| a refining function is not allowed to add preconditions | a resolution error: `requires Inv(q)` on `Abs` | remove it and guard the body instead (R3) |

---

## Part 1 · `Inv`

Statement: `Inv(q)` is the ring's invariant, the property every ring built from `Init()` by `Enq`
and `Deq` has. `BoundedQueueSpec` asks for it in every `requires` and every result's `ensures`, so
each body may assume it of its argument and must give it for its result. `Nic.RingIsFourSlots`
says what it must contain at least: `Cap` slots, and the two counters at most `Cap` apart, with
`cons` behind.

### A constant left open in the interface

**R1 · `const Depth: nat` in an abstract module, refined by `const Depth: nat := 3`** changes the
**context**. In the abstract module the constant has a type (`nat`) and nothing else, so a lemma
there that needs a bound on it states the bound as a `requires`, and that bound is all it knows. In
the refining module `Depth == 3` is known everywhere, and each inherited lemma is checked again
there with that value. Without the `:= 3`, `Depth` would be as unknown in `CellStack` as in
`StackSpec`. Placeholders: `StackSpec` (a stack of at most `Depth` ints, bottom first, with
`Empty`, `Push`, `Peek`) and `CellStack` (3 cells and a counter `top`).

| Experiment | Verifier |
|---|---|
| off R1 `requires Depth >= 2` | ✗ precondition `ensures Peek(Push(Push(Empty(), x), y)) == y` (twice, one per `Push`) |
| probe `assert Depth > 2;` | ✗ unknown |
| off R1 `const Depth: nat := 3` | ✗ postcondition `ensures Inv(Empty()) && Abs(Empty()) == []` · ✗ postcondition `ensures \|s.cells\| == 3` |
| probe `assert Depth == 3;` | ✓ known |

In the exercise `Cap` is `Depth`: `BoundedQueueSpec` knows nothing about it (so `FirstInFirstOut`
takes `requires Cap >= 2`), and in `Ring4` it is `4`. Writing `Cap` or `4` in your code makes no
difference to the verifier there.

### A data invariant, one conjunct per line

**R2 · `ghost predicate Inv(s: S) { && A && B }`, one conjunct per line,** changes the **goal
list** of every operation: each `ensures Inv(…)` asks for every conjunct of the result, and each
`requires Inv(…)` gives every conjunct to the body. A leading `&&` lets each conjunct sit on its own
line, so you can comment one out and see where it was used: the errors appear exactly at the
places that needed that fact. Placeholders: `CellStack.Inv` (`|s.cells| == Depth`,
`s.top <= Depth`).

| Experiment | Verifier |
|---|---|
| off R2 `&& \|s.cells\| == Depth` | ✗ index `seq(s.top, i requires 0 <= i < s.top => s.cells[i])` · ✗ index `Cells(s.cells[s.top := x], s.top + 1)` · ✗ index `s.cells[s.top - 1]` · ✗ postcondition `ensures \|s.cells\| == 3` |
| off R2 `&& s.top <= Depth` | ✗ index `seq(s.top, i requires 0 <= i < s.top => s.cells[i])` · ✗ index `s.cells[s.top - 1]` |

`Push` survives without `s.top <= Depth`: its `requires |Abs(s)| < Depth` already gives
`s.top < 3`. In the exercise the same happens to the line `prod <= cons + Cap`: `Enq`'s
`requires` says the ring is not full, so no body needs it, and only `Nic.RingIsFourSlots` fails
without it. Each of your three lines is needed by something; the SKELETON lists by what.

## Part 2 · `Abs`

Statement: `Abs(q)` is the queue the ring stands for: the values posted and not yet taken, oldest
first. The value posted as number `n` (counting from 0) is in slot `n % Cap`; `cons` values have
been taken and `prod` posted, so the queue is the values numbered `cons`, `cons + 1`, …,
`prod - 1`. Every `ensures` of `BoundedQueueSpec` is about `Abs`, so this is the design; the
bodies are then one line each.

### An abstraction function that cannot take a `requires`

**R3 · a total abstraction function, `if !Inv(s) then [] else …`,** changes the **goal list**.
`Abs` has no `requires` in the abstract module and a refining function cannot add one, so its body
is checked on **every** value of the type, including values that break `Inv`. The guard gives the
real definition the context `Inv(s)`; every other value gets an arbitrary answer, `[]`, that no
contract ever sees, because each operation requires `Inv`. Placeholders: `CellStack.Abs` (the
cells `0 .. top - 1`).

| Experiment | Verifier |
|---|---|
| off R3 `if !Inv(s) then [] else` | ✗ index `seq(s.top, i requires 0 <= i < s.top => s.cells[i])` |

In the exercise the same guard also keeps the length `prod - cons` from going negative: without
it Dafny reports "sequence size might be negative" as well as "index out of range".

### Building a sequence element by element

**R4 · `seq(n, i => e)`** changes the **context**: the result has length `n`, and its element `i`
is `e` at that `i`, for every `i` in `0 .. n - 1`; both facts are known with no proof
(`R4_span`'s two `ensures` hold with an empty body). Two things are checked when you write it.
The length must be known to be `>= 0`: `Span(lo, hi)` has length `hi - lo`, so it requires
`lo <= hi` (without that `requires` Dafny reports "sequence size might be negative" at the
`seq`), and every call needs that fact in its context, which is what `R4_span`'s step gives.
And the lambda body is checked on its own, for **every** `int i`, not only for `0 .. n - 1`:
the probe `Prefix` reads `c[i]` with `n <= |c|` known and still gets "index out of range",
because `i` could be `-1` or `n`. (`CellStack.Abs` bounds `i` with a lambda `requires`; the
exercise needs none, because its index is taken `% Cap`, R5.) Placeholders: `Span(lo, hi)`, the
integers `lo, lo + 1, …, hi - 1`, and `Prefix(c, n)`, the first `n` elements of `c`.

| Experiment | Verifier |
|---|---|
| off R4 `requires lo <= hi` | ✗ precondition `ensures \|Span(lo, hi)\| == hi - lo` · ✗ postcondition `ensures \|Span(lo, hi)\| == hi - lo` |
| probe `function Prefix(c: seq<int>, n: nat): seq<int> requires n <= \|c\| { seq(n, i => c[i]) }` | ✗ index `seq(n, i => c[i])` |
| probe `assert Span(2, 5)[1] == 3;` | ✓ known |
| probe `assert Span(2, 5) == [2, 3, 4];` | ✓ known |
| probe `assert Span(2, 5)[0] == 0;` | ✗ unknown |

Without the step only the first `ensures` fails: in the second, `0 <= k < hi - lo` already gives
`lo <= hi` to the call `Span(lo, hi)`. In the exercise the length is `prod - cons`, and the line
`cons <= prod` of `Inv` (behind the guard, R3) is what keeps it `>= 0`.

### A slot index from a free-running counter

**R5 · a slot index `(k + i) % 3`** changes the **goal**: an index modulo a literal is in `0 .. 2`
for **every** `int`, negative ones too (Dafny's `%` is Euclidean: `-1 % 3 == 2`), so a lambda that
indexes with it needs no `requires`, only the length of the sequence. The verifier also knows by
itself that two counters less than 3 apart land in different slots, so writing one slot leaves
the other: that is why the bodies below need no assert. Placeholders: `Rot3(c, k)`, `c` rotated
left by `k`, and counters `a < b < a + 3`.

| Experiment | Verifier |
|---|---|
| off R5 `requires \|c\| == 3` | ✗ index `seq(3, i => c[(k + i) % 3])` |
| probe `assert Rot3(c, -1)[0] == c[2];` | ✓ known |
| probe `assert a % 3 != b % 3;` | ✓ known |
| probe `assert c[b % 3 := 7][a % 3] == c[a % 3];` | ✓ known |
| probe `assert (a + 3) % 3 == a % 3;` | ✓ known |

The last probe is why the counters may run free: adding `Cap` to a counter does not move its slot,
so `prod` and `cons` never need to be wrapped, and `prod - cons` stays the true number of queued
values even when the ring is full.

## Part 3 · `Init`

Statement: an empty ring: `Cap` slots (their values do not matter) and both counters at `0`, where
`Nic.CountersRunFree` expects the device to start. `Inv(Init())` and `Abs(Init()) == []` are then
checked against this body. Nothing new to learn here.

## Part 4 · `Size`

Statement: the number of queued values, `|Abs(q)|`. With free-running counters it is
`prod - cons`, and `Inv` makes that a `nat`. A ring that wraps its counters into `0 .. Cap - 1`
cannot tell a full ring from an empty one (both have equal indices); `(prod - cons) % Cap` makes
the same mistake and reports a full ring as empty. Nothing new to learn here.

## Part 5 · `Enq`

Statement: post `x` into slot `prod % Cap` (a sequence update `s[k := v]`) and add one to `prod`;
`cons` stays. `Enq`'s `requires` says the ring is not full, so that slot holds no value still
queued. Nothing new to learn here: no assert is needed, because the verifier proves
`Abs(Enq(q, x)) == Abs(q) + [x]` element by element (sequence equality), and for each old element
`i` the slot `(cons + i) % Cap` differs from `prod % Cap` by R5's second probe, since
`0 < prod - (cons + i) < Cap`, while the last element reads the slot just written.

## Part 6 · `Front`

Statement: the oldest value was posted as number `cons`, so it is in slot `cons % Cap`. Nothing
new to learn here.

## Part 7 · `Deq`

Statement: add one to `cons` with a datatype update `q.(cons := …)`; `prod` and the slots stay.
The slot the value was in is free for the driver again once `cons` has moved past it. Nothing new
to learn here.

## Worked combination

**W1 · R1 + R2 + R3 + R5:** a flight recorder keeps the newest `Keep` readings. `RecorderSpec`
leaves `Keep` open (R1); `Abs(r)` is the readings held, oldest first, and `Record(r, x)` adds `x`
and keeps the newest `Keep`. `Recorder3` has `Keep = 3` cells and **one** free-running counter `w`,
the number of readings ever recorded: reading number `n` is in cell `n % 3`, and the readings
held are the last `Held(w) = min(w, 3)`, numbers `w - Held(w)` to `w - 1`. Its `Inv` is one fact,
the cell count (R2). `Abs` is guarded (R3) and built with `seq` and a `% Keep` index, with no
lambda `requires` (R5). `Record` writes cell `w % 3`: once the recorder is full, that cell holds
the oldest reading, which is the one to drop.

| Experiment | Verifier |
|---|---|
| off W1 `if !Inv(r) then [] else` | ✗ index `seq(Held(r.w), i => r.cells[(r.w - Held(r.w) + i) % Keep])` |
| probe `assert Abs(r)[0] == r.cells[r.w % 3];` | ✓ known |
| probe `assert Abs(r)[2] == r.cells[(r.w - 1) % 3];` | ✓ known |
| probe `assert Abs(r)[0] == r.cells[0];` | ✗ unknown |

The ring in the exercise is W1 with two counters: the oldest queued value has number `cons`
(where W1 has `w - Held(w)`), and the queue has `prod - cons` values (where W1 has `Held(w)`).
Because a ring never overwrites (Enq requires a free slot), `Abs` needs no `min`.

## Traps

- **The interface, `Cap := 4`, the datatype and `Nic` are frozen.** `Nic`'s three `{}` lemmas,
  and the inherited `FirstInFirstOut`, are the tests: when one fails, change the body or the `Inv`
  line its related location points to, not the lemma.
- **`Nic` pins the representation.** `BoundedQueueSpec` speaks only through `Abs`, so on its own it
  would accept a log that grows (`q.slots + [x]`), a ring that shifts its values down on every
  `Deq`, or counters wrapped into `0 .. 3`. `Nic` reads the fields and rules all three out: four
  slots, counters that only grow, and slot `n % Cap` for value number `n`.
- **No `requires` on `Abs`:** "a refining function is not allowed to add preconditions". Guard
  the body with `Inv` instead (R3).
- **The redeclared signatures are frozen**, with `BoundedQueueSpec`'s parameter names (`q`, `x`):
  write only the bodies. Helper functions or lemmas of your own may go between them.
- **Do not wrap the counters.** `(q.prod + 1) % Cap` breaks `cons <= prod`, and
  `(q.prod - q.cons) % Cap` reports a full ring as empty. The `% Cap` belongs in the slot
  index only.
- **`q.slots[q.cons + i]` without `% Cap`** is "index out of range": counters grow without bound,
  slot indices do not.
- **`Inv` is yours, but `Init` must satisfy it** (`ensures Inv(Init())`), so `Inv := false` fails,
  and every line of `Inv` must survive `Enq` and `Deq`. A conjunct that no body needs still has to
  hold: the SKELETON's checkpoints show which obligation each line serves.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a
  probe can pass only because an earlier probe was assumed.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a constant the interface leaves open | `const Cap: nat` in the abstract module | R1 |
| give it a value in the implementation | `const Cap: nat := 4` in the refining module | R1 |
| a bound on the open constant in an interface lemma | `requires Cap >= 2` | R1 |
| a data invariant you can probe line by line | `ghost predicate Inv(q: C) { && A && B && C }`, one conjunct per line | R2 |
| an abstraction function with no `requires` | `if !Inv(q) then [] else …` | R3 |
| a sequence built element by element | `seq(n, i => e)`; length `n`, element `i` is `e` | R4 |
| a length that is a difference of counters | known `>= 0` from the context: `cons <= prod` in `Inv`, behind the guard | R4, R3 |
| why `slots[cons + i]` fails in a `seq` lambda | the lambda body is checked for every `int i`; index `% Cap` instead | R4, R5 |
| a slot from a counter | `slots[n % Cap]`, with `\|slots\| == Cap` in `Inv`; no lambda `requires` | R5 |
| the values a ring holds, oldest first | `seq(count, i => cells[(oldest + i) % K])`, `oldest` the counter of the oldest value | R5, W1 |
| count of values with free-running counters | the difference of the counters, never `% Cap` | Part 4 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
