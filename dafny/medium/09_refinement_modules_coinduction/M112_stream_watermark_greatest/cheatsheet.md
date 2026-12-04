# M112 · Watermarks are monotone: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** E104 (`Stream<T>`, `Nth`, a corecursive function driven by a state, a `greatest lemma`
that proves two streams equal, `{:induction false}`) and Dafny basics: functions, lemmas,
`requires`/`ensures`. **New here:** a `greatest predicate` (a property of every position of an
infinite stream), what the verifier knows from one and how it proves one, a `greatest lemma` whose
conclusion is a greatest predicate, and **generalizing the coinduction hypothesis**: proving a
helper with an extra fixed parameter when the lemma's own statement does not fit the tail.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails); a probe that is a whole declaration lists its errors instead |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny M112` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related locations: the `ensures` `P(F(x))`, and "this proposition could not be proved" at the recursive part `P(s.tail)` of the greatest predicate's body) | `P` was unfolded once; the head part is proved, the claim about the tail is not | call the lemma at the arguments the tail starts at (R2); if the lemma's statement does not fit the tail, generalize it (R3) |
| the same, with "this proposition could not be proved" at the head part (`x <= s.head`) of the predicate's body | at some depth the head condition fails: the facts carried from call to call are too weak | the helper's `requires` (R3) |
| a postcondition could not be proved on this return path (+ related location: the constructor `Cons(head: T, tail: Stream<T>)` in the `codatatype` declaration) | an equality of two streams: the heads are equal, the tails are not shown equal | the recursive call at the next state (W2, E104 R2) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `WatermarkMonotone`

Statement: the input `s` is a stream of event timestamps, one per clock cycle, possibly out of
order. `Watermark(w, s)` is the running max that starts from `w`: at cycle `n` it is the largest of
`w` and the timestamps of cycles `0..n`. Its state is the max so far: the head is
`m = Max(w, s.head)`, and the tail is `Watermark(m, s.tail)`. Prove that the watermark never goes
back: `Monotone(Watermark(w, s))`, where `Monotone(s)` says each value is `<=` the next one, at
every cycle.

### A property of every position

**R1 · `greatest predicate P(s) { Here(s) && P(s.tl) }`** changes the **context** where `P(s)` is
known and the **goal** where it must be proved. `P(s)` means "`Here` holds at every position,
forever". It is the greatest solution of its equation: a stream is in `P` unless some finite number
of unfoldings reaches a position where `Here` fails. A known `P(s)` unfolds about two levels by
itself: `Here(s)`, `P(s.tl)` and `Here(s.tl)`, but not `Here(s.tl.tl)`. As a goal, the verifier
unfolds `P` once and proves the `Here` part from the stream's definition, but the `P(s.tl)` part is
an infinite claim again. No finite unfolding closes it, so a plain lemma cannot prove it: that takes
a greatest lemma (R2). Placeholders: the guide's
`codatatype IStream<T> = SCons(hd: T, tl: IStream<T>)`, `Up(n) = n, n + 1, …`,
`Floor(x, s)` (every element `>= x`) and `Rising(s)` (every element `<` the next).

| Experiment | Verifier |
|---|---|
| off R1 `requires Floor(x, s)` | ✗ postcondition `ensures x <= s.tl.hd` |
| probe `assert x <= s.hd;` | ✓ known |
| probe `assert Floor(x, s.tl);` | ✓ known |
| probe `assert x <= s.tl.tl.hd;` | ✗ unknown |
| probe `assert Up(n).hd < Up(n).tl.hd;` | ✓ known |
| probe `assert Rising(Up(n));` | ✗ unknown |

The last probe fails with the related location "this proposition could not be proved" at
`Rising(s.tl)` in the predicate's body: the head part was proved, the tail part was not. In the
exercise, the stub's error points to `Monotone(s.tail)` for the same reason.

### Proving a greatest predicate

**R2 · `greatest lemma {:induction false} L(x) ensures P(F(x))`** changes the **goal list**. As
for the stream equality of E104, it proves `P` up to a hidden depth `_k`, for every `_k` at once.
The goal unfolds to `Here(F(x))`, which the verifier proves from `F`'s body, and `P(F(x).tl)` up to
depth `_k - 1`. A recursive call `L(y)` gives exactly that when `F(y)` is the tail, so call `L` at
the **next state**, the arguments the tail starts at. The tail of `Up(n)` is `Up(n + 1)`, so the
call is `R2_rising(n + 1)`. No `decreases` is needed. Placeholders: `n: int`.

| Experiment | Verifier |
|---|---|
| off R2 `R2_rising(n + 1);` | ✗ postcondition `ensures Rising(Up(n))` |
| probe `greatest lemma {:induction false} R2_same(n: int) ensures Rising(Up(n)) { R2_same(n); }` | ✗ postcondition `{ R2_same(n); }` |
| probe `greatest lemma R2_auto(n: int) ensures Rising(Up(n)) { }` | ✓ known |

`R2_same` calls itself at the same arguments: that gives `Rising(Up(n))` again, not `Rising` of the
tail. `R2_auto` has no `{:induction false}` and an empty body, and verifies: Dafny tried the
coinduction by itself. Every spec greatest lemma in this topic carries the attribute for that reason.

In the exercise, `Watermark(w, s)`'s head part `Max(w, s.head) <= Max(Max(w, s.head), s.tail.head)`
holds by itself (`Max` is not recursive, so its body unfolds wherever it appears). The tail is
`Watermark(m, s.tail)`: that is the next state.

### Worked combination

**W1 · R1 + R2:** a running total of a signal whose values are all `>= 1` is rising:
`requires Floor(1, s) ensures Rising(Run(t, s))`. `Run(t, s)` is
`SCons(t + s.hd, Run(t + s.hd, s.tl))`: its state is the total so far, so the call is at the next
state `(t + s.hd, s.tl)` (R2). The head part `t + s.hd < (t + s.hd) + s.tl.hd` needs
`1 <= s.tl.hd`, two levels into the known `Floor(1, s)`, and the call's `requires Floor(1, s.tl)`
is one level in: unfolding the known predicate gives both (R1). Placeholders: `t: int`,
`s: IStream<int>`, and `Run(t, s)`.

| Experiment | Verifier |
|---|---|
| off W1 `requires Floor(1, s)` | ✗ postcondition `ensures Rising(Run(t, s))` |
| off W1 `W1_run_rising(t + s.hd, s.tl);` | ✗ postcondition `ensures Rising(Run(t, s))` |

Without the `requires`, the related location is the head part `s.hd < s.tl.hd` of `Rising`'s body:
nothing says the input is positive. Without the call, it is the tail part `Rising(s.tl)`. The
exercise's lemmas have no `requires` on the input: `Max` needs none.

## Part 2 · `WatermarkDominates`

Statement: the watermark is never below the event it has just read: `Dominates(Watermark(w, s), s)`,
where `Dominates(a, b)` says `a`'s value is `>= b`'s at every cycle. `Dominates` is a greatest
predicate about **two** streams; unfolding it once leaves `Dominates` of the two tails, here
`Watermark(m, s.tail)` and `s.tail`. One call makes its two streams exactly those tails. Nothing new
to learn here: R1 and R2 with a pair of streams.

## Part 3 · `WatermarkAboveStart`

Statement: the watermark never drops below its start value: `AllGe(w, Watermark(w, s))`, where
`AllGe(x, s)` says every value of `s` is `>= x`.

### When the statement does not fit the tail

**R3 · generalizing the coinduction hypothesis** changes the **context** that the recursive call
gives. `Floor(n, Up(n))`: unfold once, and the tail goal is `Floor(n, Up(n + 1))`. The lemma's own
statement at the next state `n + 1` is `Floor(n + 1, Up(n + 1))`. The bound moved with the state,
so that is a different claim, and no call of the lemma gives the tail goal (the probe). Prove a more
general **helper** instead. In it the bound `x` is a separate parameter that stays fixed while the
state `n` moves, and a `requires x <= n` relates the two. That `requires` still holds at the next
state, so the helper can call itself there, and it gives the head part `x <= n` at every depth. The
original lemma is the helper at `x = n`. Placeholders: `x n: int`.

| Experiment | Verifier |
|---|---|
| off R3 `requires x <= n` | ✗ postcondition `ensures Floor(x, Up(n))` |
| off R3 `R3_floor_from(x, n + 1);` | ✗ postcondition `ensures Floor(x, Up(n))` |
| off R3 `R3_floor_from(n, n);` | ✗ postcondition `ensures Floor(n, Up(n))` |
| probe `greatest lemma {:induction false} R3_naive(n: int) ensures Floor(n, Up(n)) { R3_naive(n + 1); }` | ✗ postcondition `{ R3_naive(n + 1); }` |

Without the `requires`, the related location moves from the tail part to the head part `x <= s.hd`
of `Floor`'s body: the helper would claim `Floor(x, Up(n))` for any `x`, which is false.

In the exercise, the state is the watermark `w` and the next state is `Max(w, s.head)`; the
helper's `requires` must still hold there, and the bound it keeps fixed is the `w` of the original
statement.

## Part 4 · `WatermarkIdempotent`

Statement: running a watermark over a watermark changes nothing:
`Watermark(w, Watermark(w, s)) == Watermark(w, s)`. This is an equality of two streams, proved as in
E104's R2.

### Worked combination

**W2 · E104's stream equality, with a state that depends on the input:** adding `k` to every output
of a running total is the running total started `k` higher,
`Shift(k, Run(t, s)) == Run(t + k, s)`. Both tails are the statement at the next state: the total
`t + s.hd` and the input `s.tl`. The heads are `(t + s.hd) + k` and `(t + k) + s.hd`; the verifier
sees that arithmetic by itself, also inside the arguments of the two tails' `Run` calls.
Placeholders: `k t: int`, `s: IStream<int>`, and `Shift(k, s)`, which adds `k` to every element.

| Experiment | Verifier |
|---|---|
| off W2 `W2_shift_run(k, t + s.hd, s.tl);` | ✗ postcondition `ensures Shift(k, Run(t, s)) == Run(t + k, s)` |
| probe `greatest lemma {:induction false} W2_same(k: int, t: int, s: IStream<int>) ensures Shift(k, Run(t, s)) == Run(t + k, s) { W2_same(k, t, s); }` | ✗ postcondition `{ W2_same(k, t, s); }` |

In the exercise, the left side's tail is `Watermark(Max(w, m), Watermark(m, s.tail))` with
`m = Max(w, s.head)`, and the right side's is `Watermark(m, s.tail)`. No `assert` is needed for
`Max(w, m) == m`: `Max` unfolds at the term `Max(w, Max(w, s.head))`, which the left side's tail
contains, and both of its `if` cases give `m`. So the call at `(m, s.tail)` matches both tails.

## Traps

- **`{:induction false}` on every spec lemma.** Without it, Dafny's own coinduction proves
  `WatermarkMonotone`, `WatermarkDominates` and `WatermarkIdempotent` with empty bodies (R2's
  `R2_auto` probe); it fails only on `WatermarkAboveStart`, the one that needs a generalization. With
  the attribute, each recursive call is yours.
- **Every greatest lemma you add carries `{:induction false}` too.** This is a rule of the card,
  and `./check` cannot see a missing attribute. Without it, Dafny's own coinduction proves any helper
  whose statement fits its tails, with an empty body: a copy
  `greatest lemma MonoAuto(w: int, s: Stream<int>) ensures Monotone(Watermark(w, s)) { }` of each
  statement, and also your generalized helper (R3). Each spec lemma then verifies by one
  call of a helper, and you have written no recursive call at all. That passes `./check` and teaches
  nothing.
- **A call at the same arguments fails.** `WatermarkMonotone(w, s)` gives the statement about the
  same stream, not its tail, and the watermark never comes back to an earlier state the way E104's
  toggle does. `WatermarkMonotone(w, s.tail)` fails too: the tail's state is `Max(w, s.head)`,
  not `w`.
- **The bound must not move with the state** (R3). `WatermarkAboveStart(Max(w, s.head), s.tail)`
  gives `AllGe(Max(w, s.head), …)`, but the tail needs `AllGe(w, …)`: the same postcondition error,
  at `AllGe(x, s.tail)`. No call of the spec lemma fixes this; write the helper.
- **The helper needs its `requires`.** Without `requires x <= w` the helper claims `AllGe(x, …)` for
  every `x`; the error then points to the head part `x <= s.head` of `AllGe`'s body.
- **The errors point into the predicate's body.** "This proposition could not be proved" at
  `Monotone(s.tail)` means the tail part, at `x <= s.head` the head part. The frozen predicates and
  `Watermark` are not the problem: add or fix the call.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| "P at every position of a stream" | `greatest predicate P(s: Stream<int>) { Here(s) && P(s.tail) }` | R1 |
| what a known `P(s)` gives | `Here(s)`, `P(s.tail)`, `Here(s.tail)` (about two levels) | R1 |
| prove `P(F(x))` for a stream function `F` | `greatest lemma {:induction false} L(x) ensures P(F(x)) { L(next state); }` | R2 |
| the recursive call | at the arguments the tail `F(x).tail` starts at, no `decreases` | R2 |
| a predicate on two streams | one call whose arguments give both tails | R2 |
| the statement does not fit the tail | helper `L'(x, state) requires Rel(x, state) ensures P(x, F(state)) { L'(x, next state); }`, then `L'(x, x)` | R3 |
| a known greatest predicate in a `requires` | the call at the tail gets it by unfolding (R1) | W1 |
| prove two streams equal | `greatest lemma {:induction false} L(x) ensures s(x) == t(x) { L(next state); }` | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
