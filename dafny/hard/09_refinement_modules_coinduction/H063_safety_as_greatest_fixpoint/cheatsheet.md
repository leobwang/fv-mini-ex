# H063 · Safety is a greatest fixpoint: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there (R7 and W1 sit in
the guide's modules `ParitySpec` and `NatParity`). Toggle its step and watch the same errors
appear. Generic annotations are in [`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** M112 (a `greatest predicate` on a stream, a `greatest lemma` with `{:induction false}`
whose recursive call sits at the next state), E102 (an abstract module and a module that
`refines` it) and Dafny basics: lemmas, `requires`/`ensures`, sequences and slices, `forall`
statements, `var x :| P(x)`. If you skipped M112: a `greatest predicate` is defined by a body
that mentions itself, and it means the largest predicate satisfying that equation (see *Words*);
a `greatest lemma` proves a greatest predicate, and inside it a call to the lemma itself (a
**co-call**) needs no termination argument, because each co-call only has to supply the predicate
one level further on, which is all the unfolded goal asks for (R2). **New here:** a greatest predicate over a step **relation** (every
possible next state, not one tail), a co-call inside a `forall` statement, a lemma with a
**function-valued** parameter called with a lambda, induction along a finite run, using and
proving facts of the form "for every run", a generic lemma proved once in an abstract module and
called in a refining module, and naming the thread that moved.

**Words.** A **transition system** is a set of states with a step relation `Next(s, s')`: from
`s` the system may move to any `s'` with `Next(s, s')` (several, or none). A **run** is a finite
path `r[0], r[1], …` of such moves. A property **holds forever from `s`** when it holds at `s` and
at every state any run from `s` reaches. A **fixpoint** of the equation
`P(s) == Safe(s) && (P(t) for every t with Next(s, t))` is a predicate `P` that makes it true; the
**greatest fixpoint** is the largest one (it contains every other), and that is what
`greatest predicate SafeFrom` defines. Proving it is **coinduction**: show the head part, then
call the lemma at every next state. An **inductive invariant** is a predicate that holds
initially and is kept by every step; it is the usual way to prove a greatest-fixpoint safety
property. A **test-and-set** is an atomic instruction that reads a lock bit and sets it in one
step; a thread enters the critical section when it read `false`. The **type characteristic `(!new)`** in
`type S(!new)` promises that values of `S` contain no heap references (no objects that `new`
could allocate). A `forall` over states inside a greatest predicate needs it: with plain `type S`,
Dafny 4.11 rejects `SafeFrom` with "a forall expression involved in a greatest predicate
definition is not allowed to depend on the set of allocated references … (perhaps declare its type
as 'S(!new)')". The guide's `type C(!new)` only copies that shape: `ParitySpec` has no greatest predicate, and it verifies without the `(!new)` as well.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny H063` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related locations: `ensures SafeFrom(s)`, and "this proposition could not be proved" at `SafeFrom`'s body) | `SafeFrom(s)` was unfolded once; its `Safe(s)` part, or its "every next state" part, is not proved. When both fail, the same error appears twice (one per side of the `&&`) | the `Safe` fact (a requires, or `RunsHere`), and a `forall` statement with the co-call (R2) |
| possible violation of postcondition of forall statement | the `ensures` of a `forall` statement is not proved for an arbitrary bound variable: its body lacks the call or the assert that gives it | the co-call at the bound variable (R2), or the run-building asserts (R6) |
| a precondition for this call could not be proved (+ related location "refining module") | in `Spin3`, a `requires` of an inherited lemma (written in `SafetyGfp`) fails for `Spin3`'s own bodies | prove that requires first: a `forall` statement over `SpinStep` (Part 8), or `SpinSafe` (Part 9) |
| cannot establish the existence of LHS values that satisfy the such-that predicate | `var j :\| P(j);` but the verifier does not know `exists j :: P(j)` | a stronger `Inv` (Part 6), or a case where such a `j` exists |
| Encountered internal compilation exception: Object reference not set to an instance of an object | a Dafny 4.11 crash: a `var x :\| P(x);` in `SafetyGfp` whose `P` mentions `Next` or `Safe` | no `:\|` in the abstract module; use asserts and `forall` statements |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `InvSafeFrom`

Statement: in the abstract module, a predicate `Inv` that holds at `s`, implies `Safe`, and is kept
by every step gives `SafeFrom(s)`. `Inv` is a parameter of type `S -> bool`: a function value.

### A property of every reachable state

**R1 · `greatest predicate P(x) { Here(x) && forall y :: Step(x, y) ==> P(y) }`** changes the
**context** where `P(x)` is known and the **goal** where it must be proved. `P(x)` means "`Here`
holds at `x` and at every value reachable from `x`, forever": the greatest solution of the
equation. A known `P(x)` unfolds **one** level by itself: `Here(x)`, and `P(y)` at each `y` with
`Step(x, y)` (here `Above` at `x + 1` and `x + 3`), but not two hops on (`x + 4`). As a goal, even
at a number, `P` is an infinite claim that no finite unfolding closes: that takes a greatest lemma
(R2). Placeholders: the guide's `Hop(x, y)` (`y` is `x + 1` or `x + 3`) and `Above(x)` (`x` and
every value reachable by hops is `>= 0`).

| Experiment | Verifier |
|---|---|
| off R1 `requires Above(x)` | ✗ postcondition `ensures 0 <= x` |
| probe `assert Above(x + 3);` | ✓ known |
| probe `assert Above(x + 4);` | ✗ unknown |
| probe `assert Above(5);` | ✗ unknown |

In the exercise, `SafeFrom(s)` unfolds to `Safe(s)` and `SafeFrom(s')` for every `s'` with
`Next(s, s')`. In `SafetyGfp`, `Next` has no body, so the next states cannot be listed.

### A co-call at every next state

**R2 · `forall y | Step(x, y) ensures P(y) { L(y); }`** changes the **goal list** of a greatest
lemma. The goal `P(x)` unfolds to `Here(x)` and "`P(y)` for **every** `y` with `Step(x, y)`". When
the next values can be listed (`Hop` has two), one co-call per next value works (`R2_both`). When
they cannot (a step relation with no body, or with an `exists` inside), the `forall` statement
proves `P(y)` for an arbitrary next value `y`, with the co-call at that `y`. Inside a greatest
lemma the co-call gives `P(y)` one level shallower, which is what the unfolded goal needs (M112's
R2). The form without `ensures`, whose body is the one call, works too (`R2_short`). Placeholders:
`x: int` with `requires 0 <= x`.

| Experiment | Verifier |
|---|---|
| off R2 `R2_above(y);` | ✗ forall postcondition `forall y \| Hop(x, y) ensures Above(y) {` |
| probe `greatest lemma {:induction false} R2_one(x: int) requires 0 <= x ensures Above(x) { R2_one(x + 1); }` | ✗ postcondition `{ R2_one(x + 1); }` |
| probe `greatest lemma {:induction false} R2_both(x: int) requires 0 <= x ensures Above(x) { R2_both(x + 1); R2_both(x + 3); }` | ✓ known |
| probe `greatest lemma {:induction false} R2_short(x: int) requires 0 <= x ensures Above(x) { forall y \| Hop(x, y) { R2_short(y); } }` | ✓ known |

`R2_one` proves `Above` at `x + 1` only; the next value `x + 3` is left, and the error's related
location is `Above`'s body.

### A property as an argument

**R3 · a function-valued parameter `J: T -> bool`** changes the **goal list** of each call. A
lemma can take a property as an argument and state requires about `J(x)`. At the call site pass a
lambda, `k => Tri(k) >= 0`, or the name of a predicate (`R3_named`): every `J(t)` in the requires
and ensures becomes the lambda's body at `t`, so the requires are ordinary goals about `Tri`, and
the ensures gives `Tri(n) >= 0`. A wrong property fails at the requires it breaks (`R3_bad`:
`J(0)` is `Tri(0) >= 1`). Placeholders: `Tri(n) = 0 + 1 + … + n`, the induction principle
`Iter(J, n)`.

| Experiment | Verifier |
|---|---|
| off R3 `Iter(k => Tri(k) >= 0, n);` | ✗ postcondition `ensures Tri(n) >= 0` |
| probe `lemma {:induction false} R3_named(n: nat) ensures Tri(n) >= 0 { Iter(TriNonNeg, n); }` | ✓ known |
| probe `lemma {:induction false} R3_bad(n: nat) ensures Tri(n) >= 1 { Iter(k => Tri(k) >= 1, n); }` | ✗ precondition `requires J(0)` |

In the exercise the co-call passes the same function on, `InvSafeFrom(s', Inv)`: inside
`InvSafeFrom`, `Inv` is just a name for a value, and the three requires at `s'` follow from the
three at `s` (the third gives `Inv(s')`).

## Part 2 · `SafeFromRuns`

Statement: if `r` is a run and `SafeFrom(r[0])`, every state of `r` is `Safe`. This direction is an
ordinary induction on the run's length, not a coinduction: a run is finite.

### Induction along a run

**R4 · a recursive call at `xs[1..]`** changes the **context**. When `|xs| > 1`, the chain without
its first value is a chain by itself, and the hop `xs[0] -> xs[1]` is one instance of `Chain`'s
`forall`, so the call's requires hold and it gives the ensures for `xs[1..]`: indices
`1 .. |xs| - 1` of `xs`. No `decreases`: `xs[1..]` is smaller. `{:induction false}` keeps the call
necessary. Placeholders: `Chain(xs)` (at least one value, a hop between neighbours).

| Experiment | Verifier |
|---|---|
| off R4 `R4_chain(xs[1..]);` | ✗ postcondition `ensures forall i :: 0 <= i < \|xs\| ==> 0 <= xs[i]` |
| probe `assert Chain(xs[1..]);` | ✓ known |
| probe `assert Hop(xs[0], xs[1]);` | ✓ known |

In the exercise no assert is needed either: the call's requires `SafeFrom(r[1..][0])` is
`SafeFrom(r[1])`, which comes from the known `SafeFrom(r[0])` unfolded once (R1) at the next state
`r[1]`, and `IsRun(r)`'s `forall` at `i = 0` supplies `Next(r[0], r[1])`. `Safe(r[0])` is the other
half of that unfolding.

## Part 3 · `RunsHere` (milestone)

Statement: if every run from `s` is safe, `s` is safe. The work is choosing the run.

### Using a fact about every run

**R5 · `assert Chain([x]);`** changes the **context**. A known
`forall xs :: Chain(xs) && xs[0] == x ==> …` (here `EndsUp(x)`: every chain from `x` ends at a value
`>= 0`) is used only at a sequence the proof mentions. Asserting that the one-element sequence
`[x]` is a chain puts it in, and `EndsUp(x)` at `[x]` says its last value, `x`, is `>= 0`.
Placeholders: `EndsUp(x)`.

| Experiment | Verifier |
|---|---|
| off R5 `assert Chain([x]);` | ✗ postcondition `ensures 0 <= x` |

In the exercise the run of length one from `s` is `[s]`.

## Part 4 · `RunsNext` (milestone)

Statement: if every run from `s` is safe and `Next(s, s')`, every run from `s'` is safe.

### Building a longer run

**R6 · prepending, `[x] + xs`** changes the **context**: `[x] + xs` is a chain when `xs` is one and
`Hop(x, xs[0])`, and index `i + 1` of `[x] + xs` is index `i` of `xs`. To prove a `forall xs` fact
(`EndsUp(y)`), write a `forall` statement over the chains from `y`; in its body assert that `x` in
front of the chain is a chain from `x`, so the known `EndsUp(x)` applies to it. Its last value is
the chain's last value (the probe), so one assert is enough there. A statement about **every**
index of `[x] + xs` needs the index shift for every index at once (`R6_shift`'s step).
Placeholders: `x y: int`, `xs: seq<int>`.

| Experiment | Verifier |
|---|---|
| off R6 `assert Chain([x] + xs);` | ✗ forall postcondition `forall xs \| Chain(xs) && xs[0] == y ensures 0 <= xs[\|xs\| - 1] {` |
| probe `assert ([x] + xs)[\|xs\|] == xs[\|xs\| - 1];` | ✓ known |
| off R6 `assert forall i :: 0 <= i < \|xs\| ==> ([x] + xs)[i + 1] == xs[i];` | ✗ postcondition `ensures forall i :: 0 <= i < \|xs\| ==> 0 <= xs[i]` |

The exercise needs both kinds: `AllRunsSafe` speaks about every index of a run, so the body of the
`forall` statement asserts that `[s] + r` is a run and gives the shift for every index.

## Part 5 · `RunsSafeFrom`

Statement: the converse of Part 2. If every finite run from `s` is safe, `SafeFrom(s)`. So the
greatest fixpoint is exactly "every finite run is safe": an infinite claim is equivalent to all
its finite approximations.

### Worked combination

**W2 · R2 + R5 + R6:** the converse on the guide's hop counter. If every chain from `x` ends at a
value `>= 0`, then `Above(x)`. `Above(x)` unfolds to `0 <= x`, which `R5_single` gives, and `Above`
at every hop `y` (R2). The co-call at `y` needs `EndsUp(y)`, which `R6_prepend` gives.

| Experiment | Verifier |
|---|---|
| off W2 `R5_single(x);` | ✗ postcondition `ensures Above(x)` |
| off W2 `R6_prepend(x, y);` | ✗ precondition `requires EndsUp(x)` |
| off W2 `W2_converse(y);` | ✗ forall postcondition `forall y \| Hop(x, y) ensures Above(y) {` |

The exercise has W2's shape with `RunsHere` for `R5_single` and `RunsNext` for `R6_prepend`. With
an empty body there are two errors at the same place, one per side of the `&&` in `SafeFrom`'s
body.

## Part 6 · `Inv`

Statement: in `Spin3`, write an inductive invariant. It must hold at `Init`, imply `Safe`, and be
kept by every step (Part 7). Nothing new to learn here: the work is finding the missing fact.
`Safe` alone is not kept: as far as `Safe` knows, a thread in `Spin` may enter `Crit` while another
thread is there. The missing fact ties the lock bit to the program counters. Find it by walking
the three actions of a thread `i`:

- `Spin -> Crit` happens only when `s.lock` is false. What must "the lock is false" tell you about
  the other threads, so that `i` is alone in `Crit` afterwards?
- `Crit -> Idle` clears the lock. Is your fact still true in `s'`? `Safe(s)` says `i` was the only
  thread in `Crit`.
- `Idle -> Spin` changes neither the lock nor who is in `Crit`.

State the fact about the threads with indices: `0 <= i < |s.pc| && s.pc[i] == Crit`. How you
quantify decides what Part 7 costs. A `forall` over threads in `Inv` needs no witness. An `exists`
over threads in `Inv` needs a witness in `SpinStep` in every case where it must hold in `s'`: an
`exists` in a requires costs nothing, an `exists` in an ensures needs a witness (R8). Then check
`Init` by hand: `pc == [Idle, Idle, Idle]` and `!lock` must satisfy your `Inv`. Inv's SKELETON lists
what `Safe(s)` alone, and the stub `true`, give.

## Part 7 · `SpinStep` (milestone)

Statement: `Inv(s) && Next(s, s') ==> Inv(s')`, one step of one of the threads.

### Naming the thread that moved

**R8 · `var i: nat :| Clear(xs, ys, i);`** changes the **context**: a known `exists i :: …` gets a
name. Then `assert ys[i] < 0;` gives the goal `exists k :: … ys[k] < 0` (`SomeNeg`) its witness:
the verifier never invents a witness for an `exists` goal, it only tries terms the proof mentions.
Without the name there is no term to mention (`R8_no_name`). Placeholders: `Clear(xs, ys, i)` (`ys`
is `xs` with position `i` set to `-1`), `SomeNeg(ys)`.

| Experiment | Verifier |
|---|---|
| off R8 `assert ys[i] < 0;` | ✗ postcondition `ensures SomeNeg(ys)` |
| probe `lemma R8_no_name(xs: seq<int>, ys: seq<int>) requires exists i: nat :: Clear(xs, ys, i) ensures SomeNeg(ys) { }` | ✗ postcondition `ensures SomeNeg(ys) { }` |

In the exercise, `var i: nat :| Step(s, s', i);` names the thread; split on `s.pc[i]`. If your
`Inv` has an `exists` over threads, go through the cases where it must hold in `s'` and give each
one its witness, as `assert s'.pc[k] == …;` for the right thread `k`. A thread that just changed
is named already (`i`). A thread that did not move but must be mentioned is named from `Inv(s)`'s
own `exists`, with a second `var j :| …;`. A case where your `Inv` needs no `exists` in `s'` needs
no witness. `:|` is allowed here: `Spin3` is not refined further (see Traps). With a forall-only
`Inv` this lemma may need no body at all.

## Part 8 · `SpinSafe`

Statement: `Init(s) ==> SafeFrom(s)` for the spinlock. One call of the inherited `InvSafeFrom`.

### A generic lemma, inherited

**R7 · a generic lemma in an abstract module** changes the **context** of every module that
refines it. `ParitySpec`'s `Start`, `Tick` and `Even` have no bodies, so inside `ParitySpec`
nothing is known about them (first probe); `EvenForever` is proved there from its requires alone.
`NatParity` refines `ParitySpec`, gives the bodies and inherits `EvenForever`, already proved.
Calling it there turns its requires into goals about `NatParity`'s own bodies, true by themselves
here (`0` is even, `+ 2` keeps evenness: second probe), and gives the ensures. Without the call the
verifier cannot do the induction on `n` by itself. Placeholders: `ParitySpec` / `NatParity` with
`Start`, `Tick`, `Even`, and `Run(c, n)` (`n` ticks from `c`).

| Experiment | Verifier |
|---|---|
| probe `assert Even(Start());` | ✗ unknown |
| probe `assert Even(Tick(Start()));` | ✓ known |
| off R7 `EvenForever(Start(), n);` | ✗ postcondition `ensures Run(Start(), n) % 2 == 0` |

When a requires of an inherited lemma fails in the refining module, Dafny adds the related
location "refining module" (the `module Spin3 refines SafetyGfp` line): the requires is written in
the abstract module and checked with the refining module's bodies.

### Worked combination

**W1 · R3 + R7:** an inherited generic lemma with a function parameter, called from the refining
module with a lambda. `Keep(J, c, n)`: a property that holds at `c` and is kept by `Tick` holds
after `n` ticks. Here the property is `x >= 5` and the start is `5`.

| Experiment | Verifier |
|---|---|
| off W1 `Keep(x => x >= 5, 5, n);` | ✗ postcondition `ensures Run(5, n) >= 5` |

The exercise is W1 with `InvSafeFrom` for `Keep` and `x => Inv(x)` for the lambda (`Inv` itself, as
in `R3_named`, works too). Its third requires, `forall x, y :: Inv(x) && Next(x, y) ==> Inv(y)`, does
not hold by itself: prove it first with `forall x, y | Inv(x) && Next(x, y) ensures Inv(y) { … }`
around the call `SpinStep(x, y)`. The first two hold by themselves with an `Inv` whose first
conjunct is `Safe(s)` and whose other conjunct is true at `Init`'s values (`pc == [Idle, Idle,
Idle]`, `lock == false`): no thread is in `Crit` there.

## Part 9 · `SpinRuns`

Statement: every state of every run from `Init` is safe. Nothing new to learn here: `SpinSafe` at
`r[0]` gives the `SafeFrom(r[0])` that the inherited `SafeFromRuns` needs (R7 again). Without
`SpinSafe` first, the call fails with "a precondition for this call could not be proved" and the
related location "refining module".

## Traps

- **`{:induction false}` on the three generic lemmas.** It turns off Dafny's own induction and
  coinduction, the topic's rule for spec lemmas, so every recursive call is one you write. Here
  Dafny's own attempt would fail too: copies of `InvSafeFrom` and `RunsSafeFrom` without the
  attribute and with empty bodies, and of `SafeFromRuns` with `if |r| > 1 {}`, do not verify. A
  helper you add gets the attribute as well, so each call stays visible.
- **No `:|` in `SafetyGfp`.** A `var q :| Safe(q);` (any such-that whose predicate mentions `Next`
  or `Safe`) in a lemma of the abstract module crashes Dafny 4.11 once `Spin3` refines it:
  "Encountered internal compilation exception: Object reference not set to an instance of an
  object", with no line number. The generic proofs need none. In `Spin3`'s own lemmas `:|` is fine.
- **The co-call is at `s'`, inside the `forall` statement.** `InvSafeFrom(s, Inv)` there gives the
  statement about `s` again: "possible violation of postcondition of forall statement".
- **One call at one next state is not enough** (`R2_one`). In `SafetyGfp` the next states cannot even
  be named: the `forall` statement is the only way.
- **`Safe` is not an invariant.** `Inv := Safe(s)` fails in `SpinStep` (at its opening brace while
  the body is empty): add a fact that ties the lock bit to the threads (Part 6).
- **An `exists` in `Inv` needs witnesses in `SpinStep`.** Without one: "a postcondition could not
  be proved", related location the conjunct of `Inv`'s body that holds the `exists`. A forall-only
  `Inv` needs none (Part 6).
- **The frozen spec is inherited, not restated.** `Spin3` already has `SafeFrom`, `IsRun`,
  `AllRunsSafe` and the three generic lemmas, proved. Do not redeclare them; call them.
- **An assert above a step can pass because of the step.** In `R5_single`, an `assert 0 <= x;`
  written above `assert Chain([x]);` verifies: the term `[x]` is in the same lemma. To see what is
  known without a step, comment the step out.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| "Safe here and at every reachable state, forever" | `greatest predicate P(s) { Safe(s) && forall t :: Next(s, t) ==> P(t) }` | R1 |
| what a known `P(s)` gives | `Safe(s)`, and `P(t)` for each `t` with `Next(s, t)` (one level) | R1 |
| prove `P(s)` by coinduction over every next state | `forall t \| Next(s, t) ensures P(t) { L(t); }` in a `greatest lemma {:induction false}` | R2 |
| a property as an argument | `lemma L(J: S -> bool, …) requires J(s) …`; call `L(x => Inv(x), …)` or `L(Inv, …)` | R3 |
| induction along a finite run | `if \|r\| > 1 { L(r[1..]); }` in a `lemma {:induction false}` | R4 |
| use "every run from s" at one run | `assert IsRun([s]);` (or the run you need) | R5 |
| a run from s through s' | `[s] + r`; `assert forall i :: 0 <= i < \|r\| ==> ([s] + r)[i + 1] == r[i];` | R6 |
| prove "every run from s' …" | `forall r \| IsRun(r) && r[0] == s' ensures … { assert IsRun([s] + r); … }` | R6 |
| use a generic lemma in a refinement | call it in the refining module; its requires are checked with that module's bodies | R7 |
| name the thread that moved | `var i: nat :\| Step(s, s', i);`, then split on `s.pc[i]` | R8 |
| an `exists` goal | `assert` the fact at a witness | R8 |
| "Inv is kept by every step", for a requires | `forall x, y \| Inv(x) && Next(x, y) ensures Inv(y) { SpinStep(x, y); }` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
