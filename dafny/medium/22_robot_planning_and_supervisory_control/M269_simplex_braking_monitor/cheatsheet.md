# M269 · Simplex monitor: recoverable set by braking: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma or function **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: datatypes, functions and lemmas with `requires`/`ensures`, `if`,
sequences and slices, `forall` in specs, calling a lemma. **New here:** `decreases n` on a
function or lemma whose other argument is rebuilt, automatic induction and how it follows
`decreases`, generalising an induction statement (`n >= k`, not `n == k`), the `forall`
statement that proves an unbounded `forall`, asserting one instance of a known `forall`, an iff
proved one direction at a time, and induction on a sequence prefix with `{:induction false}`.

**The domain in one paragraph.** The simplex architecture (Sha, 2001) runs an untrusted,
high-performance controller (here: a learning agent that proposes accelerations) next to a simple
trusted safety controller (here: full braking). A monitor checks every proposal: it lets the
proposal through only if, after it, the safety controller could still keep the system safe
forever; otherwise it switches to the safety controller. The set of states from which that is
possible is the **recoverable set**. For a car driving toward a wall it is "braking from here
stops short of the wall", an infinite-horizon property (`BrakeSafe`, a `forall` over every tick
`n`), so it cannot be computed by simulating forever. The monitor needs a **finite test** (`Ok`)
that is exactly equivalent: that is the design step of the exercise. With it, the recoverable set
is an inductive invariant of the monitored closed loop, for every sequence of proposals, and the
car never passes the wall; the monitor interferes minimally, because it passes every proposal that
keeps the state recoverable. The model: integers only, discrete ticks, a 1-D car `Car(x, v)` with
speed `v >= 0`, accelerations in `-A .. A` with `A = 2`, a fixed wall. Not modelled: continuous
time, sensing error and delay, other vehicles, and the agent itself (its proposals are an arbitrary
sequence). `Run` is the topic's name for a plant fold over an input sequence; like the other
recursive definitions here it peels off the last element. `Car`, `Step`, `Iter`, `BrakeSafe`,
`Monitor` and `Run` are fixed here; no definition is word for word from an earlier problem.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M269` checks that. To try a step on the
exercise itself, work on a copy and run `tools/check-file <copy>`.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| cannot prove termination; try supplying a decreases clause | a recursive call is not smaller under the default measure (the parameters in order); a rebuilt datatype such as `Step(s, Brake())` is not smaller than `s` | `decreases n` on the parameter that really shrinks (R1) |
| a postcondition could not be proved on this return path (+ related location: the `ensures`, sometimes also a line in a predicate's body) | at that return, what the verifier knows does not imply that `ensures`. For a ghost predicate such as `BrakeSafe`, the second related location points into its body (`forall n: nat :: …`) | a missing lemma call, induction hypothesis (R2, R6), `forall` statement (R4) or instance (R5) |
| possible violation of postcondition of forall statement | the body of a `forall n ensures Q(n) { … }` does not prove `Q(n)` for the arbitrary `n` | the lemma call or instance assert that proves `Q(n)` (R5) |
| a precondition for this call could not be proved (+ related location: the `requires`) | a lemma is called where its `requires` is not known | the fact that supplies it, usually the induction hypothesis (W2) |
| assertion might not hold | the asserted fact is not known there (a probe that fails) | the step that would supply it |
| value does not satisfy the subset constraints of 'nat' | a value that may be negative is passed where a `nat` is expected (`StopDist(v - 2)` under `if v == 0 then 0 else …`, where `v` may be 1) | a branch that makes the value nonnegative where it is used: `if v <= 1 then v else v + StopDist(v - 2)` |
| result of operation might violate subset type constraint for 'nat' | an operation on a `nat` gives a negative value (`-A` with `const A: nat`) | declare the constant `int` |
| a call to a ghost predicate is allowed only in specification contexts (consider declaring the predicate without the 'ghost' keyword) | compiled code (`Ok`'s body) calls the ghost `BrakeSafe` | compute the answer with compiled functions; keep `BrakeSafe` for specs and lemmas |

---

## Part 1 · `Ok`

Statement: `Ok(s, wall)` is a compiled function (no `ghost`), so its body may call only compiled
functions: `Step`, `Brake`, `Iter` and your own helpers, not `BrakeSafe`. Nothing in its own
signature constrains it; `OkIff` (Part 2) says what it must be: exactly `BrakeSafe`. The idea:
braking never moves the car backwards, and once `v` is 0 it stays put, so the farthest point of
the braking run is where the car stops, and `Ok` asks whether that point is at most `wall`. The
stopping point is `s.x` plus the distance the car still covers while braking from `s.v`: a
recursive function of `v` that you write (one tick's move, then the same distance from the next
speed).

### A recursive function and its measure

**R1 · `decreases n`** on a recursive function changes the **goal list**: every recursive call
must make `n` smaller, and nothing else. Without it Dafny compares the parameters in order, the
datatype first. `Fan(o)` is a new oven, not a part of `o`, so the call `Fans(Fan(o), n - 1)` is
not smaller and termination fails. The exercise's `Iter` has `decreases n` in its spec for the
same reason. Your stopping-distance function needs no clause: its only parameter, the speed,
goes down. On literal arguments the verifier computes a recursive function to the end, which is
how to test it (the probe), as long as each recursive call's argument is plain arithmetic on the
parameter (`v - 2`). An `if` written inside the argument stops it after a few levels: with
`StopDist(if v < 2 then 0 else v - 2)` as the recursive call, `assert StopDist(4) == 6;` verifies
but `assert StopDist(5) == 9;` gives "assertion might not hold", although it is true. Put the case
split in the function's branches instead: `if v <= 1 then v else v + StopDist(v - 2)` computes
`StopDist(10) == 30`. Placeholders: `o: Oven`, `n: nat`.

| Experiment | Verifier |
|---|---|
| off R1 `decreases n` | ✗ termination `if n == 0 then o else Fans(Fan(o), n - 1)` |
| probe `assert Fans(Oven(5, 0), 3) == Oven(0, 3);` | ✓ known |

## Part 2 · `OkIff`

Statement: `Ok(s, wall) <==> BrakeSafe(s, wall)`. Two helper lemmas about your stopping distance
carry the content: an upper bound (braking never goes beyond the stopping point) and attainment
(after enough ticks the car is exactly there). Then each direction of the iff is one `if`.

### Induction that Dafny does for you

**R2 · automatic induction follows the lemma's `decreases`.** It changes the **context**: a lemma
with no attribute may assume its own `ensures` at every argument tuple that is smaller under its
`decreases`. With `decreases n` that is every oven at `n - 1`, including `Fan(o)`, which is what
`Fans(o, n)` unfolds to, so the empty body verifies. Without it the measure is the parameters in
order, `Fan(o)` is not smaller than `o`, and the hypothesis is missing: the error is a
postcondition, with no hint that the measure is the cause. Placeholders: `o: Oven`, `n: nat`.

| Experiment | Verifier |
|---|---|
| off R2 `decreases n` | ✗ postcondition `ensures Fans(o, n).heat <= o.heat` |

**R3 · generalising the statement (`requires n >= o.heat`)** changes the **context** of the
induction. The hypothesis is used at `Fan(o)` and `n - 1`, and its `requires` must hold there.
"`n >= heat`" survives one tick (heat drops by 2, `n` by 1); "`n == heat`" does not (`heat - 2` is
not `n - 1`). So the exact statement fails although it is true, and the general one verifies with
an empty body. In the exercise the speed drops by 2 per tick in the same way: state attainment
for every `n >= s.v`. Placeholders: `o: Oven`, `n: nat`.

| Experiment | Verifier |
|---|---|
| off R3 `requires n >= o.heat` | ✗ postcondition `ensures Fans(o, n).heat == 0` |
| probe `lemma R3_exact(o: Oven) ensures Fans(o, o.heat).heat == 0 decreases o.heat { }` | ✗ postcondition `ensures Fans(o, o.heat).heat == 0` |

Without the `requires` the lemma is false (an oven that starts hot is not cold after 0 ticks); the
probe is true but not provable by this induction.

### Proving and using a `forall` over all times

**R4 · `forall n: nat ensures Q(n) { L(n); }`** (a `forall` statement) changes the **context**: it
proves `Q(n)` for an arbitrary `n`, here by one lemma call at that `n`, and afterwards
`forall n: nat :: Q(n)` is known. That is how to prove a ghost predicate whose body is a `forall`
over all times (`StaysBelow`, `BrakeSafe`). A lemma call alone is about one `n` only.
Placeholders: `o: Oven`, a time `k: nat`, the lemma `R2_cooler`.

| Experiment | Verifier |
|---|---|
| off R4 `forall n: nat ensures Fans(o, n).heat <= o.heat { R2_cooler(o, n); }` | ✗ postcondition `ensures StaysBelow(o, o.heat)` |
| probe `assert Fans(o, k).heat <= o.heat;` | ✗ unknown |

The probe sits before the statement: not even the instance at one symbolic time `k` is known
there. (At a literal time such as 7 it would verify: the verifier computes `Fans` on literals.)

**R5 · asserting one instance of a known `forall`** changes the **context**. A `forall` fact in
the context (`StaysBelow(o, cap)`, or `BrakeSafe(s, wall)`) is used only at terms already in the
proof. The goal mentions `Fans(Fan(o), n)`; the fact needs `Fans(o, n + 1)`, which is the same
oven one tick shifted. Asserting that instance puts the term in the proof: the verifier
instantiates the fact at `n + 1`, unfolds `Fans` one step, and the `forall` statement's goal
follows. The same move gives a fact at one chosen time: `assert Fans(o, 0).heat <= cap;` (W1).
A lemma call whose `ensures` mentions the term (the attainment lemma at `n = s.v`) does it too.
Placeholders: `o: Oven`, `cap: int`.

| Experiment | Verifier |
|---|---|
| probe `assert Fans(Fan(o), n) == Fans(o, n + 1);` | ✓ known |
| off R5 `assert Fans(o, n + 1).heat <= cap;` | ✗ forall postcondition `forall n: nat ensures Fans(Fan(o), n).heat <= cap {` |

The probe verifies, and on its own it would also fix the step's error: it mentions the same term
`Fans(o, n + 1)`. Mentioning the term is what matters.

### Worked combination

**W1 · R2 + R4 + R5:** an iff between an infinite-horizon property and a finite test. For the oven
the heat is highest at the start (R2), so the finite test is `o.heat <= cap`. One `if` per
direction: test ⟹ property by a `forall` statement with one R2 call per `n` (R4); property ⟹
test by the instance at the time where the test is decided, `n = 0` (R5).

| Experiment | Verifier |
|---|---|
| off W1 `forall n: nat ensures Fans(o, n).heat <= cap { R2_cooler(o, n); }` | ✗ postcondition `ensures StaysBelow(o, cap) <==> o.heat <= cap` |
| probe `assert o.heat <= cap;` | ✗ unknown |
| off W1 `assert Fans(o, 0).heat <= cap;` | ✗ postcondition `ensures StaysBelow(o, cap) <==> o.heat <= cap` |

`OkIff` is W1 with the worst point moved: for the car it is not the start but the stopping point.
So the upper bound is about `s.x + StopDist(s.v)`, the `forall` statement calls it at each `n`,
and the instance comes from the attainment lemma at `n = s.v` (R3) instead of `n = 0`.

## Part 3 · `MonitorSafe`

Statement: from a recoverable state, the monitored step is recoverable, and the monitor passes the
proposal whenever the state after it is recoverable (minimal interference). `Monitor` tests `Ok`,
so the first move is the lemma call `OkIff(Step(s, a), wall)`: it turns that test into
`BrakeSafe(Step(s, a), wall)`, which settles minimal interference and the case where the proposal
passes. When the monitor brakes, `BrakeSafe(Step(s, Brake()), wall)` must come from
`BrakeSafe(s, wall)`: it is the same braking run one tick later, so it is R5's shift, a `forall`
statement (R4) whose body asserts the instance of `BrakeSafe(s, wall)` at `n + 1`. No new entry:
compare `R5_shift` in the guide.

## Part 4 · `NeverPasses`

Statement: for every sequence of proposals in `-A .. A`, the closed loop `Run` from a recoverable
start ends in a recoverable state, and so never past the wall. `Run` peels off the last proposal,
so the induction is on the prefix, and `{:induction false}` makes that call yours to write.

### Induction on a sequence prefix

**R6 · a recursive lemma call on the prefix, `L(ks[..|ks| - 1]);`,** changes the **context**: it
is the induction hypothesis for a fold that peels off the last element (`Log` in the guide, `Run`
in the exercise), so `L`'s `ensures` hold for the prefix, at the state before the last step.
`{:induction false}` turns Dafny's automatic induction off, so the call is not made for you.
Placeholders: `o: Oven`, `ks: seq<bool>`.

| Experiment | Verifier |
|---|---|
| off R6 `R6_cools(o, ks[..\|ks\| - 1]);` | ✗ postcondition `ensures Log(o, ks).heat <= o.heat` |

### Worked combination

**W2 · R6 + R5:** `StaysBelow` is kept along the whole log, for every `ks`. Induction on the prefix
(R6), then the one-step fact at the state `p` before the last slot: R5's lemma at `p` covers a fan
tick, and an idle slot leaves `p` as it is.

| Experiment | Verifier |
|---|---|
| off W2 `W2_logged(o, ks[..\|ks\| - 1], cap);` | ✗ precondition `R5_shift(p, cap);` |
| probe `assert StaysBelow(p, cap);` | ✓ known |
| off W2 `R5_shift(p, cap);` | ✗ postcondition `ensures StaysBelow(Log(o, ks), cap)` |

The probe sits between the two calls: the hypothesis is the invariant at the state before the last
slot, which is exactly what R5's lemma requires. `NeverPasses` is W2 with `MonitorSafe` (at the
state before the last proposal, with the last proposal) in place of R5's lemma, plus the second
`ensures`: `x <= wall` is the instance of `BrakeSafe` at `n = 0`, asserted after the `if` (R5, as
at the end of W1).

## Traps

- **`decreases n` on the helpers.** `Iter(s, n)` unfolds to `Iter(Step(s, Brake()), n - 1)`, and
  `Step(s, Brake())` is not smaller than `s`. A helper lemma about `Iter` with no `decreases` gets
  no useful automatic induction: "a postcondition could not be proved on this return path", with
  no word about the measure (R2). With an explicit recursive call instead, the same omission gives
  "cannot prove termination; try supplying a decreases clause" (R1).
- **State attainment for every `n >= s.v`.** `n == s.v` is true but its induction does not go
  through: the speed drops by 2 per tick and `n` by 1 (R3).
- **`Ok` must be compiled.** `BrakeSafe(s, wall)` as `Ok`'s body is rejected before verification:
  "a call to a ghost predicate is allowed only in specification contexts". `Ok` needs a finite
  test.
- **The one-tick test is not enough.** `s.x + s.v <= wall` says the next position is short of the
  wall, not that braking from there stops in time: `OkIff` then fails ("possible violation of
  postcondition of forall statement" in its first direction).
- **The `nat` subtraction needs a branch.** With the base case `v == 0` only,
  `StopDist(v - 2)` at `v = 1` passes `-1` as a `nat`: "value does not satisfy the subset
  constraints of 'nat'". Cover speeds 0 and 1 in the base case, `if v <= 1 then v else …`, so
  `v >= 2` where `v - 2` is used.
- **No `if` inside a recursive call's argument.** `StopDist(if v < 2 then 0 else v - 2)` verifies
  just as well, but the verifier then computes it on literals for only a few levels:
  `assert StopDist(5) == 9;` fails ("assertion might not hold") although it is true. A test that
  fails on a correct function sends you looking for a bug that is not there (R1).
- **Negating a `nat`.** The spec declares `const A: int := 2`. With `const A: nat := 2`, every
  `-A` gives "result of operation might violate subset type constraint for 'nat'" (six errors on
  the spec: `Brake`, the `requires` of `Step`, `Monitor`, `MonitorSafe`, `Run`, `NeverPasses`).
- **`NeverPasses` carries `{:induction false}`.** Dafny's automatic induction is off for it, so
  without your recursive call on the prefix the hypothesis is missing: "a precondition for this
  call could not be proved" at the `MonitorSafe` call. Your own helper lemmas keep automatic
  induction.
- **A `forall` fact is used only at terms in the proof.** `BrakeSafe(s, wall)` does not give
  `s.x <= wall` until the term `Iter(s, 0)` appears; `assert Iter(…, 0).x <= wall;` puts it there
  (R5).
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with
  what it knows. Look for the missing fact.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| recursion on a rebuilt datatype argument | `decreases n` on the parameter that shrinks | R1 |
| test a recursive function | `assert F(5) == 9;` on literals: the verifier computes it while each recursive argument is plain arithmetic (no `if` inside it) | R1 |
| an induction lemma with an empty body | no attribute, `decreases n`; the hypothesis is its `ensures` at every smaller `n` | R2 |
| an induction whose step changes two quantities at different rates | state it for `n >= k`, not `n == k` | R3 |
| prove `forall n: nat :: Q(n)` (a ghost predicate over all times) | `forall n: nat ensures Q(n) { L(n); }` | R4 |
| use a known `forall` at one term | `assert P(t);` (or call a lemma whose `ensures` mentions `t`) | R5 |
| the same run one tick later | `forall n: nat ensures P(Shift, n) { assert P(o, n + 1); }` | R5 |
| prove `A <==> B` | `if A { … }` and `if B { … }`, one direction each | W1 |
| induction on a fold that peels off the last element | `if \|s\| > 0 { L(s[..\|s\| - 1]); … }` under `{:induction false}` | R6 |
| an invariant kept along every input sequence | prefix induction, then the one-step lemma at the state before the last input | W2 |
| a finite test for an infinite-horizon property | find where the run is worst (here: where the car stops) and test that point | Part 1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
