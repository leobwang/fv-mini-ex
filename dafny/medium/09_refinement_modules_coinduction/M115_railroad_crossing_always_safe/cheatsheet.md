# M115 · Railroad crossing: safe forever: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** M112 (a `greatest predicate` on a stream, a `greatest lemma` that calls itself at the
next state, `{:induction false}`) and Dafny basics: datatypes, `match`, functions, lemmas,
`requires`/`ensures`. **New here:** a `greatest predicate` over the **state** of a machine (an
ordinary datatype, stepped by a function, with no stream in sight), an **inductive invariant** and
how to find one from a **counterexample to induction**, and the **coinduction principle**: an
invariant that holds at the start, is kept by every step and implies the property proves the
property forever.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M115` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path, in `InvStep` (+ related locations: `ensures Inv(Next(s))`, and "this proposition could not be proved" at one conjunct of `Inv`) | some state in `Inv` steps to a state where **that** conjunct fails: a counterexample to induction | a new conjunct about the states one cycle **before** the one named (R2) |
| the same, in `InvSafe` (+ related location inside `Safe`'s body) | `Inv` lets in an unsafe state | `Safe(s)` as a conjunct of `Inv` (R2) |
| the same, in `InvStart` (+ related location at a conjunct of `Inv`) | that conjunct excludes a switch-on state the theorem starts from | drop or weaken it: `Inv` must contain every start (R2) |
| a postcondition could not be proved on this return path, in a greatest lemma (+ related location "this proposition could not be proved" at `Always(Next(s))` in `Always`'s body) | `Always` was unfolded once; the `Safe` part is proved, the claim about the next state is not | the recursive call at `Next(s)` (R3) |
| the same, related location at `Safe(s)` in `Always`'s body | at some depth the current state is not known to be safe | `Inv` must imply `Safe` (R2) |
| a precondition for this call could not be proved (+ related locations: `requires Inv(s)` and a conjunct of `Inv`) | the state passed to `InvAlways` is not known to be in `Inv` | at the recursive call: `Inv` is not kept (fix `Inv`, as for `InvStep`); at the start: `Inv` misses a start state |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

`./check dafny M115` prints only the last 25 lines of Dafny's output. With two or more errors the
first one can be cut off (with `Inv := true` the output starts at a related location of the
`InvSafe` error). `./check -v dafny M115` prints everything; the editor's Problems panel lists every
error too.

---

## Part 1 · `Inv`

Statement: the controller's state is `S(d, gate)`. `d` counts the cycles until the train reaches
the road (`d = 0`: it is on the crossing). `gate` is `Open`, `Flashing` (warning lights on),
`Lowering` or `Closed`. `Next(s)` counts `d` down; while `1 <= d <= 3` the gate moves one phase
on (`Advance`); after the train has passed, the next one is `Far = 10` cycles away and the gate is
`Open`. `Safe(s)` says the gate is `Closed` whenever `d = 0`. Write `Inv`, a set of states that
the three frozen lemmas test: it contains every switch-on state `S(d, g)` with `3 <= d`
(`InvStart`), `Next` never leaves it (`InvStep`), and it lies inside `Safe` (`InvSafe`). Their
bodies are empty, so each must follow from `Inv`'s body by itself.

### A property of every state the run reaches

**R1 · `greatest predicate P(s) { Here(s) && P(Next(s)) }` over a state** changes the **context**
where `P(s)` is known and the **goal** where it must be proved. `P(s)` means "`Here` holds at `s` and
at every state the run `s, Next(s), Next(Next(s)), …` reaches". The run is never written down as a
stream: the predicate steps the state itself. Known `P(s)` unfolds two levels by itself: `Here(s)`,
`P(Next(s))`, `Here(Next(s))` and `P(Next(Next(s)))`, but not `P` three steps on. As a goal it is an
infinite claim. Even on a concrete state, and even on a state that steps to itself, a plain
`assert` or `lemma` cannot prove it: that takes a greatest lemma (R3). Placeholders: the guide's
two-register machine `Pair(x, y)` with `Step(p) = Pair(p.y, p.x + p.y)`, `Good(p)` (`x >= 0`) and
`Forever(p)` (`Good` at every state of the run).

| Experiment | Verifier |
|---|---|
| off R1 `requires Forever(p)` | ✗ postcondition `ensures Good(Step(p))` |
| probe `assert Good(p);` | ✓ known |
| probe `assert Forever(Step(p));` | ✓ known |
| probe `assert Forever(Step(Step(p)));` | ✓ known |
| probe `assert Forever(Step(Step(Step(p))));` | ✗ unknown |
| probe `assert Good(Pair(1, 1)) && Good(Step(Pair(1, 1)));` | ✓ known |
| probe `assert Forever(Pair(1, 1));` | ✗ unknown |
| probe `assert Forever(Pair(0, 0));` | ✗ unknown |

`Pair(0, 0)` steps to itself, so `Forever(Pair(0, 0))` is true, and still the `assert` fails, with
the related location at `Forever(Step(p))` in the predicate's body. In the exercise, `Always` is R1's
`P` with `Safe` for `Here` and `Next` for `Step`.

### One cycle instead of forever

**R2 · an inductive invariant** changes the **goal list**: one claim about infinitely many cycles
becomes three claims about one cycle each. `I` holds at the start, `I(p) ==> I(Step(p))`, and `I`
implies the property. The property itself is usually **not** inductive: some good state steps to a
bad one, a **counterexample to induction** (CTI). In the guide, `Pair(0, -1)` is `Good`, and its
successor `Pair(-1, -1)` is not (the probe). Strengthen the invariant with a conjunct that rules the
CTI out. Here that is "`y` is not negative either", because `y` is what `x` becomes. Then check the
step again: the new conjunct must be kept too (`y` becomes `x + y`, which the two conjuncts give).
Write the conjuncts one per line with a leading `&&`, so that one line can be commented out.
Placeholders: `Both(p)` (`x >= 0` and `y >= 0`), the frozen tests `R2_start`, `R2_kept`, `R2_good`.

| Experiment | Verifier |
|---|---|
| off R2 `&& p.y >= 0` | ✗ postcondition `ensures Both(Step(p))` · ✗ postcondition `&& p.x >= 0` |
| probe `assert Good(Pair(0, -1)) && !Good(Step(Pair(0, -1)));` | ✓ known |
| probe `lemma R2_good_alone(p: Pair) requires Good(p) ensures Good(Step(p)) {}` | ✗ postcondition `ensures Good(Step(p))` |

Without the `y` conjunct the error's related location is `&& p.x >= 0`: the conjunct that fails
**after** the step. The verifier never names the CTI state. You find it by asking which states one
step **before** break that conjunct: here `x` becomes `y`, so the states with `y < 0`.

In the exercise the same reading tells you what to add. With `Inv := Safe(s)`, `InvStep`'s related
location is `&& Safe(s)`: some state in `Inv` reaches `d = 0` without `Closed`. One step before
`d = 0` is `d = 1`, and from `d = 1` the gate moves one phase, so at `d = 1` the gate must already be
one phase from `Closed` (`Lowering`) or `Closed`. Ruling out only `Open` at `d = 1` is not enough:
`Flashing` at `d = 1` reaches the crossing as `Lowering`. Add that conjunct and the related location
moves to it: now `d = 2` states can break it. A third round at `d = 2` closes the loop, because from
`d = 3` the gate is never `Open` one cycle later, whatever it was. Do not add anything about
`d >= 3`: `InvStart` allows every gate phase there. A conjunct that pins the gate to what the run
from `S(Far, Open)` actually reaches (`Open` at `d >= 3`) is kept by `Next`, but fails `InvStart`.

No `assert` is needed in any of the three tests. Each one unfolds `Inv` and `Safe` (both are plain
predicates, not recursive) and `Next` and `Advance` (an `if` and a `match`), and the result is a
finite case split on `d` and the four gate phases, which the verifier does by itself.

## Part 2 · `InvAlways`

Statement: `requires Inv(s) ensures Always(s)`, a `{:induction false}` greatest lemma: every state in
`Inv` is safe forever.

### From an invariant to "forever"

**R3 · the coinduction principle, `greatest lemma {:induction false} L(s) requires I(s) ensures
P(s) { L(Next(s)); }`,** changes the **goal list**. As in M112, it proves `P` up to a hidden depth,
for every depth at once. The goal unfolds to `Here(s)`, which the `requires` gives, and `P(Next(s))`
one level shallower, which the recursive call at `Next(s)` gives. That call has its own goal: the
`requires` at `Next(s)`, which is the invariant's step obligation. So "`I` holds at the start, is
kept, and implies `Here`" proves `P` from every state where `I` holds, and the theorem about one
start state is a single call. No `decreases` is needed. Placeholders: the guide writes `I` inline
as `requires p.x >= 0 && p.y >= 0`; `R3_from_start` is the theorem at `Pair(0, 1)`.

| Experiment | Verifier |
|---|---|
| off R3 `requires p.x >= 0 && p.y >= 0` | ✗ postcondition `ensures Forever(p)` · ✗ postcondition `p.x >= 0` |
| off R3 `R3_forever(Step(p));` | ✗ postcondition `ensures Forever(p)` · ✗ postcondition `Good(p) && Forever(Step(p))` |
| probe `greatest lemma {:induction false} R3_same(p: Pair) requires p.x >= 0 && p.y >= 0 ensures Forever(p) { R3_same(p); }` | ✗ postcondition `Good(p) && Forever(Step(p))` |
| probe `greatest lemma R3_auto(p: Pair) requires p.x >= 0 && p.y >= 0 ensures Forever(p) { }` | ✓ known |
| off R3 `R3_forever(Pair(0, 1));` | ✗ postcondition `ensures Forever(Pair(0, 1))` |

Without the `requires`, the related location moves from the tail part to `p.x >= 0` in `Good`: the
lemma would claim `Forever` of every state, which is false. `R3_same` calls itself at the same
state: that gives `Forever(p)` again, not `Forever(Step(p))`. `R3_auto` has no `{:induction false}`
and an empty body, and verifies: Dafny tried the coinduction by itself. `InvAlways` carries the
attribute for that reason.

In the exercise the call's `requires`, `Inv(Next(s))`, is `InvStep`'s statement, and the `Safe(s)`
part of the goal is `InvSafe`'s. You need not call those lemmas: they verify with empty bodies, so
the verifier sees the same facts from `Inv`'s body by itself. Calling them (`InvSafe(s);
InvStep(s);` before the recursive call) also verifies.

## Part 3 · `CrossingSafe`

Statement: `requires 3 <= d ensures Always(S(d, g))`: switched on with the gate in any phase `g`
and the train at least 3 cycles away, the crossing is safe forever. Nothing new to learn here: one
call of `InvAlways` at the switch-on state, as `R3_from_start`. Its `requires` is `InvStart`'s fact.
`3` is tight: from `S(2, Open)` the gate is `Lowering`, not `Closed`, when the train arrives.

## Worked combination

**W1 · R1 + R2 + R3:** a 3-stage delay line. `Line(a, b, c)` holds three registers; each cycle the
values move one stage to the front and `c + 1` enters at the back: `Move(t) = Line(t.b, t.c,
t.c + 1)`. `FrontOk(t)`: the front register is never negative, at any cycle. `a >= 0` alone is not
inductive (`a` becomes `b`). Adding `b >= 0` is not inductive either (`b` becomes `c`). Each round
adds the condition one stage further back, and `c >= 0` closes it (`c + 1 >= 0`). `W1_forever` is
R3 with `LineInv` as its `requires`; its recursive call needs `LineInv(Move(t))`, so a missing
conjunct shows up at the call as well as in `W1_kept`.

| Experiment | Verifier |
|---|---|
| off W1 `&& t.b >= 0` | ✗ postcondition `ensures LineInv(Move(t))` · ✗ precondition `W1_forever(Move(t));` |
| off W1 `&& t.c >= 0` | ✗ postcondition `ensures LineInv(Move(t))` · ✗ precondition `W1_forever(Move(t));` |
| off W1 `W1_forever(Move(t));` | ✗ postcondition `ensures FrontOk(t)` |
| off W1 `W1_forever(Line(n, n, n));` | ✗ postcondition `ensures FrontOk(Line(n, n, n))` |

Without `b >= 0` both errors' related location is `&& t.a >= 0`; without `c >= 0` it is
`&& t.b >= 0`. Each time it names the conjunct that fails after the step, one stage in front of
the missing one. The exercise has the same shape, with the countdown `d` for the stages:
`Safe` at `d = 0`, then a conjunct at `d = 1`, then one at `d = 2`.

## Traps

- **`InvStep` fails at a conjunct, not at the missing one.** The related location is the conjunct
  that breaks **after** the step. Add the conjunct about the cycle before it; do not weaken the
  one named.
- **Only ruling out `Open` at `d = 1` is too weak.** The gate moves one phase per cycle, so at
  `d = 1` it must already be `Lowering` or `Closed`; `Flashing` reaches the crossing as `Lowering`.
- **`Inv` is not "the states the run reaches".** `InvStart` starts from every gate phase at
  `d >= 3`, so a conjunct that fixes the gate there fails `InvStart` (and the call in
  `CrossingSafe`), even though `Next` keeps it.
- **`Inv := false` or `Inv := Always(s)` does not get round the work.** `false` fails `InvStart`.
  `Always(S(d, g))` is not provable by an empty body, so `Always(s)` fails `InvStart` too.
- **A call at the same state fails.** `InvAlways(s)` gives `Always(s)` again, not `Always(Next(s))`.
- **`{:induction false}` on `InvAlways`, and on every greatest lemma you add (the RULE).** Without
  it, Dafny's own coinduction proves `InvAlways`'s statement with an empty body (R3's `R3_auto`
  probe), so a helper copy without the attribute would let `InvAlways` and `CrossingSafe` verify
  with no recursive call written. `./check` cannot see a missing attribute, so the rule is on the
  problem's GOAL; `greatest` itself cannot be banned, because the guide needs it. What `./check`
  does enforce is `BANNED: ORDINAL`. A plain `lemma Pre(k: ORDINAL, s: S)` with `requires Inv(s)`,
  the prefix predicate `Always#[k]` applied to `s` as its `ensures`, and an empty body verifies by
  Dafny's automatic induction on `k`; a `forall k: ORDINAL` statement whose body calls `Pre(k, s)`
  then gives `Always(s)`. The prefix predicate only takes an `ORDINAL` depth (a `nat` one is a type
  error), so the ban closes that route.
- **A plain lemma cannot prove `Always`.** `CrossingSafe` is a `lemma`, so it gets `Always` only from
  the greatest lemma; an `assert Always(S(d, g));` there fails even on a concrete state (R1).
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| "Here at every state the run from s reaches" | `greatest predicate P(s: S) { Here(s) && P(Next(s)) }` | R1 |
| what a known `P(s)` gives | `Here(s)`, `P(Next(s))`, `Here(Next(s))`, `P(Next(Next(s)))` | R1 |
| turn "forever" into one cycle | invariant `I`: holds at the start, `I(s) ==> I(Next(s))`, `I(s) ==> Here(s)` | R2 |
| an invariant you can toggle line by line | `ghost predicate I(s: S) { && A(s) && B(s) }`, one conjunct per line | R2 |
| `I(s) ==> I(Next(s))` fails at conjunct `B` | add a conjunct about the states one step before `B` breaks (the CTI) | R2, W1 |
| a counterexample to induction, checked | `assert Good(c) && !Good(Step(c));` on a concrete state `c` | R2 |
| `I` implies "forever" | `greatest lemma {:induction false} L(s: S) requires I(s) ensures P(s) { L(Next(s)); }` | R3 |
| the theorem at a start state | `lemma T() ensures P(s0) { L(s0); }` | R3 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
