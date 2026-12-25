# H066 · Lifting step refinement to infinite traces: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** (or the module
named in the entry) there. Toggle its step and watch the same errors appear. Generic annotations
are in [`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** E101 and M111 (an `abstract module` with an abstract `type`, bodiless functions and
lemmas, a module that `refines` it and redeclares them with the same parameter names and a body),
M112 (`codatatype Stream<T>`, a `greatest predicate`, a `greatest lemma` that calls itself at the
next state, `{:induction false}`), M113 (induction on a cycle index `n` into a stream, a `forall`
statement), M115 (an inductive invariant as the `requires` of a greatest lemma), M041
(`var x :| P(x);`), and Dafny basics: datatypes, sequences, lemmas. **New here:** a **generic
theorem**, a lemma with a body in an abstract module, proved only by calling the module's bodiless
lemmas, so that every refinement gets it; **coinduction over an input stream** whose `requires`
must hold again at the tail, which is why the theorem about runs from a start state is proved
through a lemma about runs from any state that satisfies the invariant; and a recursive function
applied to a **literal**, which the verifier evaluates all the way.

**Words.** A **run** (or **trace**) is a `Stream<L>` of states, one per clock cycle: `Nth(t, n)` is
the state at cycle `n`. A **refinement** links a low-level system to a high-level spec through
an **abstraction function** `Abs` (what a low state means) and an **invariant** `Inv` (a property
of every reachable low state). A **stutter** is a low step that the spec does not see:
`Abs(s') == Abs(s)`. **Lifting** is the theorem that the step-by-step obligations (`InitRefines`,
`StepRefines`) give the same property for whole infinite runs: `MapAbs(t)`, the run seen through
`Abs`, is a run of the spec (`HTrace`), with stutters.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny H066` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related locations: the `ensures` `HTrace(MapAbs(t))`, and "this proposition could not be proved" at the `\|\|` of `HTrace`'s body) | the greatest predicate was unfolded once, and its **head part** (a high step or a stutter between cycles 0 and 1) is not known | the step obligation at the first two states (`StepRefines`), as `FlipOk` in W1 |
| the same, with "this proposition could not be proved" at `HTrace(t.tail)` | the **tail part** is not known | the recursive call at `t.tail` (R2) |
| a precondition for this call could not be proved (at a recursive call of a greatest lemma; related location: its `requires`) | the `requires` is not known at the tail | make the `requires` an invariant and re-establish it there (R2, W1) |
| a postcondition could not be proved on this return path, at the `{` of a refining module's lemma (related location: the abstract module's `ensures`) | the redeclared lemma's body does not prove the inherited contract for these states | a step in the body, or a stronger `Inv` (R1) |
| … (related location: "refining module" at `module PerCpuCounter refines Refinement`) | the failing fact comes from a declaration inherited from the abstract module | look at that declaration's contract in `Refinement` |
| a postcondition could not be proved … (related location: "this proposition could not be proved" at `h == 0` in `HInit`'s body) | `Sum(s.slot) == 0` is not known: `Sum` on a variable unfolds only about two levels | an assert on the literal (R3) |
| Warning: This ensures clause is part of a bodyless method (related location: "refining module" at `module CounterItself refines Refinement`) | a lemma with no body was added to `Refinement`; `CounterItself` inherits it without a proof (warnings fail the check) | prove the fact inside `Refinement`'s lemma from `InitRefines` and `StepRefines` (R1) |
| possible violation of postcondition of forall statement | the `forall` statement's body does not prove its `ensures` at `n` | the lemma call at `n` in its body (W2) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `Lift` (milestone) and `Behaviour`

Statement: in `Refinement`, prove `Behaviour`: a low run `t` that starts in a start state
(`LInit(t.head)`) and takes an `LNext` step at every cycle (`LTrace(t)`) maps to a high run that
starts in a high start state (`HInit(MapAbs(t).head)`) and takes an `HNext` step or a stutter at
every cycle (`HTrace(MapAbs(t))`). Nothing about `L`, `H` or the steps is known in `Refinement`:
only the two obligations. The milestone `Lift` is the coinduction, from any state that satisfies
`Inv`; `Behaviour` is `Lift` at a start state. The frozen module `CounterItself` (the spec
counter refining itself) is a second refinement: it holds `Behaviour` to that, since a lemma
added to `Refinement` without a body would have no proof there.

### A generic theorem in an abstract module

**R1 · a lemma with a body in an abstract module, proved by its bodiless lemmas** changes the
**goal list**. It is proved once, from the contracts alone, and every module that refines the
abstract one has it as a proved fact. Each call adds the callee's `ensures` to the **context** and
its `requires` to the goals, so the order matters: `TickFlips(Tick(p))` needs `Inv(Tick(p))`,
which only `TickFlips(p)` gives. The refinement (`NatParity`) redeclares the bodiless lemma with a
body (here empty), and that body is checked against the inherited contract; `NatParity`'s `Inv`
is what makes it hold. An error in the generic body is reported once, at the abstract module's
text, even when a module refines it (measured here). Placeholders: `ParitySpec` with
`type P`, `Inv`, `Even`, `Tick`, the bodiless `TickFlips` and the generic `TwoTicks`; `NatParity`
refines it with `P = nat`.

| Experiment | Verifier |
|---|---|
| probe `assert Even(Tick(p)) == !Even(p);` | ✗ unknown |
| off R1 `TickFlips(p);` | ✗ postcondition `ensures Even(Tick(Tick(p))) == Even(p)` · ✗ precondition `TickFlips(Tick(p));` |
| off R1 `TickFlips(Tick(p));` | ✗ postcondition `ensures Even(Tick(Tick(p))) == Even(p)` |
| off R1 `&& p < 2` | ✗ postcondition `ensures Inv(Tick(p)) && Even(Tick(p)) == !Even(p)` |

The probe sits before the calls: in an abstract module a bodiless function such as `Tick` has no
body to unfold, so every fact about it comes from a lemma call. The last row is in `NatParity`:
with `Inv` true, the state `p = 2` steps to `0`, and both are even, so the inherited `ensures`
fails at the refinement's `TickFlips` (its `{ }`). In the exercise, `Lift` and `Behaviour` are
`TwoTicks`, and `InitRefines`, `StepRefines` are `TickFlips`.

### Coinduction over an input stream

**R2 · a greatest lemma over an input stream, with an invariant in its `requires`,** changes the
**goal list** of the recursive call: the call at `t.tl` must prove the lemma's `requires` there. A
greatest predicate about the input (`Steps2(t)`, "each element is the one before plus 2") unfolds
by itself to its own tail and to the step between the first two elements (the two `✓` probes). A
fact about the current element must be re-established at the next one. A **start condition**
(`t.hd == 0`) holds at position 0 only, so a lemma with that `requires` cannot call itself (the
`R2_from_zero` probe). An **invariant** (`t.hd % 2 == 0`) holds again at `t.tl`, here from the step.
So the lemma is proved with the invariant, and the start-condition version (`R2_zero`, a plain
lemma) is one call of it. Placeholders: `IStream<T> = SCons(hd, tl)`, `Steps2`, and
`AllEven(t)`, "every element is even".

| Experiment | Verifier |
|---|---|
| off R2 `requires t.hd % 2 == 0` | ✗ postcondition `ensures AllEven(t)` |
| probe `assert t.tl.hd % 2 == 0;` | ✓ known |
| probe `assert Steps2(t.tl);` | ✓ known |
| off R2 `R2_even(t.tl);` | ✗ postcondition `ensures AllEven(t)` |
| probe `greatest lemma {:induction false} R2_from_zero(t: IStream<int>) requires t.hd == 0 && Steps2(t) ensures AllEven(t) { R2_from_zero(t.tl); }` | ✗ precondition `R2_from_zero(t.tl);` |
| off R2 `R2_even(t);` | ✗ postcondition `ensures AllEven(t)` |

Where the first two rows point: without the `requires`, "this proposition could not be proved" is
at the head part `t.hd % 2 == 0` of `AllEven`'s body; without the call, at the tail part
`AllEven(t.tl)`. In the exercise, `LTrace(t)` is `Steps2(t)` and `Inv(t.head)` is the invariant;
`LInit` is the start condition, true at cycle 0 only.

### Worked combination

**W1 · R1 + R2:** a generic theorem about runs, in an abstract module. `SwitchSpec` has states
`S`, an invariant `Ok`, an output `On`, a step relation `Flip`, and the bodiless obligation
`FlipOk` (a step keeps `Ok` and turns the output over). `Flips(t)` says every two neighbouring
states of `t` are a `Flip`; `Lights(t)` is the output at every position; `Blinks(b)` says the
output alternates forever. In `W1_blinks`, `Flip(t.hd, t.tl.hd)` and `Lights(t).tl.hd` are known
by unfolding (the probes), but `On(t.tl.hd) == !On(t.hd)` and `Ok(t.tl.hd)` come only from the
obligation: call `FlipOk` at the first two states (R1), then the lemma at `t.tl` (R2).
`BoolSwitch` refines it.

| Experiment | Verifier |
|---|---|
| probe `assert Lights(t).tl.hd == On(t.tl.hd);` | ✓ known |
| probe `assert Flip(t.hd, t.tl.hd);` | ✓ known |
| off W1 `FlipOk(t.hd, t.tl.hd);` | ✗ postcondition `ensures Blinks(Lights(t))` · ✗ precondition `W1_blinks(t.tl);` |
| off W1 `W1_blinks(t.tl);` | ✗ postcondition `ensures Blinks(Lights(t))` |

`Lift` is `W1_blinks` with `StepRefines` for `FlipOk`, `Inv` for `Ok`, `LTrace` for `Flips`,
`MapAbs` for `Lights` and `HTrace` for `Blinks`. Its head part has a disjunction (a high step **or**
a stutter), and `StepRefines`' `ensures` has exactly that disjunction at `Abs(t.head)` and
`Abs(t.tail.head)`, which `MapAbs` unfolds to. No assert is needed: `HTrace`'s head part at
`MapAbs(t)` mentions `MapAbs(t).head` and `MapAbs(t).tail.head`, the two unfoldings of `MapAbs`
make them `Abs(t.head)` and `Abs(t.tail.head)`, and those are the terms of the call's `ensures`.
Without the `StepRefines` call, `Lift` gives the same two errors as W1 without `FlipOk`: the
head part, and the recursive call's `requires` `Inv(t.tail.head)`. `Behaviour` then needs `InitRefines(t.head)`
(for `HInit` and for `Lift`'s `Inv(t.head)`) and `Lift(t)`.

## Part 2 · `Inv`

Statement: in `PerCpuCounter`, write the body of `Inv`, the invariant of the 3-CPU counter. A
state `St(slot, cpu)` has one slot per CPU and one CPU state, `Idle` or `Loaded(r)` (the CPU has
copied its slot into its register `r`). `Load` (CPU `i` idle) copies slot `i` into `r`; `Store`
(CPU `i` loaded) writes `r + 1` into slot `i` and goes back to `Idle`; the reader is `s' == s`.
`Abs` is `Sum(s.slot)`. `Inv` is pinned from both sides: `InitRefines` needs it in the start
state, `StepRefines` needs every step to keep it and every `Store` to add exactly 1 to the sum.
Nothing new to learn here: R1's `NatParity` row shows the same thing, an `Inv` too weak to
make a refinement's lemma hold. Find what a `Store` needs in order to add exactly 1, and why no
step can break it while the CPU holds `r`. The counterexample to `Inv := true` is a state that no
run reaches. The indices `Inv` reads must be in range: fixing the sizes or guarding the index in
the `forall` both work.

## Part 3 · `InitRefines`

Statement: from `LInit(s)`, prove `Inv(s) && HInit(Abs(s))`. `Inv(s)` follows by itself;
`HInit(Abs(s))` is `Sum(s.slot) == 0` with `s.slot == [0, 0, 0]`.

### A recursive function on a literal

**R3 · a recursive function applied to a literal** changes the **context**: the verifier evaluates
`Ones([true, false, true])` all the way, to `2`. Applied to a variable, the function unfolds only
about two levels, even when the variable is known to equal that literal: three elements need four
unfoldings (three elements and the empty rest). After the assert, `s == [true, false, true]`
carries the value over to `Ones(s)`. Placeholders: `Ones(s)`, the number of `true`s in `s`.

| Experiment | Verifier |
|---|---|
| off R3 `assert Ones([true, false, true]) == 2;` | ✗ postcondition `ensures Ones(s) == 2` |
| probe `lemma R3_variable(s: seq<bool>) requires s == [true, false, true] ensures Ones(s) == 2 { }` | ✗ postcondition `ensures Ones(s) == 2 { }` |

Keep a probe such as `assert Ones(s) == 2;` out of a lemma that also contains the step, even
above it: the verifier matches facts on every term of the lemma, so the literal term written
lower down already makes the probe pass. That is why the probe above is a whole lemma. In the
exercise, `assert Sum(s.slot) == 0;` fails ("assertion might not hold") because of R3's first
point, not this one: on the variable `s.slot`, `Sum` unfolds only about two levels. The assert is
about `Sum` of the literal.

## Part 4 · `SumUpdate` (milestone) and `StepRefines`

Statement: from `Inv(s)` and `LNext(s, s')`, prove `Inv(s')` and
`HNext(Abs(s), Abs(s')) || Abs(s') == Abs(s)`. Nothing new to learn here. `LNext` is an `exists`
over the CPU index, and `var i: nat :| Step(s, s', i);` names the CPU (M041). Then three cases:
`Load` and the reader are stutters, and `Store` adds 1, which is `SumUpdate(s.slot, i)` once `Inv`
gives what a `Store` needs about `r`. Call it in the `Store` case only: elsewhere `i < |s.slot|` is not
known (the reader's `i` is any `nat`), and the call's `requires` fails. `SumUpdate` itself is an
induction on `i` along `Sum`, which peels off `s[0]`: one recursive call at `(s[1..], i - 1)`;
Dafny relates `s[i := v][1..]` to `s[1..][i - 1 := v]` by itself. `Inv(s')` needs no step: `s'`'s
sequences are `s`'s with one index updated, and the verifier compares them index by index.

## Part 5 · `HTraceMono` (milestone) and `CountMonotone`

Statement: on every low run from a start state, the count is monotone:
`forall n: nat :: Nth(MapAbs(t), n) <= Nth(MapAbs(t), n + 1)`. `CountMonotone` is in
`PerCpuCounter`, and `Behaviour` is available there: it was proved in `Refinement`, from
`InitRefines` and `StepRefines`, which `PerCpuCounter` now proves.

### Worked combination

**W2 · R2 + M113:** from a greatest predicate to a fact at every position. `W2_at` is an induction
on `n` (with `{:induction false}`, so the call is yours): at `n > 0` the call is at
`(t.tl, n - 1)`, and its `requires AllEven(t.tl)` unfolds from the known `AllEven(t)`. `W2_all`
first gets the greatest predicate (`R2_zero`, R2), then a `forall` statement collects `W2_at` for
every `n`. Placeholders: `At(xs, k)`, the element at position `k`.

| Experiment | Verifier |
|---|---|
| off W2 `W2_at(t.tl, n - 1);` | ✗ postcondition `ensures At(t, n) % 2 == 0` |
| off W2 `R2_zero(t);` | ✗ precondition `W2_at(t, n);` |
| off W2 `W2_at(t, n);` | ✗ forall postcondition `ensures At(t, n) % 2 == 0` |

In the exercise, `HTraceMono` is `W2_at` with `HTrace` for `AllEven` and `<=` between cycles `n`
and `n + 1`. At `n == 0`, `Nth(t, 0)` and `Nth(t, 1)` unfold to `t.head` and `t.tail.head`, and the
head part of `HTrace(t)` gives `h' == h + 1` or `h' == h`. `CountMonotone` is `W2_all` with
`Behaviour` for `R2_zero`. Without the `Behaviour` call, the `HTraceMono` call fails twice ("a
precondition for this call could not be proved", once for each part of `HTrace`'s body), with
the related location "refining module": `HTrace` and `MapAbs` are inherited from `Refinement`.

## Traps

- **`{:induction false}` on the milestones, and on every lemma you add.** Without it, Dafny's
  automatic coinduction supplies `Lift`'s recursive call by itself: `Lift` without the attribute
  verifies with the `StepRefines` call alone. `SumUpdate` and `HTraceMono` fail with an empty body
  either way, but the attribute keeps each recursive call yours. The spec lemmas `Behaviour` and
  `CountMonotone` need no attribute: their empty bodies fail.
- **`Lift`'s `requires` is `Inv`, not `LInit`.** A greatest lemma with `LInit(t.head)` cannot call
  itself at `t.tail`: "a precondition for this call could not be proved". Prove the invariant
  version, and get `Behaviour` from it with `InitRefines` (R2).
- **The call is at `t.tail`.** `Lift(t)` gives `HTrace(MapAbs(t))` again, not of the tail: the same
  error as no call.
- **No `:|` over `Refinement`'s own predicates.** Dafny 4.11.0 crashes (a stack trace, not an
  error message) on `var s' :| LNext(t.head, s');` or `var s :| Inv(s);` in `Lift` or
  `Behaviour`. They need none; `StepRefines` is in `PerCpuCounter`, where `:|` works.
- **The redeclarations keep the signature.** `lemma StepRefines(a: L, s': L)` is rejected before
  verification ("there is a difference in name of in-parameter 0 ('a' versus 's')"), and a
  refining lemma may not add a `requires`. Deleting `Inv`'s redeclaration leaves `Inv` a predicate
  with no body in `PerCpuCounter` too: nothing is known about it, and `InitRefines` and
  `StepRefines` fail.
- **`Sum(s.slot)` does not unfold to the end** on a variable (R3): assert the literal instead.
- **`SumUpdate` outside the `Store` case** fails its `requires i < |s|`: the reader step does
  not bound `i`.
- **`Inv := true` fails at `StepRefines`, not at `InitRefines`.** The error sits in the `Store`
  case: in a state that no run reaches, a `Store` would move the sum by something other than 1.
  `Inv := false` fails at `InitRefines` instead.
- **`Behaviour` is proved inside `Refinement`.** A bodiless lemma added to `Refinement` (its
  statement `Behaviour`'s, say, proved later in `PerCpuCounter`) is inherited by the frozen
  `CounterItself` with no proof: "This ensures clause is part of a bodyless method", a warning,
  and warnings fail the check.
- **An error in `Refinement`'s bodies is reported once**, at the abstract module's text, though
  `PerCpuCounter` inherits them; an error in `PerCpuCounter` about an inherited declaration names
  the "refining module" as a related location.
- **A passing `assert` is a known fact for the lines after it**, and a term anywhere in a lemma
  can make a probe above it pass (R3). Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a theorem for every refinement | a lemma with a body in the abstract module, calling only its bodiless lemmas | R1 |
| use an obligation's `ensures` | call it: `StepRefines(s, s');` (its `requires` become goals) | R1 |
| discharge an obligation | redeclare `lemma StepRefines(s: L, s': L) { … }` in the refining module | R1 |
| a property of a whole run from a start state | a greatest lemma from any `Inv` state, then `InitRefines(t.head); Lift(t);` | R2 |
| the step between cycles 0 and 1 of a known `LTrace(t)` | `LNext(t.head, t.tail.head)` and `LTrace(t.tail)` (unfolding, no step) | R2 |
| the head part of `HTrace(MapAbs(t))` | the step obligation at `(t.head, t.tail.head)` | W1 |
| the tail part | the recursive call at `t.tail`, after the obligation gave `Inv(t.tail.head)` | W1 |
| `F(x) == v` for `x` equal to a literal | `assert F(literal) == v;` | R3 |
| name the CPU of `exists i: nat :: Step(s, s', i)` | `var i: nat :\| Step(s, s', i);` | M041 |
| a fact at every cycle from a greatest predicate | induction on `n`, call at `(t.tail, n - 1)`, then `forall n: nat ensures … { … }` | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
