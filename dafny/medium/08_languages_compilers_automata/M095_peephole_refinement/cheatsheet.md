# M095 · Peephole optimization is a refinement, not an equivalence: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there (W1 is
`W1_TidyOk`). Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: functions, lemmas, `requires`/`ensures`, datatypes and `match`,
sequences and slices, structural induction with `{:induction false}` (M091). **New here:** a
semantics that can fail (`Option`), naming the state after a step with `.value`, a `decreases` on
a lemma whose first argument changes (frozen here: you read it and respect it), asserting a middle state so a recursive function unfolds
further, sequence equations written on `.value`, and a witness for an `exists` goal.

**Words.** A **stack machine** runs a program (a sequence of instructions) on a stack, here a
`seq<int>` whose top is the last element. **Stack underflow** is an instruction that needs more
values than the stack holds; `Step` and `Exec` return `None` for it. It is this machine's
**undefined behaviour**: the program has no result. A **peephole optimizer** rewrites short
windows of adjacent instructions (`Push 2; Push 3; IAdd` becomes `Push 5`). `Cons(i, p)` is its
**smart constructor**: it puts `i` in front of an already optimized `p`, rewriting the front when a
pattern fits; `Peep` applies it from right to left. A transformation **refines** a program when
every run that has a result keeps that result; a run that failed may now do anything, including
succeed. It is **equivalent** when every run, failing or not, keeps its outcome. Refinement is
what compilers promise for programs with undefined behaviour. **The modeling rules:** values are
unbounded `int` (no overflow), run-time errors are `None` in an `Option` declared in the file (no
standard library), and every program here terminates, so there is no fuel.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M095` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | on that path (an `if` branch, or the body's opening brace) the context does not imply the `ensures` | the missing recursive call, lemma call or equation on that path |
| a precondition for this call could not be proved (+ related location: the callee's `requires`) | at a lemma call, its `requires` (here `Exec([i] + p, st) == Some(r)`) is not known for the arguments passed | establish it first: a middle-state assert (R3), a stack equation (R4), or the recursive call that gives it (R1) |
| cannot prove termination; try supplying a decreases clause | a recursive call does not shrink the default measure, the parameters in order; the first one changed without getting smaller | write `decreases \|p\|` on what does shrink (R2) |
| decreases expression at index 0 must be bounded below by 0 | the same default measure, when its first component is an `int` that is not known to be `>= 0` | the same fix |
| decreases clause might not decrease | a recursive call where the written measure (here the frozen `decreases \|p\|`) does not get smaller | call on a shorter argument (`p[2..]`, not `p`) (R2) |
| assertion might not hold | the asserted fact is not known there: an equation inside `Some(..)`, or a "witness" that is not one | write the equation on `.value` (R4); pick values on which the fact really holds (R5) |
| destructor 'value' can only be applied to datatype values constructed by 'Some' | `x.value` where `x.Some?` is not known | read it only where a hypothesis says the result is `Some` (R1) |

---

## Part 1 · `ConsRefines`

Statement: if `[i] + p` runs from `st` to `Some(r)`, so does `Cons(i, p)`. The proof follows `Cons`
case by case. The rewrite `Push a; Push b; IAdd → Push(a + b)` calls `Cons` again, so the lemma
calls itself there: an induction on `|p|`.

### A measure for the induction

**R2 · `decreases |s|` on a lemma** changes the **goal list**: every recursive call must make
`|s|` smaller, instead of the default measure (the parameters in order, compared
lexicographically). When the first parameter changes in the call without getting smaller, the
default fails even though a later parameter shrinks. In the exercise the call passes
`Push(a + b)` where `i` was; in the guide an accumulator `acc` grows. In the exercise the line is
already there, frozen in `ConsRefines`'s spec: your job is a recursive call on a shorter `p`.
Placeholders: `AccSum(acc, s)` adds the elements of `s` to `acc` from the left, `Sum(s)` is their
plain sum, and `R2_Acc(acc, s)`: `AccSum(acc, s) == acc + Sum(s)`.

| Experiment | Verifier |
|---|---|
| off R2 `decreases \|s\|` | ✗ termination `R2_Acc(acc + s[0], s[1..]);` |

Two messages appear at the call: "cannot prove termination" and "decreases expression at index 0
must be bounded below by 0" (the default measure starts with the `int` `acc`). With the measure
written, a call that does not shrink it gets a third: "decreases clause might not decrease".

### Running several instructions: a middle state

**R3 · an `assert` of a middle state** changes the **context**: it lets a recursive function
unfold further than it does by itself. From a known term such as `RunOps(ops, b) == Ok(r)` Dafny
unfolds about two levels. When three steps run before the part the goal mentions, assert where the
run is after the first one; two more levels from there reach the goal. Placeholders: `RunOps(ops,
b)` runs bank operations from balance `b` (`Dep(k)` adds `k`, `Wd(k)` subtracts `k` and fails
below `k`); `R3_DepDepWd` is a run that starts with two deposits and a withdrawal of 1.

| Experiment | Verifier |
|---|---|
| probe `assert RunOps(ops[3..], b + ops[0].k + ops[1].k - 1) == Ok(r);` | ✗ unknown |
| off R3 `assert RunOps(ops[1..], b + ops[0].k) == Ok(r);` | ✗ postcondition `ensures RunOps(ops[3..], b + ops[0].k + ops[1].k - 1) == Ok(r)` |

The probe is the goal itself, asked before the step. In the exercise the middle state is where
the run stands after `Push a; Push b`, with the rest of the program still to run. Without it the
recursive call's `requires` is not known.

### Stack equations

**R4 · a sequence equation written on `.value`** changes the **goal**: `F(..).value == t` between
two sequences is proved element by element (equal lengths, equal elements), with no step. The
same equation inside a constructor, `F(..) == Some(t)`, is compared as a whole, and the verifier
does not prove it. Once the `.value` form is known, the `Some` form follows. Placeholders:
`Swap2(s)` swaps the last two elements and fails on fewer than two (the guide's result type is
`Res<T> = Fail | Ok(val: T)`, so its field is `.val`); `R4_SwapTwice(s)`: swapping twice gives
back `s`.

| Experiment | Verifier |
|---|---|
| probe `assert Swap2(Swap2(s).val) == Ok(s);` | ✗ unknown |
| off R4 `assert Swap2(Swap2(s).val).val == s;` | ✗ postcondition `ensures Swap2(Swap2(s).val) == Ok(s)` |

The exercise needs two: the stack after `Push a; Push b; IAdd` is `st + [a + b]`, and the stack
after `Push 0; IAdd` is `st` again. The second is the refining rewrite: it holds only when `st` is
not empty, and the hypothesis `== Some(r)` says it is not.

## Part 2 · `PeepRefines`

Statement: if `code` runs from `st` to `Some(r)`, so does `Peep(code)`. An induction on `code`:
the rest of the program is optimized by the recursive call, then `Cons` puts the first instruction
back in front, and `ConsRefines` (Part 1) says that keeps the result.

### Induction over a program that can fail

**R1 · `.value` on a result known to be `Some`, then a recursive call from that state**, changes
the **context**. From `RunOps(ops, b) == Ok(r)` the verifier knows the first step did not fail
(the first probe), so `.val` names the state after it with no extra goal, and the rest of the run
from that state is `Ok(r)` (the second probe). The call on `ops[1..]` is the induction
hypothesis, the lemma's `ensures` for the rest; under `{:induction false}` nothing else supplies
it (the third probe sits before the call). Placeholders: `R1_More(ops, b, d, r)`: a run that
succeeds from `b` also succeeds from `b + d` (`d >= 0`), ending `d` higher.

| Experiment | Verifier |
|---|---|
| probe `assert Do(ops[0], b).Ok?;` | ✓ known |
| probe `assert RunOps(ops[1..], b1) == Ok(r);` | ✓ known |
| probe `assert RunOps(ops[1..], b1 + d) == Ok(r + d);` | ✗ unknown |
| off R1 `R1_More(ops[1..], b1, d, r);` | ✗ postcondition `ensures RunOps(ops, b + d) == Ok(r + d)` |

In the exercise the same three moves appear with `Step` and `.value`, followed by one call of
`ConsRefines` (Part 1). `Peep(code)` unfolds to `Cons(code[0], Peep(code[1..]))` by itself, and
the run of the first instruction followed by the optimized rest unfolds to the recursive call's
conclusion by itself.

## Part 3 · `PeepNotEquivalent`

Statement: `exists code, st :: Exec(Peep(code), st) != Exec(code, st)`. Peep is not an
equivalence; find where it changes an outcome.

### A witness

**R5 · a witness `assert P(t);`** changes the **context** for an `exists` goal. The verifier never
invents a witness; it tries only terms already in the proof. Asserting the body at concrete values
puts them there, and the `exists` follows. The assert itself must hold: values on which the body
is false fail at the assert (the probe). Placeholders: `R5_SomeFail`: some run of bank operations
fails.

| Experiment | Verifier |
|---|---|
| probe `assert RunOps([Wd(1)], 5) == Fail;` | ✗ unknown |
| off R5 `assert RunOps([Wd(1)], 0) == Fail;` | ✗ postcondition `ensures exists ops, b :: RunOps(ops, b) == Fail` |

In the exercise, look for the rewrite whose original can fail where its replacement cannot: on
any other program the two runs agree, and the assert fails. Assert the body itself, with your
program and stack written in; asserting only that the original fails does not mention `Peep`, and
is no witness.

## Worked combination

**W1 · R1 + R2 on a smart constructor that refines.** `Tidy(o, ops)` puts `o` in front of `ops`
and rewrites two patterns: `Dep(a); Dep(c)` becomes `Dep(a + c)` (and `Tidy` tries again), and
`Wd(k); Dep(k)` disappears. The second is not an equivalence: on a balance below `k` the original
fails and the tidied program does not. The lemma `W1_TidyOk` proves refinement:
`RunOps([o] + ops, b) == Ok(r)` implies `RunOps(Tidy(o, ops), b) == Ok(r)`. The recursive call
passes `Dep(a + c)` where `o` was, so it needs `decreases |ops|` (R2) and is the induction
hypothesis (R1). In the `Wd` branch nothing is needed: the `requires` rules out the failing case
(the probe), and the arithmetic is automatic.

| Experiment | Verifier |
|---|---|
| off W1 `decreases \|ops\|` | ✗ termination `W1_TidyOk(Dep(a + ops[0].k), ops[1..], b, r);` |
| off W1 `W1_TidyOk(Dep(a + ops[0].k), ops[1..], b, r);` | ✗ postcondition `ensures RunOps(Tidy(o, ops), b) == Ok(r)` |
| probe `assert b >= k;` | ✓ known |

`ConsRefines` is W1 with three rules instead of two and a stack instead of a number. A rule that
consumes three instructions needs a middle state (R3), and a stack needs its equations written on
`.value` (R4).

## Traps

- **`{:induction false}` on `ConsRefines` and `PeepRefines`.** Without it, Dafny assumes the
  lemma's own `ensures` at smaller arguments by itself, so the recursive calls would not be
  needed. With it, each recursive call is the induction hypothesis and must be written. The
  attribute covers only the lemma it is on: a helper lemma without it gets automatic induction
  back, and with it a spec lemma whose body only calls the helper passes `./check`. So write no
  lemma of your own. That is a review rule: `./check` cannot tell a helper from a proof.
- **`x * 0` becomes `0` only because nothing can fail** (M091). Here instructions can fail, and
  one of Peep's rewrites turns a run that underflows into one that succeeds. So Peep is not an
  equivalence (Part 3); what holds is refinement: a run with a result keeps it.
  A refinement lemma is stated with the original's success as a `requires` (`Exec(code, st) ==
  Some(r)`); that hypothesis is what rules out the failing case in the proof.
- **Equations inside `Some(..)` are not proved element by element.** In the guide, `assert
  Swap2(Swap2(s).val) == Ok(s);` fails and `assert Swap2(Swap2(s).val).val == s;` verifies (R4);
  the exercise's stack equations behave the same way with `Some` and `.value`.
- **The measure is frozen.** `ConsRefines`'s spec region holds `decreases |p|` and the opening
  brace, so nothing can be added to the contract. Your recursive call must pass a shorter `p`;
  a call on `p` itself gives "decreases clause might not decrease" (R2).
- **Three instructions need a middle state.** `Exec` unfolds about two levels by itself; the
  `Push a; Push b; IAdd` case needs the run after the two pushes asserted (R3). Without it, the
  recursive call's `requires` fails.
- **Fields through guards.** `p[0].n` needs `p[0].Push?`, which the `if` condition gives; `.value`
  needs `Some?`, which the `== Some(r)` hypothesis gives.
- **A witness must be one.** On a program and stack where nothing underflows, the original and the
  optimized run end with the same stack, and the witness assert fails. The difference shows only
  where the original fails (R5).
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| the state after a step that did not fail | `var b1 := Do(ops[0], b).val;` | R1 |
| induction over a program | `if ops != [] { …; L(ops[1..], b1, …); }` | R1 |
| a measure when the first argument changes | `decreases \|s\|` (frozen in `ConsRefines`) | R2 |
| let a run unfold past two steps | `assert RunOps(ops[1..], b + ops[0].k) == Ok(r);` | R3 |
| a sequence equation on a result | `assert Swap2(Swap2(s).val).val == s;` (not `== Ok(s)`) | R4 |
| prove an `exists` | `assert Body(concrete values);` | R5 |
| refinement, stated | `requires Exec(code, st) == Some(r) ensures Exec(Opt(code), st) == Some(r)` | W1 |
| refinement, proved for a smart constructor | follow its `if` chain; recursive call where it recurses | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
