# H107 · Verified bytecode never gets stuck: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma or predicate **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas, `requires`/`ensures`, `if`, `assert`, datatypes with several
constructors, `match`, discriminators `s.Running?`, sequences, slices and updates, ghost
predicates. From M178: the checker spec (`Frame`, `LocalOk`, `WellTyped`) and a compiled
predicate with a precondition used inside a ghost `forall`. **New here:** designing an inductive
invariant over a datatype state, the well-formedness of a predicate body, instantiating a
quantified hypothesis at the current point, an induction on fuel for a front-recursive run
(`decreases`, `{:induction false}`), and generalizing a statement about the start state into one
about every state that satisfies the invariant.

**Symbols.** The checker part is M178's, unchanged. `Ty = Int | Ref`. A `Frame(stack, locals)`
lists claimed types: the operand stack (top = last element, at most `MaxStack = 8` entries) and
the `NumLocals = 4` locals. `m[pc]` is the frame claimed just before instruction `pc`.
`LocalOk(prog, m, pc)` checks instruction `pc` against `m[pc]` and checks that each successor's
frame is exactly what the instruction leaves (`Goes`). `WellTyped(prog, m)`: one frame per
instruction, a nonempty program, `m[0] == InitFrame` (empty stack, four `Int` locals), and
`LocalOk` at every `pc`. The machine: a value `Val` is `I(i)` (an int) or `R(a)` (a reference to
heap object `a`, a `nat`). A `State` is `Running(pc, stack, locals, heap)`, `Halted` or `Stuck`.
`heap[a]` is object `a`'s list of int fields, and `New` appends an object of `NumFields = 2`
zeros. `Step(prog, s)` runs one instruction and returns `Stuck` when a run-time check fails.
`Run(prog, s, n)` is `n` steps from `s`: `Run(prog, Step(prog, s), n - 1)`, so the first step
runs first. `Init` is `Running(0, [], [I(0), I(0), I(0), I(0)], [])`. `RefsValid(s)`: every
`R(a)` on the stack or in a local has `a < |heap|`. `Inv(prog, m, s)`: your invariant.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny H107` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: `this proposition could not be proved` at the first line of `Inv`) | the new state's `Inv` is not known, in `Preserve` or `RunInv`. The related location is the top of the disjunction: it does not say which conjunct, nor which instruction | find the instruction with a `match` (Traps), then ask what its run-time check needs that the context lacks: a role of `Inv`, or a fact still inside a `forall` (R2) |
| a postcondition could not be proved on this return path (at `InvSafe`, related location `!s.Stuck?` or a `forall` of `RefsValid`) | `Inv` lets `Stuck` in, or does not give valid references | `Inv` must exclude `Stuck` and carry what `RefsValid` says |
| index out of range (inside `Inv`) | the predicate body is checked for every argument, and an index is not known to be in range from the conjuncts before it | put the size facts first (R1) |
| a precondition for this call could not be proved (+ related location: `Inv` in the `requires`) | the called lemma needs `Inv` at its arguments, and nothing has established it for that state | establish it before the call (W1's `GStep` before `GRun`, R5) |
| cannot prove termination; try supplying a decreases clause | the default measure is the parameters in order, and the state `s` does not get smaller | `decreases n` (R4) |
| destructor 'pc' can only be applied to datatype values constructed by 'Running' | `s.pc` used where `s.Running?` is not known | put the use inside `if s.Running? { … }` |
| Warning: unusual indentation in right-hand operand of ==> … do you perhaps need parentheses? | a multi-line `A ==> B && C` reads as `A ==> (B && C)`, which may not be what the layout says. Warnings fail the checker | parenthesize; and for `Inv`, use `&&` instead (Traps) |

---

## Part 1 · `Inv`

Statement: none; `Inv(prog, m, s)` is yours (a milestone with the hole `true // TODO`). It must
hold at `Init` (Part 2), be kept by every step of a checked program (Part 3), and rule out `Stuck`
and give `RefsValid` (Part 4). Its roles are named in its comment: the state shape, the sizes,
the stack typing, the locals typing, reference validity and the heap shape. Each role is there
because some run-time check of `Step` needs it at the current `pc`. Working out what each role
says is the problem.

### Well-formed predicate bodies

**R1 · a predicate body is checked on its own** changes the **goal list**: every index and
destructor in the body must be safe from the conjuncts *before* it, for every argument, not only
for the arguments you will call it with. A size equation first makes the pointwise `forall` after
it well-formed. In the exercise, every index into `m`, into a frame or into the state's sequences
needs its size facts before it, and every field of `Running` needs `s.Running?` first.
Placeholders: `xs: seq<int>`, `signs: seq<bool>`.

| Experiment | Verifier |
|---|---|
| off R1 `\|xs\| == \|signs\| &&` | ✗ index `forall k :: 0 <= k < \|xs\| ==> (signs[k] <==> xs[k] >= 0)` |

## Part 2 · `InitInv`

Statement: under `WellTyped(prog, m)`, `Inv(prog, m, Init)`. With a right `Inv` the body stays
empty: `Init` and `InitFrame` are literals, and `Inv` unfolds on them by itself, the empty stack
and heap making every pointwise conjunct about them vacuous. If it fails, `Inv` asks for more than
the start state has.

## Part 3 · `Preserve`

Statement: under `WellTyped(prog, m)`, `Inv(prog, m, s)` gives `Inv(prog, m, Step(prog, s))`.
This is the case split over the 11 instructions, and the verifier does the split by itself:
`Step`'s `match` unfolds, and so does `Inv` at the new state.

### Instantiating a quantified hypothesis

**R2 · `assert F(t);` for a known `forall k :: … ==> F(k)`** changes the **context**. The verifier
uses a quantified fact only at terms `F(t)` already in the proof. When nothing in the goal
mentions `F`, nothing fires. Asserting `F` at the point you need puts the term in: the `forall`
gives it, and its body unfolds. In the exercise, look for a hypothesis whose useful part sits
inside a `forall` that nothing in the goal mentions. Placeholders: the guide's
height table `h` and `AllFit(ops, h)`, which holds `Fits(ops, h, k)` for every op `k`.

| Experiment | Verifier |
|---|---|
| probe `assert h[p] > 0;` | ✗ unknown |
| off R2 `assert Fits(ops, h, p);` | ✗ postcondition `ensures h[p] > 0` |

The probe sits before the step: the fact is unknown until `Fits` is mentioned.

### Pointwise facts after a push, a pop or an update

**R3 · pointwise facts survive `xs + [v]`, `xs[..|xs| - 1]` and `xs[i := v]`** with no step (no
**context** change to make). A predicate about every entry of a stack is known for the pushed,
popped and updated stack as soon as `v` itself has the property: the verifier unfolds the
predicate and matches the indices. So in the exercise a pointwise conjunct of `Inv` needs no
help after a push, a pop or a local update, as long as the new entry has the property.
Placeholders: `NonNeg(xs)`, every entry `>= 0`; `v >= 0`; `0 <= i < |xs|`.

| Experiment | Verifier |
|---|---|
| probe `assert NonNeg(xs + [v]);` | ✓ known |
| probe `assert NonNeg(xs[..\|xs\| - 1]);` | ✓ known |
| probe `assert NonNeg(xs[i := v]);` | ✓ known |
| probe `assert NonNeg(xs[..\|xs\| - 1] + [v]);` | ✓ known |
| probe `assert NonNeg(xs[..\|xs\| - 1] + [-1]);` | ✗ unknown |

## Part 4 · `InvSafe`

Statement: `Inv(prog, m, s)` gives `!s.Stuck?` and, when `s` is running, `RefsValid(s)`. With a
right `Inv` the body stays empty: a disjunction `s.Halted? || (s.Running? && …)` rules out the
third constructor by itself. It fails when `Inv` lets `Stuck` in (a running case written with
`==>`) or does not give the reference facts.

## Part 5 · `RunInv`

Statement: under `WellTyped(prog, m)`, `Inv(prog, m, s)` gives `Inv(prog, m, Run(prog, s, n))`,
for every `s` and `n`.

### Induction on fuel for a front-recursive run

**R4 · the recursive call at the next state, with `decreases n`** changes the **goal list**.
`Spin(ops, s, n)` is `Spin(ops, Tick(ops, s), n - 1)`: the hypothesis is needed at the *next*
state, so the lemma is stated for every `s`, and the recursive call passes `Tick(ops, s)`. The
default measure is the parameters in order, and `s` does not get smaller, so the lemma names the
fuel: `decreases n`. `{:induction false}` keeps Dafny from making the call by itself (without
the attribute, the step would be silently redundant). In the exercise `Run` is the same shape,
and `Step` replaces `Tick`. Placeholders: `Low(s)`, a running machine's stack is no taller than its `pc`, kept by
every `Tick` with no step.

| Experiment | Verifier |
|---|---|
| off R4 `decreases n` | ✗ termination `R4_run(ops, Tick(ops, s), n - 1);` |
| off R4 `R4_run(ops, Tick(ops, s), n - 1);` | ✗ postcondition `ensures Low(Spin(ops, s, n))` |

In R4 the requires of the recursive call, `Low(Tick(ops, s))`, follows from unfolding `Tick`. W1's
`GRun` is a run lemma where it does not.

## Part 6 · `VerifiedSafe`

Statement: under `WellTyped(prog, m)`, for every `n`, `Run(prog, Init, n)` is not `Stuck`, and
when it is running, `RefsValid` holds of it.

### The general lemma at the start state

**R5 · a call of the general lemma at the start state** changes the **context**: the property of
`Spin` from that state becomes known. The statement about the start alone has no usable
induction: `Spin` from the start is `Spin` from the next state, which is not the start, so a
recursive call `R5_from_start(ops, n - 1)` would speak of the wrong run. Placeholders: the start
`On(0, [])`.

| Experiment | Verifier |
|---|---|
| off R5 `R4_run(ops, On(0, []), n);` | ✗ postcondition `ensures Low(Spin(ops, On(0, []), n))` |

### Worked combination

**W1 · R1 + R2 + R4 + R5: a log whose height table checks never crashes.** The guide's machine
`Tick` runs a log of `Skip`, `Undo` and `Push(v)` ops on an int stack and crashes when an `Undo`
meets an empty stack or `pc` leaves the log. `AllFit(ops, h)` is a checked height table, one
entry per op plus one for the end, starting at 0. The proof has the exercise's shape: an
invariant `GInv` (done, or running with `pc` in range and the stack exactly as tall as the table
says), the step lemma `GStep` with one instantiation of the table's `forall` (R2), the run lemma
`GRun` (R4, with `GStep` before the recursive call), and the payoff `GSafe`, one call at the start
(R5). `GInv` at the start holds by itself (the first probe), and so does "not `Crash`" from `GInv`
at the end.

| Experiment | Verifier |
|---|---|
| off W1 `s.Done? \|\|` | ✗ postcondition `ensures GInv(ops, h, Tick(ops, s))` |
| off W1 `&& \|s.st\| == h[s.pc]` | ✗ postcondition `ensures GInv(ops, h, Tick(ops, s))` |
| off W1 `assert Fits(ops, h, s.pc);` | ✗ postcondition `ensures GInv(ops, h, Tick(ops, s))` |
| off W1 `GStep(ops, h, s);` | ✗ precondition `requires AllFit(ops, h) && GInv(ops, h, s)` |
| probe `assert GInv(ops, h, On(0, []));` | ✓ known |
| off W1 `GRun(ops, h, On(0, []), n);` | ✗ postcondition `ensures !Spin(ops, On(0, []), n).Crash?` |
| probe `assert GInv(ops, h, Spin(ops, On(0, []), n));` | ✓ known |

The first two rows are the invariant design in miniature: a missing role shows up as a step
lemma that fails, never as an error inside the role.

The exercise is W1 with typed frames instead of heights: a frame lists the type of every stack
entry and every local, and a value may be a reference into a heap.

## Traps

- **Dafny reports one failing case at a time, and does not say which.** When `Inv` at the next
  state is not known for some instruction, `Preserve` gives a single postcondition error,
  related location the first line of `Inv`. To find the instruction, put a temporary `match` as
  the last statement of `Preserve`, at a point where `s.Running?` and `0 <= s.pc < |prog|` are
  known: `match prog[s.pc] { case PushInt(_) => case Pop => case Add => case Load(_) =>
  case Store(_) => case Jmp(_) => case Jz(_) => case New => case GetF(_) => case PutF(_) =>
  case Halt => }`. The error then moves to the first failing case. Only that case is reported:
  another may fail too, and shows once the first passes. Then read that case of `Step` and ask
  which of its run-time checks nothing in the context explains. Delete the `match` when you are
  done.
- **The running case is a conjunction.** `s.Halted? || (s.Running? ==> …)` lets `Stuck` in (it is
  neither halted nor running, so the implication holds): `Preserve` passes and `InvSafe` fails at
  `!s.Stuck?`. Written over several lines without parentheses, the `==>` also gives the warning
  "unusual indentation in right-hand operand of ==>", which fails the checker.
- **`Inv` as `true` passes three milestones.** With the stub's `true`, `InitInv`, `Preserve` and
  `RunInv` verify with empty bodies, because every lemma about `true` does. Only `InvSafe` and
  `VerifiedSafe` fail (six postcondition errors). An empty milestone that passes is not done
  until `Inv` is.
- **No induction straight on `VerifiedSafe`.** `if n > 0 { VerifiedSafe(prog, m, n - 1); }` gives
  the same three postcondition errors as the empty body: the hypothesis is about
  `Run(prog, Init, n - 1)`, the goal about `Run(prog, Step(prog, Init), n - 1)`.
- **`{:induction false}` on `RunInv`.** Without the attribute, Dafny's automatic induction makes
  the recursive call for you: `RunInv` verifies with that call deleted. The milestones are
  yours to change, but keep the attribute: without it R4 is never practiced. `VerifiedSafe` needs
  no attribute: its empty body fails anyway.
- **`decreases n` is yours to write.** `RunInv`'s signature is outside the spec. The frozen `Run`
  carries `decreases n` for the same reason: the state argument does not shrink.
- **Milestones that need no step.** With a right `Inv`, `InitInv` and `InvSafe` verify with empty
  bodies, and their calls are optional: the verifier unfolds `Inv` at `Init` and at a given state
  by itself. Keep the calls if they make the chain clearer.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** It means the verifier found no proof with what
  it knows: look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a well-formed predicate over a datatype | discriminator before fields, size facts before indices | R1 |
| a pointwise fact relating two sequences | `\|xs\| == \|ys\| && forall k :: 0 <= k < \|xs\| ==> P(xs[k], ys[k])` | R1 |
| use a `forall` hypothesis at one point | `assert F(t);` for the term you need | R2 |
| facts about `xs + [v]`, `xs[..\|xs\| - 1]`, `xs[i := v]` | nothing: known from the facts about `xs` and `v` | R3 |
| induction along a front-recursive run | `lemma {:induction false} L(…, s, n) … decreases n { if n > 0 { L(…, Next(s), n - 1); } }` | R4 |
| a fact about the run from the start | the general lemma, called once at the start state | R5 |
| the three obligations of an invariant | start ⇒ `Inv`; `Inv` and one step ⇒ `Inv`; `Inv` ⇒ safety | W1 |
| find the instruction where `Preserve` fails | a temporary `match prog[s.pc] { case … => … }` at its end | Traps |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
