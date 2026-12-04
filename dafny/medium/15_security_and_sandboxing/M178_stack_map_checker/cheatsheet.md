# M178 · Stack-map bytecode checker: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, `requires`/`ensures`, `for` loops with invariants, sequences,
datatypes and `match`, ghost functions and predicates (M020, M172). **New here:** building a
sequence in a loop so that it matches a ghost recursion entry by entry, stating a sequence
equality so that facts about the built sequence count for the ghost one, calling a compiled
predicate that has a `requires` (the tests that must come first), and a check loop that returns
at the first failing item.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors it causes |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny M178` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | on this path (the end of the method, or a `return` inside a loop) what the verifier knows does not imply that `ensures` | an invariant that carries the missing fact to that point (R2, R4), or an equality that turns a fact about the built table into one about the ghost table (R5) |
| this invariant could not be proved to be maintained by the loop | invariant + guard at the start of the body, then the body, do not give the invariant for `i + 1` | in a build loop: compute the new entry exactly as the ghost function does (R4); in a check loop: leave the loop (`return`) where item `i` failed (R3) |
| assertion might not hold (on a sequence equality) | the lengths or some entries are not known to agree | the length invariant and the entry-by-entry invariant of R4 |
| function precondition could not be proved (+ related location: the function's `requires`) | a function or predicate is applied (in code, an invariant or an `assert`) where its `requires` is not known | test the sizes before, and return when they are wrong (R1) |
| index out of range | `s[k]` where `0 <= k < \|s\|` is not known | the length invariant (R4), or an emptiness test to the left in the same `\|\|` chain (R1) |
| ghost variables such as f are allowed only in specification contexts | a compiled variable got its value from a ghost function (`Fill`) | compute it from what the code built (R4) |
| a call to a ghost predicate is allowed only in specification contexts | code called a ghost predicate (`WellTyped`) | compute the answer in code; the ghost predicate belongs in specs and invariants |

---

## Part 1 · `CheckStackMap`

Statement: a class file ships a program `prog` and a partial stack-map table `smt`. Decide
whether the sizes match and the full table it stands for, `Full(prog, smt)`, is `WellTyped`, and
on success return that full table in `m`. `ok` must be exactly that property, so neither "always
reject" nor "always accept" passes, and `m` cannot be made up: on success it is the full table.

**The model** (the JVM type-checking verifier, JVMS 4.10.1, reduced to a named subset):

- **Types** `Ty = Int | Ref`: an integer, or a reference to a heap object. No subtyping, so two
  frames match only when they are equal.
- **Frame** `Frame(stack, locals)`: the types on the operand stack (the top is the last element)
  and in the local slots. A good frame has `NumLocals = 4` locals and at most `MaxStack = 8`
  stack entries.
- **Instructions** (11): `PushInt k`, `Pop`, `Add` (two Ints to one), `Load x` / `Store x`
  (local `x` to and from the stack), `Jmp t`, `Jz t` (pop an Int, branch to `t` or fall through),
  `New` (push a Ref), `GetF f` (Ref to the Int in field `f`, `NumFields = 2`), `PutF f` (pop an
  Int and the Ref below it), `Halt`.
- **The shipped table** `smt: seq<Option<Frame>>`: `smt[pc]` is `Some(f)`, the frame the compiler
  claims just before `pc`, or `None`. `Option<T> = None | Some(value)` is in the spec.
- **`Out(i, f)`** (compiled): the frame instruction `i` leaves for the next pc when it runs in `f`.
  Where the instruction cannot run, and for `Jmp` and `Halt`, it is `f`.
- **`Fill(prog, smt, pc)`** (ghost): the frame at `pc` in the full table. The shipped frame if
  `smt[pc]` has one; otherwise `InitFrame` (empty stack, four `Int` locals: the frame a method
  starts in) at pc 0, and `Out(prog[pc - 1], Fill(prog, smt, pc - 1))` elsewhere. It recurses on
  `pc`, and it has a `requires`: one entry of `smt` per instruction, `pc` in range.
- **`Full(prog, smt)`** (ghost): `Fill` at every pc, as a sequence.
- **`Goes(m, t, f)`**: `t` is a pc of the program and `m[t] == f`.
- **`LocalOk(prog, m, pc)`** (compiled): the frame `m[pc]` has the right shape, the instruction's
  operands have the right types, and every successor `t` satisfies `Goes(m, t, <the frame it
  leaves>)`. Falling off the end fails, so the last instruction must be a `Jmp` or `Halt`. It
  reads `m` at `pc + 1` and at jump targets, so it needs the whole table, and it has a
  `requires`: one frame per instruction, `pc` in range.
- **`WellTyped(prog, m)`** (ghost): one frame per instruction, a nonempty program,
  `m[0] == InitFrame`, and `LocalOk` at every pc.
- **The simplification.** In the real format (JVMS 4.7.4) frames are given only where straight-line
  code starts: at every branch target and after `Jmp` or `Halt`. The JVM computes the frames in
  between as it goes, in one pass. Here any pc may omit its frame, so a jump may go to a pc whose
  frame is not known yet; the checker therefore builds the full table first, then checks it.
- **The attacker** writes the class file: any `prog`, any `smt`, of any lengths.

### Calling a function that has a `requires`

**R1 · a test before a call `if |h| != |ops| || |ops| == 0 { return false; }`** changes the
**goal** of the call that follows. Calling a function or predicate that has a `requires` makes the
verifier prove that `requires` at the call, from what it knows there. After the test failed (and
the method did not return), `|h| == |ops|` and `|ops| > 0` are known, so `Fits(ops, h, 0)` may be
called. Before the test they are not: the order of tests matters. The same holds inside a test: in
`A || B`, `B` is evaluated only when `A` is false, so a size test written to the left of `m[0]`
protects it. A ghost function with a `requires` used in an invariant or an `assert` is no
different. Placeholders: `ops: seq<Op>` a command log for an int stack, `h: seq<int>` its claimed
heights, `Fits(ops, h, k)` the check of op `k` against the table, with
`requires |h| == |ops| && 0 <= k < |ops|`.

| Experiment | Verifier |
|---|---|
| probe `b := Fits(ops, h, 0);` | ✗ precondition `\|h\| == \|ops\|` · ✗ precondition `0 <= k < \|ops\|` |
| off R1 `if \|h\| != \|ops\| \|\| \|ops\| == 0 { return false; }` | ✗ precondition `\|h\| == \|ops\|` · ✗ precondition `0 <= k < \|ops\|` |
| probe `assert 0 < \|h\|;` | ✓ known |

The first probe is the same call placed before the test: one error per conjunct of the
`requires` that is not known. The last probe sits after the test.

### The check loop: every item checked so far passed

**R2 · an "every item checked so far passed" invariant
`invariant forall j :: 0 <= j < i ==> Fits(ops, h, j)`** changes the **goal list**. It holds at
`i = 0` (nothing checked), one pass keeps it because the body returns whenever item `i` fails, and
at `i = |ops|` it is the "every item passes" half of `AllFit`. Without it the loop forgets every
test it made. Placeholders as in R1, with `|h| == |ops|` given, and `AllFit(ops, h)` (ghost) = one
entry per op and every op fits.

| Experiment | Verifier |
|---|---|
| off R2 `invariant forall j :: 0 <= j < i ==> Fits(ops, h, j)` | ✗ postcondition `ensures ok ==> AllFit(ops, h)` |
| probe `assert Fits(ops, h, i);` | ✗ unknown |
| probe `assert AllFit(ops, h);` | ✓ known |

The first probe sits at the top of the body, before the test: item `i` is not checked yet. The
second sits after the loop: the invariant at `i = |ops|` is all of `AllFit` once `|h| == |ops|`
is known.

### Leaving at the first failure

**R3 · a `return` inside a loop** changes the **goal list**. At the `return`, the postconditions
are proved right there, from what is known at the current `i` and the test that just failed; the
invariant need not be kept on that path. On the paths that go on, item `i` passed, so the
invariant holds for `i + 1`. The failed call `Fits(ops, h, i)` is also the witness the verifier
needs to see that the ghost `AllFit(ops, h)` is false: it never invents one, but here the term
is already in the code. Placeholders as in R2.

| Experiment | Verifier |
|---|---|
| probe `assert !AllFit(ops, h);` | ✓ known |
| off R3 `return false;` | ✗ invariant maintained `invariant forall j :: 0 <= j < i ==> Fits(ops, h, j)` |

The probe sits inside `if !Fits(ops, h, i)`. Without the `return`, the loop goes on past a
failing item and the invariant is false for `i + 1`.

### The build loop: a table that matches a ghost recursion

**R4 · building a table with two invariants, `invariant |hs| == i` and
`invariant forall j :: 0 <= j < i ==> hs[j] == Height(ops, j)`,** changes the **goal list**. The
length invariant is what lets the body read the previous entry `hs[i - 1]`, and the other
invariant mention `hs[j]`. The second invariant says every entry built so far is the ghost
function's. The body computes the new entry the way `Height` does, case by case and in the same
order, but from the previous entry it **built**: `Height` is ghost, so code may not call it. The
second invariant says that entry is `Height`'s, and one unfolding of `Height` (which the
verifier does by itself) closes the step. Placeholders: `Do(o, h)` the height after op `o` at
height `h`, `Height(ops, k)` (ghost) the height before op `k`: `0` at `k = 0`, else `Do` of the
op before on the height before; `Heights(ops)` (ghost) the table of them.

| Experiment | Verifier |
|---|---|
| off R4 `invariant \|hs\| == i` | ✗ postcondition `ensures \|hs\| == \|ops\|` · ✗ invariant maintained `invariant forall j :: 0 <= j < i ==> hs[j] == Height(ops, j)` · ✗ index `invariant forall j :: 0 <= j < i ==> hs[j] == Height(ops, j)` · ✗ index `var h := if i == 0 then 0 else Do(ops[i - 1], hs[i - 1]);` |
| off R4 `invariant forall j :: 0 <= j < i ==> hs[j] == Height(ops, j)` | ✗ postcondition `ensures forall k :: 0 <= k < \|ops\| ==> hs[k] == Height(ops, k)` |
| probe `assert i > 0 ==> hs[i - 1] == Height(ops, i - 1);` | ✓ known |
| probe `assert hs == Heights(ops);` | ✓ known |

The first probe sits at the top of the body: the previous entry is `Height`'s, which is what the
update relies on. The second sits after the loop: the equality with the whole ghost table is
provable there. R5 is about when it must also be **stated**.

### A sequence equality as a fact

**R5 · `assert hs == Heights(ops);`** changes the **context**. Equal length and equal entries are
facts about the entries; they do not make `hs` and `Heights(ops)` one term. The code's failed
call is about `hs`, but the ghost `AllFit(ops, Heights(ops))` is a `forall` over
`Fits(ops, Heights(ops), k)`, and the verifier never invents the `k` that breaks it: it needs
that term. The assert compares the two entry by entry, and afterwards they are one term, so every
fact about `hs`, the failed call included, is a fact about `Heights(ops)`. Placeholders as in
R4, with `hs` given equal to the heights entry by entry, and `!Fits(ops, hs, i)` given.

| Experiment | Verifier |
|---|---|
| probe `assert hs[i] == Heights(ops)[i];` | ✓ known |
| probe `assert !Fits(ops, Heights(ops), i);` | ✓ known |
| off R5 `assert hs == Heights(ops);` | ✗ postcondition `ensures !AllFit(ops, Heights(ops))` |

Both probes sit before the equality and are known there: entry facts are not the problem. The
second probe is the other fix: it names the witness term itself, and with it the postcondition
also verifies. The equality is the general one: it works for every later fact about `hs`.

### Worked combinations

**W1 · R4 + R5:** build the height table from the log, then reject when op `k` does not fit it
(`!ok ==> !AllFit(ops, Heights(ops))`). The loop has the two R4 invariants and builds each entry
from the previous one. After the loop, the R5 equality, so the failed call on `hs` is a fact about
`Heights(ops)`. Calling `Fits(ops, hs, k)` needs `|hs| == |ops|` (R1), which the length invariant
gives at the end of the loop.

| Experiment | Verifier |
|---|---|
| off W1 `invariant \|hs\| == i` | ✗ invariant maintained `invariant forall j :: 0 <= j < i ==> hs[j] == Height(ops, j)` · ✗ index `invariant forall j :: 0 <= j < i ==> hs[j] == Height(ops, j)` · ✗ index `hs := hs + [if i == 0 then 0 else Do(ops[i - 1], hs[i - 1])];` · ✗ assertion `assert hs == Heights(ops);` |
| off W1 `invariant forall j :: 0 <= j < i ==> hs[j] == Height(ops, j)` | ✗ assertion `assert hs == Heights(ops);` |
| off W1 `assert hs == Heights(ops);` | ✗ postcondition `ensures !ok ==> !AllFit(ops, Heights(ops))` |

The exercise is W1 with two changes. The ghost recursion `Fill` has one more case, a shipped
frame, that comes before the others, so the update reads `smt` too. And instead of one check,
a whole R2–R3 check loop follows the build, after the size and start tests (R1).

## Traps

- **Order of the tests.** Building uses `Fill` in an invariant, which needs `|smt| == |prog|`:
  without the size test first you get "function precondition could not be proved" on that
  invariant and on the sequence equality, and "index out of range" on `smt[pc]`. `m[0]` where the
  program may be empty is "index out of range"; in a chain of `||` tests, the emptiness test goes
  to the left of `m[0]`.
- **An update that is not `Fill`'s.** Ignoring `smt`, or testing `pc == 0` before the shipped
  frame (at pc 0 a shipped frame still wins), gives "this invariant could not be proved to be
  maintained by the loop" on the entry-by-entry invariant: the new entry is not `Fill`'s.
- **Calling the ghost function in the update.** Taking the previous frame from `Fill` instead of
  from `m` makes the new frame ghost: "ghost variables such as f are allowed only in specification
  contexts". The second R4 invariant is what says `m`'s previous entry is `Fill`'s.
- **No length invariant.** The previous frame `m[pc - 1]` and the entry-by-entry invariant are
  "index out of range", and the sequence equality after the loop "might not hold".
- **Skipping the sequence equality.** Every frame is `Fill`'s, yet the `return false` inside the
  check loop fails: "a postcondition could not be proved on this return path" on `ok <==> …`.
  `LocalOk` failed on `m`, and `WellTyped` speaks about `Full(prog, smt)`; the success path
  happens to verify without it, the rejection path does not.
- **Forgetting the start frame.** Without the `m[0]` test the checker accepts a table that ships
  a made-up frame at pc 0: the postcondition `ok <==> …` fails at the end.
- **A flag instead of a `return`.** Setting `ok` to true before the check loop and to false in the
  body lets the loop pass a failing pc: "this invariant could not be proved to be maintained by
  the loop" on the "every pc checked so far passed" invariant, and the postcondition `ok <==> …`
  at the end. (A flag that also stops the loop would need a different invariant; the `return` is
  simplest.)
- **`WellTyped` is ghost.** `ok := WellTyped(prog, m);` is rejected before verification ("a call
  to a ghost predicate is allowed only in specification contexts").
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| call a predicate that has a `requires` | test its `requires` first and `return` when it fails | R1 |
| read `m[0]` safely in a test chain | the emptiness test to its left: `\|p\| == 0 \|\| m[0] != …` | R1 |
| build `s` to match a ghost recursion `G` | `invariant \|s\| == i` and `invariant forall j :: 0 <= j < i ==> s[j] == G(j)` | R4 |
| the new entry | `G`'s body, case by case in `G`'s order, with `s[i - 1]` for `G(i - 1)` | R4 |
| facts about `s` that must count for the ghost table | `assert s == T;` once, after the loop | R5 |
| a witness for a ghost "all pass" predicate | the term itself, or an equality that makes it the code's term | R3, R5 |
| a loop that checks every item | `for i := 0 to n invariant forall j :: 0 <= j < i ==> P(j) { … }` | R2 |
| stop at the first failing item | `if !P(i) { return false; }` in the body | R3 |
| after the loop, everything passed | the R2 invariant at `i = n` | R2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
