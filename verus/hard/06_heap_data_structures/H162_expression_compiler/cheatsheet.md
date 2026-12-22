# H162 · Expression compiler to a stack machine: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there, and **Wn**
is **wn_…**. Toggle its step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `for` loops with `invariant`, `Vec` and
its view `v@`, enums and `match`, recursive `spec fn`, `proof fn` by induction with `decreases`,
`&mut` with `old`/`final`, sequence extensionality (`=~=`), `Box` data (M076), and that a `forall`
fact fires only at its trigger. **New here:** a recursive exec function over a borrowed `Box` enum
that writes into one `&mut Vec` (R1), unfolding a recursive spec function twice (R2), induction on a
function that peels the front of a list while the change is at the back (R3), claims quantified over a
start state and a `spec_fn` (R4, R5), and naming an old list with `let ghost` for a lemma call (R6).

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H162` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied on `run(c.push(i), st, env) == …` | one of the two cases of the induction is not proved | base case: two unfoldings (R2); step: the shape assert and the right start stack (R3) |
| postcondition not satisfied on `emitted(old(out)@, final(out)@, *e)` | nothing in `emit` proves the claim about runs | the `assert forall` with the lemma call (R4, W1) |
| assertion failed on an `assert forall … by { … }` | inside the block the claim was not proved for an arbitrary start and environment | the lemma call, on the list before the push (R6); if it is there, the formula of `emitted` is too weak or wrong for `Add` and `Mul`, or `Mul` emits `b`'s code before `a`'s (Traps) |
| postcondition not satisfied on `compile` | the contract of `emit` does not say what the run on the empty stack gives | the formula of `emitted` (R5) |
| recursive function must have a decreases clause | a recursive fn lost its `decreases` line; reported before verification | `decreases e` (R1), `decreases c.len()` (R3) |
| `datatype is opaque here` in the tree | the failed clause compares two sequences, and Verus cannot split it further | nothing: read the clause itself |
| `(errors above the tail; ./check -v shows everything)` | plain `./check verus H162` prints the last 25 lines of a failing run, and lists earlier errors by their headline and location only | read those headlines, or rerun as `./check -v verus H162`, which prints the whole output |
| note: automatically chose triggers for this expression … low confidence | information about a `forall`, not an error; plain `./check` hides these notes and says how many, `./check -v` and `tools/check-file` print them | nothing, or mark a term with `#[trigger]` |

In the trees Verus writes `code@` as `code.view()`, `a + b` on sequences as `a.add(b)`, `seq![]` as
`empty()`, and `seq![x]` as `empty().push(x)`. `old(out)` and `final(out)` of a `&mut` parameter are
`mut_ref_current(old(out))` and `mut_ref_future(old(out))`; `old(e)` is the parameter `e`.

---

## Part 1 · `compile`

Statement: an `Expr` is `Const(n)`, `Var(x)`, `Add(a, b)` or `Mul(a, b)`. `eval(e, env)` is its value
as an unbounded `int`, where `env: spec_fn(usize) -> int` (a mathematical function from variable
numbers to values) is the environment. A stack is a `Seq<int>` with its top at the end.
`step(i, st, env)` executes one instruction, and `run(code, st, env)` executes `code` from the front,
starting with the stack `st`. `compile(e)` returns code that, run on the empty stack in any
environment, leaves the one-value stack `seq![eval(*e, env)]`. The milestones are `lemma_run_snoc`
(one more instruction at the back is one more step at the end; "snoc" is the usual name for adding at
the back), `emitted` (the predicate you define) and `emit` (the recursive code generator).

The guide's objects, used as placeholders below: a robot at an integer position. A command
`Cmd` is `Go(k)` (forward by `k`), `Ride(b)` (bus `b`, forward by `line(b)`, for a map
`line: spec_fn(u8) -> int`) or `Flip` (from `p` to `-p`). `act(c, at, line)` obeys one command, and
`walk(cs, at, line)` obeys the list `cs` from the front, starting at `at`. A `Pile` is `Stone(w)` or
`Join(l, r)` with boxed `l`, `r`; `weights(p)` lists its weights from left to right.

### Recursing over a tree, writing into one Vec

**R1 · `fn f(p: &Pile, out: &mut Vec<u32>)` with `decreases p`** changes the **context** at each
recursive call: the caller learns only what `f`'s `ensures` say about `old(out)` and `final(out)`.
So the `ensures` must relate the two: what was there before is still there, and `p`'s part is added.
Then two calls chain, the second starting from what the first left. A contract that describes only
the added part is false after the first call (second probe). `match p` on a reference binds
references: `*w` is the number, and `l: &Box<Pile>` is passed to `f` as it is. Placeholders:
`p: &Pile`, `out: &mut Vec<u32>`.

| Experiment | Verifier |
|---|---|
| probe `assert(out@ == old(out)@ + weights(**l));` | ✓ known |
| probe `assert(out@ == weights(**l));` | ✗ unknown |
| off R1 `r1_weigh(r, out);` | ✗ postcondition `final(out)@ == old(out)@ + weights(*p)` |

### Unfolding a front-peeling function

**R2 · `reveal_with_fuel(walk, 2);`** changes the **context**: from this line on, `walk` unfolds two
levels instead of one. A one-command list needs both: one level obeys the command, the second sees
that the rest is empty. Placeholders: `c: Cmd`, the start `at`, the map `line`.

| Experiment | Verifier |
|---|---|
| off R2 `reveal_with_fuel(walk, 2);` | ✗ postcondition `walk(seq![c], at, line) == act(c, at, line)` |

**R3 · induction with the start generalized** changes the **context** in two ways. `walk` peels the
first command, but `b` is added at the back. (1) `(a + b).drop_first() =~= a.drop_first() + b` says
that the longer list without its first command is again a list of the same shape; the verifier does
not see that by itself. (2) The recursive call gives the claim for the shorter list, and it must be
taken at the start that the first command leaves, `act(a[0], at, line)`. The start is a parameter of
the lemma, so the call may change it. The hypothesis at the old start `at` is useless (second
probe). When `a` is empty, nothing is needed (first probe). Placeholders: `a b: Seq<Cmd>`.

| Experiment | Verifier |
|---|---|
| probe `assert(a + b == b);` | ✓ known |
| off R3 `assert((a + b).drop_first() =~= a.drop_first() + b);` | ✗ postcondition `walk(a + b, at, line) == walk(b, walk(a, at, line), line)` |
| probe `r3_append(a.drop_first(), b, at, line); assert(walk(a + b, at, line) == walk(b, walk(a, at, line), line));` | ✗ unknown |
| off R3 `r3_append(a.drop_first(), b, act(a[0], at, line), line);` | ✗ postcondition `walk(a + b, at, line) == walk(b, walk(a, at, line), line)` |

In `lemma_run_snoc` the change at the back is one `push`, not a whole second list.

### Claims about every run

**R4 · `assert forall|at: int, line: spec_fn(u8) -> int| F by { … }`** changes the **context**: it
proves `F` for an arbitrary start and an arbitrary map, and afterwards the `forall` is known. A
`spec_fn` is a value, so it can be quantified over like an `int`. A step that depends on the start or
the map goes inside the block, where the block's own `at` and `line` exist. Placeholders: `out`, the
two-command list `Go(5)`, `Ride(2)`.

| Experiment | Verifier |
|---|---|
| off R4 `reveal_with_fuel(walk, 3);` | ✗ assertion `assert forall\|at: int, line: spec_fn(u8) -> int\| #[trigger] walk(out@, at, line) == at + 5 + line(2) by {` |

**R5 · the strength of a claim is what it quantifies over.** A `forall` over starts and maps in a
`requires`, or in the `ensures` of a function you called, is a fact in the **context** that fires at
its trigger, for whichever start and map you mention (first row). The same claim about start `0`
only is known at `0`, and says nothing about a robot that is already somewhere else (last two rows).
Placeholders: a list `cs`, a map `m`.

| Experiment | Verifier |
|---|---|
| probe `assert(walk(cs, 7, m) == 12 + m(2));` | ✓ known |
| probe `assert(walk(cs, 0, m) == 5 + m(2));` | ✓ known |
| probe `assert(walk(cs, 9, m) == 14 + m(2));` | ✗ unknown |

`compile`'s contract is like the claim about start `0`: it speaks of the empty stack only. In
`Add(a, b)` the code of `b` runs on a stack that already holds a value.

### The list before a push

**R6 · `let ghost before = out@;`** changes the **context**: it names the list as it is now, for
proof code. After `out.push(…)`, `out@` is the longer list, and `before` still means the old one. The
lemma takes the old list as its argument, so it needs the name. Here `r3_append` splits the walk of
`before + seq![Cmd::Flip]`, and `r2_one` obeys the last command. Placeholders: `out`, a ghost start
`at` and a ghost map `m`.

| Experiment | Verifier |
|---|---|
| off R6 `assert(out@ =~= before + seq![Cmd::Flip]);` | ✗ postcondition `walk(final(out)@, at, m) == -walk(old(out)@, at, m)` |
| off R6 `r3_append(before, seq![Cmd::Flip], at, m);` | ✗ postcondition `walk(final(out)@, at, m) == -walk(old(out)@, at, m)` |
| off R6 `r2_one(Cmd::Flip, walk(before, at, m), m);` | ✗ postcondition `walk(final(out)@, at, m) == -walk(old(out)@, at, m)` |
| probe `assert(walk(out@, at, m) == -walk(out@, at, m));` | ✗ unknown |

The last probe is the claim written without the name: `out@` on both sides is the new list.

### Worked combination

**W1 · R2 + R3 + R4 + R6:** a loop that pushes `Go(2)` `n` times. The invariant is a claim for every
start and every map. Each pass names the list, pushes one command, and re-proves the claim with one
`assert forall`; its block calls the lemmas at the block's `at` and `line`. The old invariant fires
by itself at `walk(before, at, line)`.

| Experiment | Verifier |
|---|---|
| off W1 `forall\|at: int, line: spec_fn(u8) -> int\| #[trigger] walk(out@, at, line) == at + 2 * i,` | ✗ assertion `assert forall\|at: int, line: spec_fn(u8) -> int\| #[trigger] walk(out@, at, line) == at + 2 * (i + 1) by {` · ✗ postcondition `forall\|at: int, line: spec_fn(u8) -> int\| #[trigger] walk(out@, at, line) == at + 2 * n` |
| off W1 `assert(out@ =~= before + seq![Cmd::Go(2)]);` | ✗ assertion `assert forall\|at: int, line: spec_fn(u8) -> int\| #[trigger] walk(out@, at, line) == at + 2 * (i + 1) by {` |
| off W1 `r3_append(before, seq![Cmd::Go(2)], at, line);` | ✗ assertion `assert forall\|at: int, line: spec_fn(u8) -> int\| #[trigger] walk(out@, at, line) == at + 2 * (i + 1) by {` |
| off W1 `r2_one(Cmd::Go(2), walk(before, at, line), line);` | ✗ assertion `assert forall\|at: int, line: spec_fn(u8) -> int\| #[trigger] walk(out@, at, line) == at + 2 * (i + 1) by {` |

`emit` differs from this loop in one way: before its own push, two recursive calls (R1) have already
extended the list, and what they did is known only through `emitted`.

## Traps

- **The empty-stack claim is not inductive.** "Running the new code on `seq![]` leaves `[value]`" is
  what `compile` promises, but it is useless for the second operand (R5). With that as `emitted`, the
  `assert forall` in `emit` fails.
- **`emitted` must mention `before`.** `out` already holds code when `emit` is called (R1), so the
  run of `after` can only be described relative to the run of `before`.
- **Do not call the lemma on `out@.drop_last()`** after the push: the `assert forall` then fails.
  Name the list before the push instead (R6).
- **The order of the operands is not fixed by the contract.** `b`'s code before `a`'s is also correct,
  because `+` and `*` on values commute. For `Add` it verifies as it is. For `Mul` the `assert forall`
  in `emit` fails ("assertion failed"): the verifier does not turn the product around by itself here.
  Say so in the block, after the lemma call:
  `assert(forall|x: int, y: int| #[trigger] (x * y) == y * x);`. Postfix order (`a`, `b`, operator)
  needs no such step; it is the convention, and the one that would also be right for a subtraction.
- **`match e` on a `&Expr` binds references:** write `Instr::Push(*n)` and `Instr::Load(*x)`, and pass
  `a` (a `&Box<Expr>`) to `emit` as it is. `Instr::Push(n)` is rustc error E0308, "mismatched types".
- **Spec functions take an `Expr`, `emit` a `&Expr`.** For `e: &Expr`, write `eval(*e, env)` and
  `emitted(…, *e)`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| recurse over a tree, append to one Vec | `fn f(p: &T, out: &mut Vec<U>) ensures …old(out)@…final(out)@… decreases p` | R1 |
| the value of a one-element list | `reveal_with_fuel(walk, 2);` | R2 |
| peel the front when the change is at the back | `assert((a + b).drop_first() =~= a.drop_first() + b);` | R3 |
| the hypothesis at another start | `lemma(a.drop_first(), b, act(a[0], at, line), line);` | R3 |
| a claim for every start and every map | `assert forall\|at: int, line: spec_fn(u8) -> int\| #[trigger] walk(out@, at, line) == … by { … }` | R4 |
| use such a claim | mention `walk(cs, start, m)` at the start and map you need | R5 |
| speak of the list before a push | `let ghost before = out@;` | R6 |
| push, then re-prove a claim about all runs | snapshot, push, `assert forall … by { lemma(before, …) }` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
