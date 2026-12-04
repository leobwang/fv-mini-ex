# H055 · Compiling conditionals with jumps: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: datatypes, recursive functions, lemmas, `requires`/`ensures`,
sequences, concatenation `s + t` and slices; structural induction with a lemma call per subterm,
and generalizing an induction hypothesis (H054, the stack compiler without jumps). **New here:**
a semantics driven by a **program counter** `pc` (the position of the next instruction), forward
jumps with relative offsets, **code in context** (a block of code sitting somewhere inside a
bigger program, the predicate `At`), reading one element out of a `forall` by naming its
**trigger** (the term the verifier instantiates it on), the `forall` statement, and equality of a
sequence passed as a function argument.

A **stack machine** runs instructions that change a stack of numbers (a `seq<int>`, top = last
element). `Exec(code, pc, st, env)` runs from position `pc` until `pc >= |code|`. A jump at
position `q` with offset `off` goes to `q + 1 + off`, so `off` counts the instructions it skips.
`JmpIfNZ(off)` pops the top and jumps only when that value is non-zero; `Jmp(off)` always jumps.
An instruction that finds too few values stops the run, and `Exec` returns the stack as it is.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny H055` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | in that case or branch of the proof, what the verifier knows does not give the `ensures` | the missing hypothesis (a lemma call at the right pc and stack), an `AtOne` call for the instruction there, or the stack fact (R4) |
| a precondition for this call could not be proved (+ related locations: the `requires`, and "this proposition could not be proved" at the `forall` inside `At`) | the call needs `At(code, q, c)` for a piece `c` the verifier does not know is there | the `AtSplit` call that gives that piece |
| possible violation of postcondition of forall statement | the body of a `forall i \| … ensures …` statement does not prove its `ensures` for an arbitrary `i` | an index fact inside the body (R2) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it; in a test of `Compile`, a wrong offset |
| cannot prove termination; try supplying a decreases clause | a lemma calls itself on the same `e` | call it on a subterm (`a`, `b`, `c`, `t`, `f`) |

---

## Part 1 · `Compile`

Statement: `Compile(e)` is the stack-machine code for `e`. `Const`, `Var`, `Add` and `Sub` are
compiled in postfix order, as `Add` and `Mul` are in H054 (the code of `a`, the code of `b`, then
`IAdd` or `ISub`). `IfZero(c, t, f)` needs jumps: no instruction picks between two values. Lay it out as *code of c · JmpIfNZ · code of t · Jmp · code of f* and count the
offsets.

### A function on a program counter

**R3 · unfolding a pc-driven function** changes the **context**. Where the instruction at
position `i` is known, `Go(p, i, r)` (the guide's one-register machine) unfolds by itself, one
command at a time, and a hop at `i` lands at `i + 1 + off`. That is how to count an offset: to
skip a block of `n` commands, a hop at `q` needs `off = n`. Where the command is known only
through `Inside` (the guide's version of `At`), it is not known at all until a lemma reads it
out. `R1_first(p, i, x)` is that lemma (entry R1, in Part 2 below; here it is used as a black
box): from `Inside(p, i, [x])` it gives `p[i] == x`. The call `R1_first(p, i, Inc(k));` supplies
`p[i]`, and the unfolding follows. Placeholders:
`p: seq<Cmd>`, `i: nat`, `r k: int`, `off: nat`.

| Experiment | Verifier |
|---|---|
| probe `assert Go(p, i, r) == Go(p, i + 1, r + k);` | ✓ known |
| probe `assert r + k > 0 ==> Go(p, i, r) == Go(p, i + 2 + off, r + k);` | ✓ known |
| probe `assert p[i] == Inc(k);` | ✗ unknown |
| off R3 `R1_first(p, i, Inc(k));` | ✗ postcondition `ensures Go(p, i, r) == Go(p, i + 1, r + k)` |

For `Compile`, count the instructions each jump skips. `JmpIfNZ` must skip the code of `t` and
the `Jmp` after it; the `Jmp` must skip the code of `f`. Two tests in a lemma of your own with a
parameter `env: string -> int`:
`assert Compile(IfZero(Const(0), Const(5), Const(7))) == [Push(0), JmpIfNZ(2), Push(5), Jmp(1), Push(7)];`
(the layout) and
`assert Exec(Compile(IfZero(Const(1), Const(5), Const(7))), 0, [], env) == [7];`
(a run where `JmpIfNZ` jumps). Both verify for a correct `Compile`; with `JmpIfNZ` one short or
`t` and `f` swapped, both fail with "assertion might not hold" (measured).

## Part 2 · `CompileCorrect`

Statement: for every expression `e` and environment `env` (a function `string -> int` giving
each variable name its value), `Exec(Compile(e), 0, [], env) == [Eval(e, env)]`. The milestones
come first: `AtOne` and `AtSplit` (reading and splitting code in context), then `CompileAt`
(what `Compile(e)` does wherever it sits, on any stack). `At(code, pc, c)` is given: `c` sits
inside `code` from position `pc` on.

### Reading one instruction out of a block

**R1 · `assert p[i] == [x][0];`** changes the **context**. `Inside(p, i, c)` (the exercise's
`At`) ends in `forall j :: 0 <= j < |c| ==> p[i + j] == c[j]`. The verifier uses a `forall` fact
only at its **trigger**: a term, picked by Dafny, that must occur in the proof for the fact to be
instantiated. Dafny never picks a term with arithmetic on the bound variable, so the trigger is
not `p[i + j]` but the block's element `c[j]` (`dafny verify --show-hints` prints
`Selected triggers: {c[j]}`). The assert therefore names `[x][0]`: the `forall` gives
`p[i + 0] == [x][0]`, and the verifier evaluates `[x][0]` to `x`. Naming only the tape term,
`p[i + 0]` or `p[i + 1]`, gives nothing (the probes). For index 1 the assert is
`p[i + 1] == [x, y][1]`. Placeholders: `p: seq<Cmd>`, `i: nat`, `x y: Cmd`.

| Experiment | Verifier |
|---|---|
| probe `assert p[i + 1] == y;` | ✗ unknown |
| off R1 `assert p[i + 1] == [x, y][1];` | ✗ postcondition `ensures i + 1 < \|p\| && p[i + 1] == y` |
| probe `assert p[i + 0] == x;` | ✗ unknown |
| off R1 `assert p[i] == [x][0];` | ✗ postcondition `ensures i < \|p\| && p[i] == x` |

The probes sit before the steps. Each names the tape position the `forall` speaks of, written
exactly as in `Inside`, and still fails: without a term `[x, y][j]` or `[x][j]` in the proof the
`forall` is never instantiated.

### Splitting a block

**R2 · `assert forall …` and the `forall` statement** change the **context**. `Inside(p, i, c1 + c2)`
gives `Inside(p, i, c1)` once the verifier knows, for every index `j` of `c1`, that
`(c1 + c2)[j] == c1[j]`: one `assert forall` states that for all of them. The back half needs a
fact at a shifted index, `|c1| + j`, so it is proved with a **forall statement**
`forall j | 0 <= j < |c2| ensures p[i + |c1| + j] == c2[j] { … }`: the body proves the `ensures`
for an arbitrary `j`, here with one assert `(c1 + c2)[|c1| + j] == c2[j]`. It names the element
of the bigger block at index `|c1| + j`, the trigger of `Inside(p, i, c1 + c2)`'s `forall` (R1),
which then gives `p[i + (|c1| + j)] == (c1 + c2)[|c1| + j]`. Afterwards the whole `forall` is
known. Placeholders:
`c1 c2: seq<Cmd>`.

| Experiment | Verifier |
|---|---|
| probe `assert \|c1\| > 0 ==> (c1 + c2)[0] == c1[0];` | ✓ known |
| off R2 `assert forall j :: 0 <= j < \|c1\| ==> (c1 + c2)[j] == c1[j];` | ✗ postcondition `ensures Inside(p, i, c1)` |
| off R2 `assert (c1 + c2)[\|c1\| + j] == c2[j];` | ✗ forall postcondition `ensures p[i + \|c1\| + j] == c2[j]` |

The probe: one index of a concatenation is known by itself; the `forall` over all of them is
not. Without the first step the error also has a related location, "this proposition could not
be proved", at the `forall` in `Inside`'s body.

### A sequence as a function argument

**R4 · `assert u[..|u| - 2] == s;`** changes the **context**. To prove `g(X) == g(Y)` the
verifier needs `X == Y`, and for two sequences built in different ways it does not compare them
element by element unless an assert asks. In the exercise `g` is `Exec(code, q, ·, env)`, and the
stack after `IAdd` is `s2[..|s2| - 2] + [ … ]` for `s2 = st + [va] + [vb]`; the fact that matters
is that `s2` minus its top two is `st`. Placeholders: `s: seq<int>`, `x y: int`,
`g: seq<int> -> int` (any function of a list), `Merge` (replaces the top two by their product).

| Experiment | Verifier |
|---|---|
| probe `assert u[\|u\| - 2] == x;` | ✓ known |
| off R4 `assert u[..\|u\| - 2] == s;` | ✗ postcondition `ensures g(Merge(s + [x] + [y])) == g(s + [x * y])` |

One element of `u` is known by itself (the probe); the prefix, a whole sequence, is not. In the
exercise, `JmpIfNZ`'s one-element pop needs no such step (measured on the solution); the
two-element pop of `IAdd` and `ISub` does.

### Worked combinations

**W1 · R1 + R2 + R3 and induction: a block in context.** `Go(Emit(t), 0, r) == r + Total(t)`
(`Emit(t)` is one `Inc(key)` per node, in order; `Total(t)` the sum of the keys) cannot be proved
by induction as stated: the block of a subtree runs in the middle of the tape, at another
position and with another register. So prove it for `Emit(t)` sitting **anywhere in any tape**:
`Inside(p, i, Emit(t)) ==> Go(p, i, r) == Go(p, i + |Emit(t)|, r + Total(t))`. In the `Node`
case, split `Emit(l) + [Inc(k)] + Emit(rt)` from the right (R2 at `(Emit(l) + [Inc(k)], Emit(rt))`,
then at `(Emit(l), [Inc(k)])`), read the middle command (R1), and use the hypothesis for `l` at
`(i, r)` and for `rt` one position after the middle command, with the register the left part
leaves. Then the particular case is one call with `p = Emit(t)`, `i = 0`. `CompileAt` is this
lemma with a stack instead of a register; `CompileCorrect` is `W1_alone`.

| Experiment | Verifier |
|---|---|
| off W1 `R2_front(p, i, Emit(l) + [Inc(k)], Emit(rt));` | ✗ precondition `R2_front(p, i, Emit(l), [Inc(k)]);` |
| off W1 `R2_back(p, i, Emit(l) + [Inc(k)], Emit(rt));` | ✗ precondition `W1_emit(rt, p, i + \|Emit(l)\| + 1, r + Total(l) + k);` |
| off W1 `R2_front(p, i, Emit(l), [Inc(k)]);` | ✗ precondition `W1_emit(l, p, i, r);` |
| off W1 `R2_back(p, i, Emit(l), [Inc(k)]);` | ✗ precondition `R1_first(p, i + \|Emit(l)\|, Inc(k));` |
| off W1 `R1_first(p, i + \|Emit(l)\|, Inc(k));` | ✗ postcondition `ensures Go(p, i, r) == Go(p, i + \|Emit(t)\|, r + Total(t))` |
| off W1 `W1_emit(l, p, i, r);` | ✗ postcondition `ensures Go(p, i, r) == Go(p, i + \|Emit(t)\|, r + Total(t))` |
| off W1 `W1_emit(rt, p, i + \|Emit(l)\| + 1, r + Total(l) + k);` | ✗ postcondition `ensures Go(p, i, r) == Go(p, i + \|Emit(t)\|, r + Total(t))` |
| off W1 `W1_emit(t, Emit(t), 0, r);` | ✗ postcondition `ensures Go(Emit(t), 0, r) == r + Total(t)` |

A missing split shows up as the precondition of the next call that needs the piece it gave.
`W1_emit` carries `{:induction false}`, so its recursive calls are steps; `CompileAt` in the
exercise needs its recursive calls anyway (Dafny's automatic induction does not supply them).

**W2 · W1 behind a conditional hop.** The block `[HopIfPos(|Emit(t)|)] + Emit(t)` skips the
tree's commands when `r > 0` and runs them otherwise; both paths end just after the block. Split
it (R2), read the hop (R1), and on the path that runs the tree's block use W1 one position after
the hop. The `if` follows the branch the machine takes. The exercise's `IfZero` case has two
blocks behind its jumps: the hypothesis for `t` just after `JmpIfNZ`, the one for `f` just after
the `Jmp`.

| Experiment | Verifier |
|---|---|
| off W2 `R2_front(p, i, [HopIfPos(\|Emit(t)\|)], Emit(t));` | ✗ precondition `R1_first(p, i, HopIfPos(\|Emit(t)\|));` |
| off W2 `R2_back(p, i, [HopIfPos(\|Emit(t)\|)], Emit(t));` | ✗ precondition `W1_emit(t, p, i + 1, r);` |
| off W2 `R1_first(p, i, HopIfPos(\|Emit(t)\|));` | ✗ postcondition `ensures Go(p, i, r) == Go(p, i + 1 + \|Emit(t)\|, if r > 0 then r else r + Total(t))` |
| off W2 `W1_emit(t, p, i + 1, r);` | ✗ postcondition `ensures Go(p, i, r) == Go(p, i + 1 + \|Emit(t)\|, if r > 0 then r else r + Total(t))` |

## Traps

- **The whole-program statement is too weak for induction.** `CompileCorrect` speaks of pc 0 and
  the empty stack, but the code of a subterm runs in the middle of the program on a bigger stack.
  Prove `CompileAt` (W1's shape) for any code containing `Compile(e)` at any `pc`, and any stack.
- **Offsets count skipped instructions.** A jump at `q` lands at `q + 1 + off`. `JmpIfNZ` skips
  the code of `t` **and** the `Jmp`: `|Compile(t)| + 1`. One short lands on the `Jmp`, which then
  skips `f`; the step-3 test of the SKELETON fails with "assertion might not hold".
- **Which branch falls through.** `JmpIfNZ` jumps on a non-zero value, so falling through means
  `c` was 0: the code of `t` comes first. Swapping `t` and `f` fails the same test.
- **Name the block's element, not the code position.** `At`'s `forall` is triggered by `c[i]`,
  never by `code[pc + i]` (arithmetic on the bound variable is never a trigger). In `AtOne`,
  `assert code[pc + 0] == x;` fails; `assert code[pc] == [x][0];` works, because it mentions
  `[x][0]` (R1). The same holds in `AtSplit`: the index fact names `(c1 + c2)[|c1| + i]`.
- **Peel concatenations from the right.** `cc + [J] + ct + [K] + cf` is parsed as
  `(((cc + [J]) + ct) + [K]) + cf`; `AtSplit` at `(everything before the last piece, the last
  piece)`, four times. A missing split shows up as "a precondition for this call could not be
  proved" at the next call that needs its piece.
- **Sequences as arguments are not compared by themselves** (R4). The two-element pop after
  `IAdd`/`ISub` needs `assert s2[..|s2| - 2] == st;`; `JmpIfNZ`'s pop does not.
- **Underflow never happens in a proof about `Compile`**: `CompileAt` pushes exactly one value,
  so each operator finds its two operands. The halting rule only matters for code that is not
  `Compile`'s output.
- **No `{:induction false}` in the exercise.** `CompileCorrect` fails with an empty body even
  with a correct `Compile` (its induction needs the generalization), so it needs no attribute.
  The guide's `W1_emit` carries one so that its recursive calls are steps.
- **Call the lemma on subterms only.** `CompileAt(e, …)` inside `CompileAt` gives "cannot prove
  termination; try supplying a decreases clause".
- **The `if` in the `IfZero` case is optional.** Calling the hypotheses for `t` and `f` both,
  unconditionally, also verifies (their `At` preconditions hold on both paths); the `if` just
  mirrors the jump.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with
  what it knows. Look for the missing fact.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a jump that skips `n` instructions | offset `n` (lands at `q + 1 + n`) | R3 |
| compile a conditional | `cc + [JmpIfNZ(\|ct\| + 1)] + ct + [Jmp(\|cf\|)] + cf` | R3 |
| test `Compile` on a value | `assert Compile(IfZero(Const(0), Const(5), Const(7))) == [Push(0), JmpIfNZ(2), Push(5), Jmp(1), Push(7)];` in a lemma | R3 |
| test a run of `Compile`'s code | `assert Exec(Compile(IfZero(Const(1), Const(5), Const(7))), 0, [], env) == [7];` | R3 |
| the instruction at the start of a block | `assert code[pc] == [x][0];` (name the block's element) | R1 |
| the instruction at offset 1 | `assert p[i + 1] == [x, y][1];` | R1 |
| the front of a split block | `assert forall j :: 0 <= j < \|c1\| ==> (c1 + c2)[j] == c1[j];` | R2 |
| the back of a split block | `forall j \| 0 <= j < \|c2\| ensures … { assert (c1 + c2)[\|c1\| + j] == c2[j]; }` | R2 |
| a stack after a two-element pop | `var s2 := st + [va] + [vb]; assert s2[..\|s2\| - 2] == st;` | R4 |
| a block in context | prove it for any `p`, `i`, register/stack; `Inside(p, i, Emit(t))` as `requires` | W1 |
| split `a + b + c` | split at `(a + b, c)`, then at `(a, b)` | W1 |
| hypotheses at other positions | `L(l, p, i, r); L(rt, p, i + \|Emit(l)\| + 1, r + …);` | W1 |
| the whole program | one call with the block = the program, at position 0 | W1 |
| a conditional jump | split on the tested value; the hypothesis for the block that runs | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
