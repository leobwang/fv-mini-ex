# M179 · Dynamic taint tracking is sound: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: datatypes and `match`, ghost functions, lemmas with
`requires`/`ensures`, sequences and slices, and a front-to-back fold over a sequence (M172's
`Resolve`/`Replay`). **New here:** a lemma about **two** runs (a relational, or 2-safety, property),
proved by induction from two related states; generalizing a same-start statement to that lemma;
`decreases` on a lemma whose leading parameters change; a relation with a guarded conjunct and an
"agree where unmarked" forall; datatype updates `s.(f := e)` and sequence updates `s[d := v]`.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M179` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | the lemma's body does not give its `ensures` | the lemma call that supplies it (R1, R2), or a relation conjunct that carries the fact (R4) |
| a precondition for this call could not be proved (+ related locations: the `requires`, and the conjunct of the relation that failed) | the two stepped states are not known to be related | strengthen the relation so one step keeps it: the conjunct pointed at needs another conjunct's help (R3, R4) |
| cannot prove termination; try supplying a decreases clause | the default measure of a lemma is its parameters in order, and the first ones (the states) change in the recursive call | `decreases \|ops\|` (the length of the program) (R1) |
| index out of range | a predicate indexes `a[k]` with no length fact for `a` | put the lengths in the predicate, before the forall (R3) |
| function precondition could not be proved | a call `Run(s, …)` or `Exec(s, …)` with `Wf(s)` not known | the well-formed conjunct in the relation (R3) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `TaintSound`

Statement: dynamic taint tracking, as in TaintCheck (Newsome & Song, 2005). The machine has
`NRegs = 4` registers (`Reg` = 0..3). A state `St` holds `val` (each
register's value), `taint` (each register's taint bit: true when the value was derived from
untrusted input), `out` (what was written so far) and `ok` (false once a tainted value reached the
sink). `Wf(s)` says `val` and `taint` have `NRegs` entries. `Exec(s, ins, x)` runs one instruction;
`x` is the untrusted value a `Src` reads. `Add` taints its result when either operand is tainted,
`Mov` copies value and taint, `Const` clears the taint. `Out a` appends `val[a]` to `out` in every
case, and clears `ok` when `a` is tainted: the write happened, and the monitor rejects the run.
`Run(s, p, inp)` runs the straight-line program `p` front to back, `inp[j]` being the value
instruction `j` reads if it is a `Src`. The attacker picks every untrusted value, so `i1` and `i2`
are arbitrary. TaintSound says: from one start `s`, if both runs end with `ok`, their outputs are
equal. The `ok` hypothesis matters: for `p = [Src(0), Out(0)]` the two outputs are
`s.out + [i1[0]]` and `s.out + [i2[0]]`, and both runs end with `ok` false. Only explicit flows
exist (a value reaches a register by being copied or computed from another), since there are no
branches. An implicit flow leaks through **which** branch runs, e.g. writing a constant only when
a tainted value is 0. H108 handles those with a pc label: a taint attached to the program counter
while it runs a branch chosen by tainted data, added to everything written there. The relation
and the helper lemma go **outside** the spec region.

### The induction over two runs

**R1 · a two-run lemma proved by induction** changes the **context** at its recursive call.
Calling the lemma on the rest of the program, from the two states after one step (each run with
its own input), gives its `ensures` for the rest; once the fold unfolds one step, that is the
`ensures` for the whole program. The call's `requires` must hold of the two **stepped** states.
The first parameters (the states) change in the call, so Dafny's default measure (all parameters,
in order) does not decrease: write `decreases |ops|`. `{:induction false}` on the guide's lemma
turns off Dafny's automatic induction, which would otherwise supply the call (the probe lemma
`R1_Auto` verifies with an empty body). Placeholders: `Op = Skip | Undo | Push(v) | Read` with
`Do`/`Replay` as in M172, `Read` pushing the outside value; two runs on inputs `xs`, `ys`; the
relation is "equal lengths".

| Experiment | Verifier |
|---|---|
| off R1 `decreases \|ops\|` | ✗ termination `R1_LenRun(Do(st1, ops[0], xs[0]), Do(st2, ops[0], ys[0]), ops[1..], xs[1..], ys[1..]);` |
| probe `assert \|Do(st1, ops[0], xs[0])\| == \|Do(st2, ops[0], ys[0])\|;` | ✓ known |
| off R1 `R1_LenRun(Do(st1, ops[0], xs[0]), Do(st2, ops[0], ys[0]), ops[1..], xs[1..], ys[1..]);` | ✗ postcondition `ensures \|Replay(st1, ops, xs)\| == \|Replay(st2, ops, ys)\|` |
| probe `lemma R1_Auto(st1: seq<int>, st2: seq<int>, ops: seq<Op>, xs: seq<int>, ys: seq<int>) requires \|st1\| == \|st2\| && \|xs\| == \|ops\| && \|ys\| == \|ops\| ensures \|Replay(st1, ops, xs)\| == \|Replay(st2, ops, ys)\| decreases \|ops\| { }` | ✓ known |

**R2 · generalizing a same-start statement** changes the **goal**. "Two runs from one start
agree" is not an induction hypothesis for itself: after one `Read` the two stacks differ (the
probe), so the rest of the two runs starts from two states, not one. Prove the statement for two
**related** starts (R1's lemma), then the same-start statement is one call with the start as both
states: the relation holds of `(st, st)` with no help. This is how every 2-safety property
(noninterference, taint soundness) is proved. Placeholders as in R1.

| Experiment | Verifier |
|---|---|
| probe `assert Do(st, ops[0], xs[0]) == Do(st, ops[0], ys[0]);` | ✗ unknown |
| off R2 `R1_LenRun(st, st, ops, xs, ys);` | ✗ postcondition `ensures \|Replay(st, ops, xs)\| == \|Replay(st, ops, ys)\|` |

### The relation

**R3 · an "agree where unmarked" relation** `forall k :: 0 <= k < |h| && !h[k] ==> a[k] == b[k]`
changes the **goal list**: every index in a predicate must be in range, so the predicate needs the
lengths of `a` and `b` before the forall (the step). With them, a write keeps the relation with no
help: writing two different values marks the position (`h[d := true]`), and writing one value to
both may unmark it (`h[d := false]`). Writing two different values without marking breaks it (the
first probe). `s[d := v]` is `s` with position `d` replaced: `s[d := v][d] == v` is known, and
`s[d := v][k] == s[k]` only where `k != d` is known. Placeholders: `a b: seq<int>`, marks
`h: seq<bool>`, a position `d`, values `x`, `y`.

| Experiment | Verifier |
|---|---|
| off R3 `&& \|a\| == \|h\| && \|b\| == \|h\|` | ✗ index `&& forall k :: 0 <= k < \|h\| && !h[k] ==> a[k] == b[k]` · ✗ index `ensures SameOff(a[d := x], b[d := y], h[d := true])` · ✗ postcondition `ensures SameOff(a[d := x], b[d := y], h[d := true])` · ✗ postcondition `ensures SameOff(a[d := x], b[d := x], h[d := false])` |
| probe `ensures SameOff(a[d := x], b[d := y], h)` | ✗ postcondition `ensures SameOff(a[d := x], b[d := y], h)` |
| probe `assert a[d := x][d] == x;` | ✓ known |
| probe `assert a[d := x][0] == a[0];` | ✗ unknown |

**R4 · a guarded conjunct** `l1.f ==> l1.o == l2.o` changes the **context**: the two logs are
known equal only while run 1 has printed nothing bad. Once a bad item is printed, the two runs may
print different values, but the flag falls with it, so the guarded form is kept by every step while
the plain equality is not (the probe). Placeholders: `Log(o, f)` with `Emit(l, x, bad)` appending
`x` to `o` and clearing `f` when `bad`; the two runs print `x` and `y`, equal unless `bad`.

| Experiment | Verifier |
|---|---|
| off R4 `requires l1.f ==> l1.o == l2.o` | ✗ postcondition `ensures Emit(l1, x, bad).f ==> Emit(l1, x, bad).o == Emit(l2, y, bad).o` |
| probe `ensures Emit(l1, x, bad).o == Emit(l2, y, bad).o` | ✗ postcondition `ensures Emit(l1, x, bad).o == Emit(l2, y, bad).o` |

**R5 · a datatype update** `l.(o := e)` changes the **context**: it is `l` with the field `o`
replaced by `e` and every other field unchanged. The verifier knows both by itself, so a step
function built from updates (`Emit` here, `Exec` in the exercise) unfolds with no help. It knows
nothing more: the updated value is not the old one. Placeholders: `l: Log`, `x: int`.

| Experiment | Verifier |
|---|---|
| probe `assert l.(o := l.o + [x]).o == l.o + [x];` | ✓ known |
| probe `assert l.(o := l.o + [x]).f == l.f;` | ✓ known |
| probe `assert Emit(l, x, true) == Log(l.o + [x], false);` | ✓ known |
| probe `assert l.(o := l.o + [x]) == l;` | ✗ unknown |

### Worked combinations

**W1 · R1 + R2 + R4 + R5:** a one-cell machine `Box(v, hid, o, f)`: `Load k` puts `k` in the cell
(unhidden), `Input` puts the outside value there (hidden), `Double` doubles it, `Print` appends
the cell to `o` and clears `f` when the cell is hidden. Two runs of `Go` from one start with any
two inputs: if both end with `f`, their printouts are equal. The relation has one conjunct per
role: the printouts are equal while run 1 is clean (R4), and an unhidden cell holds the same value
in both runs. Then the two-run lemma from related starts by induction (R1), and the one-start
statement as one call (R2).

| Experiment | Verifier |
|---|---|
| off W1 `&& (b1.f ==> b1.o == b2.o)` | ✗ postcondition `ensures Go(b, cs, xs).f && Go(b, cs, ys).f ==> Go(b, cs, xs).o == Go(b, cs, ys).o` |
| off W1 `&& (!b1.hid ==> b1.v == b2.v)` | ✗ precondition `&& (b1.f ==> b1.o == b2.o)` |
| off W1 `W1_RelRun(Act(b1, cs[0], xs[0]), Act(b2, cs[0], ys[0]), cs[1..], xs[1..], ys[1..]);` | ✗ postcondition `&& (b1.f ==> b1.o == b2.o)` · ✗ postcondition `&& (!b1.hid ==> b1.v == b2.v)` |
| probe `assert W1_Rel(b, b);` | ✓ known |
| off W1 `W1_RelRun(b, b, cs, xs, ys);` | ✗ postcondition `ensures Go(b, cs, xs).f && Go(b, cs, ys).f ==> Go(b, cs, xs).o == Go(b, cs, ys).o` |

The second row is the point of the relation: without "unhidden cells agree", a `Print` of an
unhidden cell may append different values, so the output conjunct is not kept (the error points at
it, not at the missing conjunct). The exercise is W1 with a bank of four registers instead of one
cell: the "unhidden cell" conjunct becomes a forall over register numbers guarded by the taint
bit, which needs the well-formed lengths first (R3).

## Traps

- **`{:induction false}` on TaintSound.** Dafny's own induction on `p` cannot prove the
  same-start statement (its hypothesis is too weak, R2), and with a wrong relation in scope (one
  missing the output conjunct, say) it runs out of resources trying, instead of reporting "a
  postcondition could not be proved on this return path". The attribute keeps that plain error.
  On the helper it is optional. Without it, automatic induction supplies the recursive call, so
  an empty body with the decreases verifies. With it (as in the solution and W1), an empty body
  gives "a postcondition could not be proved on this return path" on the helper.
- **Recursing on TaintSound itself fails.** A call on the rest of the program from the state after
  run 1's first step relates two runs from **that** state, not run 2's: "a postcondition could not
  be proved on this return path" at the opening brace of the `if |p| > 0` block, plus "cannot
  prove termination" at the call (no decreases on a frozen lemma). The statement needs generalizing (R2).
- **An unguarded output conjunct is false.** `Out` of a tainted register appends different values
  in the two runs. Equal outputs written without a guard give "a precondition for this call could
  not be proved" at the recursive call, pointing at that conjunct.
- **A register conjunct over every register is false.** After a `Src` the two runs hold different
  values there. Written with no taint guard, it gives the same precondition error, pointing at the
  forall.
- **The error points at the conjunct that broke, not the one that is missing** (W1's second row).
  Without "untainted registers agree", the error names the output conjunct.
- **The helper's default measure fails.** Its first parameters are the two states, which change in
  the recursive call: "cannot prove termination; try supplying a decreases clause". With the
  decreases on the program's length and no `{:induction false}`, automatic induction proves the
  helper even with an empty body; with neither the decreases nor the call, its postcondition
  fails.
- **Indexing needs the lengths.** A relation whose forall reads `taint[r]` and `val[r]` without the
  well-formed facts gives "index out of range" on the forall, and "function precondition could not
  be proved" at `Run` and `Exec`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a property of two runs from one start | a relation `R(s1, s2)`, a lemma "related starts end related", then one call at `(s, s)` | R2 |
| the two-run lemma by induction | `if \|p\| > 0 { L(Step(s1, p[0], x1[0]), Step(s2, p[0], x2[0]), p[1..], x1[1..], x2[1..]); }` | R1 |
| a lemma whose states change in the recursive call | `decreases \|p\|` | R1 |
| a relation that indexes sequences | the lengths first, then `forall k :: 0 <= k < N && !mark[k] ==> a[k] == b[k]` | R3 |
| a fact that holds only until a flag falls | `flag ==> fact` as a conjunct | R4 |
| what an update gives | `s.(f := e).f == e`, other fields unchanged; `q[d := v][d] == v` | R5, R3 |
| relation holds of `(s, s)` | nothing: known | R2, W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
