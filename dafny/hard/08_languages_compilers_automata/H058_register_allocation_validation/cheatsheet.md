# H058 · Validating a register allocation: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma or function **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: datatypes, functions defined by `match`, lemmas with
`requires`/`ensures`, sequences and slices `s[1..]`, sets; structural induction under
`{:induction false}` (E099, whose `EvalAgree` proof is given in the exercise as a model); the
straight-line language, `Live`, induction on a program with the call at new states, mentioning a
term so that a `forall` hypothesis fires, and the `forall` statement (M097, M098). **New here:** a
quantifier inside compiled code, a function that reports where it failed (a `Verdict` carrying an
index), naming the witness of an `exists` with `:|` and proving an `exists` by asserting an
instance, using a hypothesis at a shifted index, and a simulation between two machines through a
renaming.

A **register allocator** decides which machine register holds each program variable. With fewer
registers than variables, several variables share a register (`alloc` is not one-to-one), which
is safe only when they are never needed at the same time. Two variables **share** at a point when
both are **live** there (their values are still needed later) and sit in one register, which
cannot hold both values. Instruction `i` **clobbers** `v` when it writes `v`'s register while `v`
is still live after it: `v`'s value is then lost. **Translation validation** checks the output of one compiler run (here: this `alloc`
for this program) instead of proving the allocator correct for every input; the validator
`Check` runs, and the proofs say that its verdict can be trusted. A **simulation** relates the
states of the two programs step by step: here, register `alloc(v)` holds the value of every live
variable `v`. The modeling rules are those of the topic: values are unbounded `int`, variables
and registers are fixed enumerations read and written through `Get`/`Upd` and `RGet`/`RUpd`,
and nothing can fail at run time.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny H058` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`, and "this proposition could not be proved" at `NoClash`'s or `RegAgree`'s `forall`) | on that path (the opening brace, an `if`, a `case`) the context does not give that `ensures` | the step that path is missing: a witness assert (R2), a recursive call, a `forall` statement |
| a precondition for this call could not be proved (+ related locations: the callee's `requires`, and for `NoClash` the half that fails) | at the recursive call of `AllocSound`, the new states (or `code[1..]`) are not known to meet the `requires` | call the milestone that gives it (`StepSim`, `NoClashTail`) before the call |
| possible violation of postcondition of forall statement | the body of a `forall` statement does not prove its `ensures` for an arbitrary `i, v` | mention the hypothesis at the right (shifted) index (R3), or call `EvalRename` |
| assertion might not hold | the asserted fact is not known there (`alloc(v) != alloc(x)` before the `Clobbers` mention), or is false | supply the fact first (a mention), or guard the assert with the case it holds in |
| cannot establish the existence of LHS values that satisfy the such-that predicate | `var v :\| P(v);` but `exists v :: P(v)` is not known there | the fact that promises the witness: the `if exists` test, or the recursive call's `ensures` |
| a call to a ghost predicate is allowed only in specification contexts | compiled code (`Check`) calls `Shares`, `Clobbers` or `NoClash` | write the test with a bounded quantifier over a live set (R1) |
| quantifiers in non-ghost contexts must be compilable … for 'y' | a quantifier in compiled code ranges over all `int`s | bound it by a set, a sequence or an integer range (R1) |
| to be compilable, the value of a let-such-that expression must be uniquely determined | `var i :\| P(i); …` inside a compiled function, with several possible `i` | search with recursion instead (Check's step 4) |

---

## Part 1 · `Check`

Statement: `function Check(code, out, alloc): Verdict`, a function that runs (it is not `ghost`),
with `datatype Verdict = Ok | Shared(at: nat) | Clobber(at: nat)`. `Ok` must mean `NoClash`,
`Shared(k)` "two variables share at point `k`" and `Clobber(i)` "instruction `i` clobbers some
variable"; `CheckCorrect` (Part 2) pins all three. `Shares(code, out, alloc, k, u, v)`:
`0 <= k <= |code|`, `u` and `v` are both in `Live(code[k..], out)` (live at point `k`, before
instruction `k`; point `|code|` is the end), `u != v`, and `alloc(u) == alloc(v)`.
`Clobbers(code, out, alloc, i, v)`: `0 <= i < |code|`, `v` is live after instruction `i`
(`v in Live(code[i + 1..], out)`), `v` is not the variable `i` assigns, and `alloc` puts `v` in
that variable's register. `NoClash` is `(forall k, u, v :: !Shares(…)) && (forall i, v ::
!Clobbers(…))`.

### A quantifier in code that runs

**R1 · a bounded quantifier in a compiled function** changes the **goal list**: Dafny must be able
to run every non-ghost function, so a quantifier there is accepted only when each bound variable
ranges over something finite the program has: a set or sequence (`y in S`), an integer range
(`0 <= i < n`), or a datatype whose constructors take no arguments (like `Var`). Several bound
variables are fine when each is bounded. A quantifier over all `int`s is rejected before
verification, and so is any call of a ghost predicate such as `Clobbers`. With literal arguments
the verifier evaluates such a function by itself.
Placeholders: `R1_AnyNeg(S)`, "S has a negative member"; `NoDrop(xs)`, a ghost predicate.

| Experiment | Verifier |
|---|---|
| probe `assert R1_AnyNeg({3, -1});` | ✓ known |
| probe `assert !R1_AnyNeg({3, 1});` | ✓ known |
| probe `function R1_Pair(S: set<int>): bool { exists y, z \| y in S && z in S :: y != z && y + z == 0 }` | ✓ known: accepted |
| probe `function R1_Unbounded(k: int): bool { exists y: int :: y * y == k }` | ✗ unknown: rejected before verification, "quantifiers in non-ghost contexts must be compilable" |
| probe `function R1_Ghost(xs: seq<int>): bool { NoDrop(xs) }` | ✗ unknown: rejected before verification, "a call to a ghost predicate is allowed only in specification contexts" |

In the exercise `Check` makes two such tests. The point before `code`:
`exists u, v | u in Live(code, out) && v in Live(code, out) :: u != v && alloc(u) == alloc(v)`,
made first, even for the empty program (the end is a point too). The first instruction:
`exists v | v in Live(code[1..], out) :: v != code[0].x && alloc(v) == alloc(code[0].x)`. W1's
`FirstNeg` has the shape of `Check` with one test and one kind of answer: test the head,
otherwise recurse on the tail and shift the answer by one.

## Part 2 · `CheckCorrect`

Statement: three `ensures`. `Check(code, out, alloc) == Ok ==> NoClash(code, out, alloc)`;
`Check(code, out, alloc).Shared? ==> exists u, v :: Shares(code, out, alloc, Check(code, out,
alloc).at, u, v)`, the reported point really has two variables sharing; and
`Check(code, out, alloc).Clobber? ==> exists v :: Clobbers(code, out, alloc, Check(code, out,
alloc).at, v)`, the reported instruction really clobbers some variable. Together they leave no
freedom except which failure to report. The lemma carries
`{:induction false}`, so the induction hypothesis is the recursive call you write.

### Naming a witness, and proving an `exists`

**R2 · `var y :| P(y);` then `assert Q(y);`** changes the **context** twice. A known `exists`
fact does not name its witness; `var y :| P(y);` names one, after which `P(y)` is known (the
statement's own goal is `exists y :: P(y)`). An `exists z :: Q(z)` goal is proved only from a
witness the verifier sees: it tries terms already in the proof, and `Q(y)` is not one until you
assert it (the probe). The assert unfolds `Q` at `y`, and the `exists` goal has its witness.
Placeholders: `Drop(xs, i, y)`, "position `i` of `xs` has a smaller value `y` after it".

| Experiment | Verifier |
|---|---|
| probe `assert exists z :: Drop(xs, 0, z);` | ✗ unknown |
| off R2 `assert Drop(xs, 0, y);` | ✗ postcondition `ensures exists z :: Drop(xs, 0, z)` |

In the exercise R2 is used four times: after each `if exists` test (`var u, v :| …`, then
`assert Shares(code, out, alloc, 0, u, v);`; `var v :| …`, then
`assert Clobbers(code, out, alloc, 0, v);`), and in the `Shared(k)` and `Clobber(j)` cases, where
the recursive call's `ensures` promises the witness about `code[1..]`. `var u, v :| P(u, v);`
names two at once.

### A hypothesis at a shifted index

**R3 · mentioning the hypothesis at a shifted index** changes the **context**. Position `i` of
`xs[1..]` is position `i + 1` of `xs`. The verifier knows the element and the slice after it by
itself (the probe), but a `forall` hypothesis such as `NoDrop(xs)` is used only at instances that
occur in the proof, and a goal about `Drop(xs[1..], i, y)` mentions a different term. Mention
`Drop(xs, i + 1, y)`. The same move runs the other way (`i - 1`) when the hypothesis is about the
tail and the goal about the whole sequence. Placeholders: `xs: seq<int>`, `NoDrop(xs)`: no
position has a smaller value after it.

| Experiment | Verifier |
|---|---|
| probe `assert 0 <= i < \|xs\| - 1 ==> xs[1..][i] == xs[i + 1] && xs[1..][i + 1..] == xs[i + 2..];` | ✓ known |
| off R3 `assert !Drop(xs, i + 1, y);` | ✗ forall postcondition `forall i, y ensures !Drop(xs[1..], i, y) {` |

In the exercise each half of `NoClash` gets the move. The `Ok` case of `CheckCorrect` mentions
the tail at `k - 1` and `i - 1` (`!Shares(code[1..], out, alloc, k - 1, u, v)`,
`!Clobbers(code[1..], out, alloc, i - 1, v)`), the `Shared(k)` and `Clobber(j)` cases assert the
whole program at `k + 1` and `j + 1`, and the milestone `NoClashTail` mentions the whole program
at `k + 1` and `i + 1`. Point `k` of `code[1..]` is point `k + 1` of `code`, by the same slice
fact (`code[1..][k..] == code[k + 1..]`). No index needs an `if`: an instance with an index out
of range is simply false (`Shares` and `Clobbers` start with a range test), and the index `0` of
the `Ok` case is ruled out by the failed tests.

## Part 3 · `AllocSound`

Statement: `requires NoClash(code, out, alloc)` and `requires RegAgree(s, p, alloc, Live(code,
out))`, `ensures RegAgree(Run(code, s), RRun(Rename(code, alloc), p), alloc, out)`.
`RegAgree(s, p, alloc, L)`: for every `v` in `L`, register `alloc(v)` of `p` holds `Get(s, v)`.
In words: if the registers hold every variable live at the start, then after running the program
and its renamed copy they hold every variable of `out`. Proof by induction on `code` with the
milestones: `EvalRename` (an expression and its renamed copy have the same value, E099's shape),
`NoClashTail` (R3) and `StepSim` (one instruction keeps `RegAgree` on the live sets, R4 and W2).

### A write through a renaming

**R4 · the frame of a write through a map** changes the **context**. After writing `n` into cell
`f(j)`, the cell `f(j)` holds `n` (the probe) and the cell `f(k)` of another slot keeps its value
only if `f(k) != f(j)`. Since two slots may share a cell, `k != j` is not enough; the verifier
needs the inequality of the cells. Nothing else is needed: a read after a write is evaluated by
cases with no frame lemma. Placeholders: a pair of cells `Pair(lo, hi)` read with `PRd` and
written with `PWr`, slots `A | B | C`, a map `f: Slot -> Side`.

| Experiment | Verifier |
|---|---|
| off R4 `requires f(k) != f(j)` | ✗ postcondition `ensures PRd(PWr(q, f(j), n), f(k)) == PRd(q, f(k))` |
| probe `assert PRd(PWr(q, f(j), n), f(j)) == n;` | ✓ known |

In the exercise the write is `RUpd(p, alloc(x), …)` and the other variable is `v`:
`alloc(v) != alloc(x)` is what `NoClash` says at instruction `0` for `v != x`, so `StepSim`
mentions `!Clobbers(code, out, alloc, 0, v)`. That inequality is the only thing the mention
supplies. `v in Live(code, out)`, which makes the `requires` about `p` apply to `v`, the verifier
already knows for `v != x` by unfolding `Live` one step: measured, `if v != x { assert v in
Live(code, out); }` in place of the mention passes, and the `forall` statement still fails;
`if v != x { assert alloc(v) != alloc(x); }` fails.

### Worked combinations

**W1 · R1 + R2 + R3:** a search that reports where. `FirstNeg(bs)` is `At(i)` when set `i` of the
list `bs` holds a negative number, `Nowhere` when none does: it tests `bs[0]` with a compiled
`exists` (R1) and otherwise recurses on `bs[1..]` and shifts the answer. `W1_FirstNegOk` proves
both answers, by induction with the recursive call first. `bs[0]` has one: name it with `:|` and
assert the witness (R2). `Nowhere`: a `forall` statement over `i, y`, mentioning the tail at
`i - 1` (R3). `At(j)`: the recursive call promises a witness at `j` in `bs[1..]`; asserting it at
`j + 1` in `bs` gives the `exists` (R2 + R3).

| Experiment | Verifier |
|---|---|
| off W1 `assert Neg(bs, 0, y);` | ✗ postcondition `ensures FirstNeg(bs).At? ==> exists y :: Neg(bs, FirstNeg(bs).i, y)` |
| off W1 `assert !Neg(bs[1..], i - 1, y);` | ✗ forall postcondition `forall i, y ensures !Neg(bs, i, y) {` |
| off W1 `assert Neg(bs, j + 1, y);` | ✗ postcondition `ensures FirstNeg(bs).At? ==> exists y :: Neg(bs, FirstNeg(bs).i, y)` |

The exercise has two tests and two kinds of failure where W1 has one of each, and its tests
are about the code after a point (`Live(code[k..], out)`), where W1's is about one set. The slice
of a slice that this adds is known by itself (R3's probe).

**W2 · R4 + a `forall` statement:** one write keeps a box mirrored in two cells.
`Mirrors(m, q, f, S)`: for every slot `k` in `S`, cell `f(k)` of `q` holds slot `k` of `m`.
`SameCell(f, S, j, k)`: a slot `k` of `S` other than `j` sits in `j`'s cell. If no slot shares
`j`'s cell, writing `n` into slot `j` and into cell `f(j)` keeps the mirror. For `k == j` both
sides are `n`; for every other `k`, R4's inequality is inside the `SameCell` hypothesis, and the
mention at `k` brings it out (the probe shows it is not known before).

| Experiment | Verifier |
|---|---|
| probe `assert k != j ==> f(k) != f(j);` | ✗ unknown |
| off W2 `assert !SameCell(f, S, j, k);` | ✗ forall postcondition `forall k \| k in S ensures PRd(PWr(q, f(j), n), f(k)) == Rd(Wr(m, j, n), k) {` |

`StepSim` adds two things to W2. The value written is computed (`REval(RenameE(e, alloc), p)` on
one side, `Eval(e, s)` on the other), so call `EvalRename` before the `forall`. And the set
changes across the instruction (`Live(code, out)` before, `Live(code[1..], out)` after); the
verifier relates the two by itself. `AllocSound` then calls `StepSim` and `NoClashTail` and
recurses on `code[1..]` at the two new states.

## Traps

- **`{:induction false}` on every lemma.** Measured: without the attribute, `EvalRename` verifies
  with an empty body, and an `AllocSound` that calls only `StepSim` and `NoClashTail` verifies
  with no recursive call (Dafny's own induction supplies it). An empty `CheckCorrect` fails
  either way. With the attribute every recursive call is yours; give it to any lemma you add.
- **Why `NoClash` has a `Shares` half.** `AllocSound`'s proof never uses it: only `Clobbers` at
  instruction `0` enters `StepSim`, and `NoClashTail` carries `Shares` along. Its job is the
  `requires` `RegAgree(s, p, alloc, Live(code, out))`: if X and Y, both live at the start, sat in
  one register, that `requires` would hold only for states with `s.x == s.y`, and `AllocSound`
  would say nothing about the others. Without the `Shares` test, `Check` would accept X and Y in
  R0 for `Z := X + Y`, whose compiled form computes `2 * x`. With no clobbering, two variables
  can share only at point `0`, but stating `Shares` at every point keeps `Check` and its proof
  regular (one test per point).
- **`Check` cannot call `Shares`, `Clobbers` or `NoClash`.** They are ghost, so the
  specification can quantify freely while `Check` must run. Calling one is rejected before
  verification.
- **The point test comes first, even for the empty program.** Measured: a `Check` without it
  (the instruction test and the recursion only) fails `CheckCorrect` in the `Ok` case (the
  `Shares` half of `NoClash`).
- **A copy of `NoClash` in `Check` does half the work.** A bounded `forall` over all instructions
  compiles, and with it the `Ok` half of `CheckCorrect` is immediate. The other halves still need
  an index: `var i :| …; Clobber(i)` inside a function is rejected ("to be compilable, the value
  of a let-such-that expression must be uniquely determined"), so a search with recursion and its
  proof (W1's shape) remains.
- **Shift the recursive answer.** `Clobber(i)` from `Check(code[1..], …)` is instruction `i + 1`
  of `code`, and `Shared(k)` is point `k + 1`. Returning `Clobber(i)` fails `CheckCorrect` at
  `case Clobber(j) =>`; returning `Shared(k)`, at `case Shared(k) =>`.
- **An `exists` goal needs its witness asserted.** Naming it with `:|` is not enough: the
  postcondition fails at that path until `assert Clobbers(code, out, alloc, 0, v);` (or the
  `Shares` instance) is written (R2).
- **Mention the hypothesis at the index the goal is about.** `!Clobbers(code, out, alloc, i, v)`
  is true inside `NoClashTail` but useless there; the instance needed is at `i + 1`, and for
  `Shares` at `k + 1` (R3).
- **Sharing a register is allowed; clobbering is not.** `v != x` does not give
  `alloc(v) != alloc(x)`. That inequality comes from `NoClash` at instruction `0`, and only for
  `v` live after it (R4). Membership is not what is missing:
  `if v != x { assert v in Live(code, out); }` passes and leaves the `forall` statement failing.
- **No frame lemma is needed.** `RGet(RUpd(p, r, n), r2)` and `Get(Upd(s, x, n), v)` are
  evaluated by cases. What is missing is always a mention.
- **The recursive call goes at the new states.** `AllocSound(code[1..], out, alloc, s, p)`
  gives two errors: the precondition at the call and the postcondition at `if |code| > 0 {`.
  Passing `Eval(e, s)` as the register value instead of `REval(RenameE(e, alloc), p)` fails the
  same way: the two are equal only through `EvalRename`, and `RRun` writes the latter.
- **The test in `Check`'s SKELETON is not part of the spec.** Measured: with an empty body the
  verifier runs out of resources on it even for the solution's `Check`; the asserted live sets
  let it evaluate that `Check`. A `Check` written another way may need other facts, so a frozen
  test would judge the shape of `Check`, not its correctness.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a test that runs over a set | `exists v \| v in Live(code[1..], out) :: …` | R1 |
| a test that runs over pairs | `exists u, v \| u in Live(code, out) && v in Live(code, out) :: …` | R1 |
| report where | `match Check(code[1..], out, alloc) case Ok => Ok case Shared(k) => Shared(k + 1) case Clobber(i) => Clobber(i + 1)` | W1 |
| name a promised witness | `var v :\| P(v);`, `var u, v :\| P(u, v);` | R2 |
| prove `exists v :: Q(v)` | `assert Q(v);` for a named `v` | R2 |
| hypothesis about `code`, goal about `code[1..]` at `i` | `assert !Clobbers(code, out, alloc, i + 1, v);` (`Shares` at `k + 1`) | R3 |
| hypothesis about `code[1..]`, goal about `code` at `i` | `assert !Clobbers(code[1..], out, alloc, i - 1, v);` (`Shares` at `k - 1`) | R3, W1 |
| a register write leaves `alloc(v)` alone | `alloc(v) != alloc(x)`, from `assert !Clobbers(code, out, alloc, 0, v);` | R4, W2 |
| agreement on a whole live set | `forall v \| v in Live(code[1..], out) ensures RGet(…, alloc(v)) == Get(…, v) { … }` | W2 |
| the renamed expression's value | `EvalRename(e, alloc, s, p);` (EvalAgree's shape) | E099 |
| induct on a program | `if \|code\| > 0 { …; AllocSound(code[1..], out, alloc, s', p'); }` | M097 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
