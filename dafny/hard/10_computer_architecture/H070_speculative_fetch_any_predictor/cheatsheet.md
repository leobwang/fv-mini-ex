# H070 · Speculative fetch with any branch predictor: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is the lemma or predicate **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: functions, lemmas, datatypes and `match`; E105 (the register file `Rd`/`Wr`
with x0 hardwired); M121 (`Option` latches read with `.Some?` or `match`, Burch-Dill flushing, the
commuting diagram, narrowing a copy of a test lemma to one case, induction over clock cycles with
`{:induction false}` and `decreases n`). **New here:** a parameter of function type (the branch
predictor), an abstraction that drops the work a squash will discard, writing an invariant that
relates the latches, a commuting diagram with stuttering (a disjunction), and `exists` goals: naming
a witness with `assert`, picking one with `:|`, and splitting on a disjunction.

**Symbols.**

| Term | Meaning |
|---|---|
| ISA | the machine as the programmer sees it, one instruction per step (`IStep`) |
| `prog`, pc | the program (`seq<Instr>`) and an `int` index into it; `InProg(prog, pc)` is `0 <= pc < \|prog\|` |
| halts | outside `prog` (a negative pc too), `IStep` changes nothing |
| BEQ, JAL | `Beq(rs1, rs2, off)`: next pc `pc + off` if the two registers are equal, else `pc + 1`. `Jal(rd, off)`: `rd := pc + 1`, next pc `pc + off` |
| `NextPc`, `Exec` | the next pc and the new register file of one instruction |
| IF, ID, EX | the three stages: fetch (read `prog[fpc]`), decode (hold it one cycle), execute (run it, resolve its next pc) |
| `f`, `d` | the IF/ID and ID/EX latches (`Option<Slot>`; `None` is a bubble) |
| `Slot(pc, pred)` | an instruction in flight: its pc, and the pc IF predicted would follow it |
| `fpc` | the fetch pc: where IF fetches next |
| branch predictor `pred` | any function `int -> int`: IF fetches `pred(fpc)` after `fpc`. Nothing is known about it |
| mispredict | EX finds that the actual next pc of `d`'s instruction differs from `d`'s `pred` |
| squash | empty the younger latch `f` (and drop what IF fetched this cycle); IF is redirected to the actual next pc |
| `WF` | frozen: 32 registers, every latch's pc in `prog`. `PStep` keeps it (its `ensures`) |
| `Flush(prog, p)` | Burch-Dill flushing: the ISA state after completing every instruction in flight that will commit |
| stutter | a cycle after which `Flush` is unchanged. `Flush` takes its ISA step in the cycle where IF fetches an instruction that will commit, not when EX executes it (`Flush` already counted it): a cycle in which EX commits `d` while IF fetches off the path, or cannot fetch, is a stutter |
| refinement with stuttering | every pipeline run, seen through `Flush`, is an ISA run with at most as many steps (`RunRefines`) |

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails) |

Three steps are one conjunct of a predicate (a line starting `&&`). Commenting one out leaves a
weaker predicate, and the lemmas that use it fail. Error kinds are the messages under *Reading the
verifier output*. Every row is a result the verifier really gives on `guide.dfy`;
`tools/guide_sync.py dafny H070` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | at a `Flush…` test: `Flush` gives the wrong state in that test's case; at `Commute`: your `Flush` or `Inv` is wrong for some state; at `InvStep`: `Inv` is not kept; at `RunInv`/`RunRefines`: a witness or the induction step is missing | narrow a copy of the test to find the case (Traps), add the conjunct the error names (R5), or assert the witness (R2, R3) |
| … related location: this proposition could not be proved | the error points into a predicate: that conjunct is the one not proved | find what that conjunct needs at the old state, and add it to the invariant (R5) |
| cannot establish the existence of LHS values that satisfy the such-that predicate | a `var k :\| P(k);` where the verifier does not know `exists k :: P(k)` | call the lemma whose `ensures` gives that `exists` first (the induction hypothesis) |
| a precondition for this call could not be proved | a lemma is called at a state where its `requires` is not known (`Inv` at `q`, say) | obtain that fact first: the hypothesis gives `Inv` after `n - 1` cycles |
| destructor 'v' can only be applied to datatype values constructed by 'Some' | `p.f.v` (or `p.d.v`) is read where the latch is not known to be full | test `.Some?` first, or `match` |
| index out of range | `ds[j]` with `j` not known to be in range | put the range conjunct before the one that indexes (W1) |
| cannot prove termination; try supplying a decreases clause | a recursive call whose arguments do not get smaller in order | call with `n - 1` and the same state, or add `decreases n` |

---

## Part 1 · `Flush` and `Inv`, with the milestones `InvStep` and `Commute`

Statement: `Flush(prog, p)` is the ISA state that `p` stands for: complete the instructions in flight
that will commit, oldest first, and read off the state. Five tests with empty bodies pin it, one per
case of the latches: `FlushEmpty`, `FlushOnlyF`, `FlushOnlyD`, `FlushOnPath` and `FlushSquashed`.
`Inv` (yours, outside the spec) is a property of every state the pipeline reaches from an empty one.
It must be kept by every cycle for every predictor (`InvStep`), and with it one cycle must commute
with flushing, up to a stutter (`Commute`). An instruction in `f` is speculative: it was fetched on
the prediction for `d`, and it commits only if that prediction turns out right.

**R1 · a parameter of function type, `g: nat -> nat`,** changes the **context** very little. The
lemma must hold for every function `g`, so the verifier knows only that `g` gives equal results on
equal arguments, and nothing about any particular value. That is what "for any branch predictor"
means in the exercise: `pred` is a parameter of `PStep`, `InvStep`, `Commute` and `RunRefines`, and a
proof that needed a fact about `pred` would fail. Placeholders: `g`, `a b: nat`.

| Experiment | Verifier |
|---|---|
| off R1 `requires a == b` | ✗ postcondition `ensures g(a) == g(b)` |
| probe `assert g(0) == 0;` | ✗ unknown |

**R5 · a missing conjunct in an invariant** changes the **goal list** of the step lemma. The
error at the step lemma comes with a related location "this proposition could not be proved", which
points at the conjunct the step does not keep. The fix is not at that conjunct: it is a new
conjunct, true at the old state, that the step needs to establish it. `Mono(a, b)` with only
`a <= b` is not kept by `(a, b) := (b, a + b)`; with `0 <= a` it is. Placeholders: `a b: int`.

| Experiment | Verifier |
|---|---|
| off R5 `&& 0 <= a` | ✗ postcondition `ensures Mono(b, a + b)` |

In the exercise the same message, at `InvStep`, names the conjunct a cycle does not keep. A wrong
`Inv` can also pass `InvStep` (the stub `true` does) and fail only `Commute`: then `Inv` is kept but
too weak to say which instructions commit.

### Worked combination

**W1 · R5 on a reader with one prefetch latch:** the guide's `Pre` machine reads digits; its latch
holds a guessed position `j` (from an arbitrary guesser `g`, as in R1) with the digit loaded from
there. A right guess is consumed next cycle; a wrong one is squashed. `Abs` counts a latch only when
its guess is right, computing the step with the spec's own `NStep`; a wrong guess is ignored. The
invariant `Ok` says the latch holds the digit at its position. `W1_commute` (empty body) says one
cycle, seen through `Abs`, is a spec step or a stutter.

| Experiment | Verifier |
|---|---|
| off W1 `&& m.q.v.j < \|ds\|` | ✗ index `&& m.q.v.dig == ds[m.q.v.j]` · ✗ postcondition `ensures Abs(ds, PStep(ds, g, m)) == Abs(ds, m)` |
| off W1 `&& m.q.v.dig == ds[m.q.v.j]` | ✗ postcondition `ensures Abs(ds, PStep(ds, g, m)) == Abs(ds, m)` |
| probe `assert Abs(ds, PStep(ds, g, m)) == NStep(ds, Abs(ds, m));` | ✗ unknown |

The probe is the point of the disjunction: some cycles are not a step (consuming a latch that `Abs`
already counted, squashing a wrong guess), so only "a step or a stutter" holds. The exercise has two
latches. `d` always completes; `f` completes only when it is on the path `d` actually takes, which
is the test `Abs` makes against `m.i`. What `Ok` does for the latch's data, your `Inv` does for the
latches' pcs: which pc IF fetches next, and why `f` holds the pc it holds.

## Part 2 · `RunInv` (milestone)

Statement: from every state with `WF` and `Inv`, `Inv` holds after `n` cycles, and the flushed state
after `n` cycles is the ISA state after some `k <= n` steps from `Flush(prog, p)`. `PRun` and `IRun`
put the **last** step outermost. The `exists` is the new part: a stutter cycle keeps `k`, a step
cycle needs `k + 1`.

**R2 · `assert P(e);` before an `exists` goal** changes the **context**: `P(e)` becomes a known fact
that mentions the term `e`, and the verifier tries such terms as witnesses for `exists k :: P(k)`. It
never invents a witness, not even `0`. Placeholders: `ds`, `s: Num`, `n: nat`.

| Experiment | Verifier |
|---|---|
| off R2 `assert NRun(ds, s, 0) == s;` | ✗ postcondition `ensures exists k: nat :: k <= n && NRun(ds, s, k) == s` |

**R3 · `var k :| P(k);` (let such that)** changes the **context**: from a known `exists k :: P(k)`,
it introduces a name `k` with `P(k)`. With the name you can build the next witness, `k + 1`. Without
a known `exists`, the line itself fails ("cannot establish the existence of LHS values …").
Placeholders: `ds`, `s t: Num`, `n: nat`; the guide's `NRun` puts the first step innermost, so
`NRun(ds, s, k + 1)` unfolds to `NRun(ds, NStep(ds, s), k)`.

| Experiment | Verifier |
|---|---|
| probe `assert NRun(ds, s, k + 1) == NRun(ds, NStep(ds, s), k);` | ✓ known |
| off R3 `assert NRun(ds, s, k + 1) == t;` | ✗ postcondition `ensures exists k: nat :: k <= n + 1 && NRun(ds, s, k) == t` |

**R4 · `if A { … } else { … }` on a known disjunction `A || B`** changes the **context**: the
then-branch knows `A`, the else-branch knows `!A` and so `B`. Each branch gives its own witness.
Placeholders: `ds`, `s t: Num`, with `t == s || t == NStep(ds, s)`.

| Experiment | Verifier |
|---|---|
| off R4 `assert NRun(ds, s, 0) == t;` | ✗ postcondition `ensures exists k: nat :: k <= 1 && NRun(ds, s, k) == t` |
| probe `assert t == NStep(ds, s);` | ✓ known |
| off R4 `assert NRun(ds, s, 1) == t;` | ✗ postcondition `ensures exists k: nat :: k <= 1 && NRun(ds, s, k) == t` |

### Worked combination

**W2 · R2 + R3 + R4:** `n` cycles of the guide's reader are at most `n` spec steps. Its runs put the
**first** cycle innermost, so the hypothesis is about the state after one cycle, `PStep(ds, g, m)`,
and the lemma needs `decreases n`. W1 says the first cycle is a stutter or a step: split on it (R4),
keep `k` in the stutter case, assert `k + 1` in the step case (R3), and assert the witness `0` at
`n == 0` (R2).

| Experiment | Verifier |
|---|---|
| off W2 `assert Abs(ds, PRun(ds, g, m, 0)) == NRun(ds, Abs(ds, m), 0);` | ✗ postcondition `ensures exists k: nat :: k <= n && Abs(ds, PRun(ds, g, m, n)) == NRun(ds, Abs(ds, m), k)` |
| off W2 `assert Abs(ds, PRun(ds, g, m, n)) == NRun(ds, Abs(ds, m), k + 1);` | ✗ postcondition `ensures exists k: nat :: k <= n && Abs(ds, PRun(ds, g, m, n)) == NRun(ds, Abs(ds, m), k)` |

Two lines of W2 are not steps. The `W1_commute` call is optional (the verifier unfolds one cycle by
itself), and so is the stutter branch's assert (the `:|` line already put `k`'s equation in the
context). The exercise is the dual: its runs put the last cycle outermost. Work out which state and
which count the hypothesis is about there before you copy W2's call.

## Part 3 · `RunRefines`

Statement: from an empty pipeline (`f` and `d` both `None`), `n` cycles flush to the ISA state after
some `k <= n` steps from `ISA(p.fpc, p.x)`, for every predictor. No new entry: an empty pipeline
satisfies your `Inv` (each conjunct is about a full latch), `RunInv` gives the `exists`, and
`Flush(prog, p)` unfolds to `ISA(p.fpc, p.x)` as `FlushEmpty` says.

## Traps

- **`Commute` gives one error for every state.** Copy it under a new name and add a case to its
  `requires`, as in M121's R2. Measured, with the solution's `Flush` and `Inv` minus its conjunct
  about two full latches: copies with `&& p.d.None?` and with `&& p.d.Some? && p.f.None?` verify,
  the copy with `&& p.d.Some? && p.f.Some?` fails. Without the conjunct for "only `d` full", the
  copy with `&& p.d.Some? && p.f.None?` is the one that fails. Delete the copies when done.
- **`Flush` must ignore an instruction that will be squashed.** Completing `f` after `d` always, or
  taking one more ISA step from the pc `d` reached whenever `f` is full, fails `FlushSquashed` and
  `Commute` (measured). The test is whether `f`'s pc is where `d` actually goes.
- **`Commute` alone does not pin `Flush`; the tests do.** A map that lags behind passes `Commute`,
  because it simply stutters a cycle later. Measured: completing `d` and ignoring `f` whenever `d`
  is full fails only `FlushOnPath`. Reading each latch at its pc without completing it (a
  commit-point map) fails `FlushOnlyF`, `FlushOnlyD`, `FlushOnPath` and `FlushSquashed`, and not
  `Commute`. These are other refinement maps, not the Burch-Dill flush the GOAL asks for.
- **The `Flush…` tests read their own case only.** A wrong `Flush` usually fails a test and
  `Commute` together; fix the test first, since it names the case.
- **`Inv` never mentions `pred`.** Facts about how good the predictions are cannot help: `pred` is
  arbitrary (R1). Correctness comes from the squash, not from the predictor. The conjuncts relate
  the pcs stored in the latches to each other and to `fpc`.
- **`InvStep` passing does not mean `Inv` is right.** The stub `true` passes it. `Commute` is the
  test of strength.
- **The witness is never invented** (R2). `n == 0` needs `assert … == IRun(prog, Flush(prog, p), 0);`.
  The step case needs `k + 1`, and `k` needs a name: `var k: nat :| …` after the recursive call.
- **The `:|` line needs the hypothesis first.** Without the recursive call: "cannot establish the
  existence of LHS values that satisfy the such-that predicate" at the `:|` line.
- **W2's call does not fit.** `RunInv(prog, pred, PStep(prog, pred, p), n - 1)` gives "cannot prove
  termination; try supplying a decreases clause" at the call, plus the errors of a missing
  hypothesis. The exercise's runs put the last cycle outermost.
- **The `InvStep` and `Commute` calls in `RunInv` are optional.** The verifier unfolds the last cycle
  by itself (measured). The calls say what the step uses, and with a wrong `Inv` or `Flush` they make
  the error appear at `Commute` rather than inside `RunInv`.
- **`{:induction false}` on `RunInv`** turns off Dafny's own induction attempt, so the recursive call
  you write is the only induction. Measured: without the attribute, the empty body still fails.
- **pc is an `int`.** A branch or jump to a negative pc, or past the end, halts the ISA; IF stops
  fetching there too. `InProg` is the test, not `pc < |prog|` alone.
- **x0.** `Jal(0, off)` jumps without writing a register: `Wr` drops writes to x0.
- **Register values are mathematical integers.** No overflow; the lesson is the control flow.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** It means the verifier found no proof with what it
  knows.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a lemma for every function `g` | a parameter `g: nat -> nat` (the exercise's `pred: int -> int`); nothing is known about its values | R1 |
| find what an invariant lacks | read "this proposition could not be proved" at the step lemma; add the conjunct that conjunct needs | R5 |
| an abstraction with speculative work | complete a latch only if it is on the path the older work takes; ignore it otherwise | W1 |
| one cycle commutes, up to a stutter | `ensures Abs(Step(m)) == Abs(m) \|\| Abs(Step(m)) == Spec(Abs(m))` | W1 |
| prove `exists k :: P(k)` | `assert P(e);` for a witness `e` | R2 |
| use a known `exists k :: P(k)` and build a new witness | `var k: nat :\| P(k);` then `assert Q(k + 1);` | R3 |
| use a disjunction | `if A { … } else { … }`: each branch knows its side | R4 |
| runs with stuttering | hypothesis, pick `k`, split on the last cycle: keep `k` or assert `k + 1` | W2 |
| find which case breaks `Commute` | a copy with an extra `requires` (`p.d.None?`, …) | Traps |
| try a checkpoint | edit a copy, then `tools/check-file <copy>` | |
