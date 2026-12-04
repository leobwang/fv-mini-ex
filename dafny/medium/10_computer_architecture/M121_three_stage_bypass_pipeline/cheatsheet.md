# M121 · Three-stage pipeline with a bypass: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is the lemma or function **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: functions, lemmas, datatypes and `match`; E105 (the register file `Rd`/`Wr`
with x0 hardwired, and its `WrSpec`: a frozen lemma with an empty body is a test of the functions it
mentions, and its errors point at the `ensures` that fails; E105's W1 shows this). **New here:**
`Option` latches, a bypass (forwarding) network, Burch-Dill flushing as an abstraction function, the
commuting diagram, narrowing a test lemma to one case, and induction over clock cycles with
`{:induction false}`.

**Symbols.**

| Term | Meaning |
|---|---|
| ISA | the instruction-set architecture: the machine as the programmer sees it, one instruction per step (`IStep`) |
| pipeline | the hardware: several instructions in flight at once, one stage each, one `PStep` per clock cycle |
| IF, EX, WB | the three stages: fetch (read `prog[fpc]`), execute (compute the result), write-back (write it into `x`) |
| latch | the register between two stages; here an `Option`: `None` is empty (a **bubble**), `Some(v)` holds `v` |
| `d` | the IF/EX latch: the pc of the instruction fetched last cycle |
| `w` | the EX/WB latch: `WB(rd, val)`, the result computed last cycle, not yet in `x` |
| read-after-write hazard | an instruction reads a register that the instruction just before it writes, while that write is still in `w` |
| bypass (forwarding) | wiring that hands a result still in a latch straight to EX, so EX does not read a stale register |
| `Flush(prog, p)` | Burch-Dill flushing: the ISA state reached by completing every instruction in flight |
| commuting diagram | `Flush(PStep(p)) == IStep(Flush(p))`: one cycle, then flush, equals flush, then one ISA step |
| refinement | every pipeline run, seen through `Flush`, is an ISA run (`RunRefines`) |
| halts | at `pc >= \|prog\|`, `IStep` changes nothing; the pipeline stops fetching |

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails) |

Two W1 steps are the first line of a two-line `if … then … else` in a function body. Commenting one
out leaves the second line, a simpler function (no bypass, or no latch in the abstraction), and the
lemmas that use it fail. Error kinds are the messages under *Reading the verifier output*. Every row
is a result the verifier really gives on `guide.dfy`; `tools/guide_sync.py dafny M121` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | at `Commute` or `FlushEmpty`: your `Fwd` or `Flush` is wrong for some state; at `RunRefines`: the induction step is missing | fix the function (narrow a copy of the test to find the case, R2), or add the recursive call (R3) |
| destructor 'v' can only be applied to datatype values constructed by 'Some' | `p.w.v` (or `p.d.v`) is read where the verifier does not know the latch is full | guard it: `p.w.Some? && …`, `if p.w.Some? then …`, or `match` (R1) |
| cannot prove termination; try supplying a decreases clause | a recursive call whose arguments do not get smaller in order (R4) | call with `n - 1` and the same other arguments, or add `decreases n` |
| value does not satisfy the subset constraints of 'nat' | a `nat` field (the `pc` of `ISA`) gets a value that may be negative, such as `p.fpc - 1` when nothing says `p.fpc >= 1` | rethink the pc: see Part 2 |

---

## Part 1 · `Fwd`

Statement: `Fwd(p, r)` is the value EX uses for a source register `r` of the instruction at `d`.
`PStep` calls it on the **old** state `p`, in the same cycle in which WB writes `w` into `x`. The
ISA executes one instruction at a time, so the instruction at `d` must see every earlier write,
including the one still in `w`. `Fwd` is pinned by `Commute`: the values `PStep` puts into the new
`w` must be the ones the ISA computes.

**R1 · `if o.Some? then o.v else e` and `match o { case None => … case Some(v) => … }`** change the
**context**: in the then-branch (or the `Some` arm) the verifier knows `o` is a `Some`, so `o.v` is
allowed there, and nowhere else. A function over a latch unfolds to one arm as soon as the verifier
knows which constructor the latch is. `&&` works the same way: in `o.Some? && o.v == k` the right
side is checked knowing the left. Placeholders: `m: Ser` (the guide's two-stage machine), `k: int`.

| Experiment | Verifier |
|---|---|
| off R1 `requires m.w == Some(k)` | ✗ postcondition `ensures Src(m) == k && Landed(m) == k` |
| probe `assert m.w.v == k;` | ✓ known |

**R2 · a narrowing `requires` on a copy of a test** changes the **context**: the empty-bodied lemma
then checks one case only. `Commute` reports one error for every state at once. Copy it under a new
name, add a `requires` that picks a case (`p.w.None?`, then more), and the copy verifies exactly when
your function is right in that case. In the guide, a bypass that forgets the latch (`Stale`) agrees
with the real one exactly when the latch is empty. Placeholders: `m: Ser`.

| Experiment | Verifier |
|---|---|
| off R2 `requires m.w.None?` | ✗ postcondition `ensures Stale(m) == Src(m)` |

The worked example W1 (in Part 2) turns the guide's bypass off and shows its commuting diagram
failing.

## Part 2 · `Flush`

Statement: `Flush(prog, p)` is the ISA state that the pipeline state `p` stands for: complete every
instruction in flight, oldest first, and read off the state. Its signature promises 32 registers.
`FlushEmpty` pins it on an empty pipeline (`d` and `w` both `None`): the state is `ISA(p.fpc, p.x)`.
`Commute` checks that one cycle commutes with flushing, from every state that satisfies `Inv`.

### Worked combinations

**W1 · R1 + R2:** the commuting diagram of the guide's two-stage reader, `Abs(SStep(ds, m)) ==
NStep(ds, Abs(m))`, with an empty body. The machine has one register `acc` and one latch `w`; EX
reads `acc` through the bypass `Src`, and `Abs` finishes the write in flight. The first step is the
bypass (off: EX reads `acc`, one cycle old, and the lemmas that use `Src` fail, R1's too). The second
is the abstraction's latch (off: the write in flight is forgotten).

| Experiment | Verifier |
|---|---|
| off W1 `if m.w.Some? then m.w.v else` | ✗ postcondition `ensures Src(m) == k && Landed(m) == k` · ✗ postcondition `ensures Abs(SStep(ds, m)) == NStep(ds, Abs(m))` · ✗ postcondition `ensures Abs(SRun(ds, m, n)) == NRun(ds, Abs(m), n)` |
| off W1 `if m.w.Some? then Num(m.i, m.w.v) else` | ✗ postcondition `ensures Abs(SStep(ds, m)) == NStep(ds, Abs(m))` · ✗ postcondition `ensures Abs(SRun(ds, m, n)) == NRun(ds, Abs(m), n)` |
| probe `assert SStep(ds, m).acc == Abs(m).val;` | ✓ known |

The probe says: after one cycle the register holds what `Abs` claimed before it. The exercise's
pipeline has a second latch, `d`, younger than `w`, and 32 registers instead of one: that is what
you add to W1's `Src` and `Abs` to get `Fwd` and `Flush`.

## Part 3 · `RunRefines`

Statement: for every state `p` with `Inv`, `n` cycles of the pipeline, seen through `Flush`, are `n`
ISA steps from `Flush(prog, p)`. `PRun` and `IRun` peel off the **last** step (`n - 1` steps, then
one more), and `PRun`'s ensures says `Inv` holds after any number of cycles. `{:induction false}`
stops Dafny from trying an induction by itself, so an empty body fails and you write the induction
step.

**R3 · a recursive call in a `{:induction false}` lemma** changes the **context**: it is the
induction hypothesis, the lemma's own `ensures` for a smaller argument. `Pow2(n)` unfolds one level
by itself (to `2 * Pow2(n - 1)`), but nothing is known about `Pow2(n - 1)` until the call.
Placeholders: `n: nat`, with `Pow2` putting the last factor outermost.

| Experiment | Verifier |
|---|---|
| probe `assert Pow2(n - 1) > 0;` | ✗ unknown |
| off R3 `R3_pos(n - 1);` | ✗ postcondition `ensures Pow2(n) > 0` |

**R4 · `decreases n`** changes the **goal list**: every recursive call must make `n` smaller and
keep it a `nat`. Without it, Dafny compares all the arguments in order (`ds`, then `s`, then `n`),
and the state argument does not get smaller, so termination cannot be proved. It is needed when the
recursive call changes an earlier argument (`NStep(ds, s)` for `s`); a call that changes only `n`
needs nothing. Placeholders: `ds: seq<int>`, `s: Num`, `n: nat`.

| Experiment | Verifier |
|---|---|
| off R4 `decreases n` | ✗ termination `if n == 0 then s else NRun(ds, NStep(ds, s), n - 1)` |

**W2 · R3 + R4:** the guide's runs peel off the **first** step (one step, then `n - 1` more), so
its induction hypothesis is about the state after one cycle, `SStep(ds, m)`, for `n - 1` more
cycles, and the lemma needs `decreases n`. The probe shows that the verifier sees W1's commuting step by unfolding, with no call
to `W1_commute`.

| Experiment | Verifier |
|---|---|
| off W2 `decreases n` | ✗ termination `W2_runs(ds, SStep(ds, m), n - 1);` |
| probe `assert Abs(SStep(ds, m)) == NStep(ds, Abs(m));` | ✓ known |
| off W2 `W2_runs(ds, SStep(ds, m), n - 1);` | ✗ postcondition `ensures Abs(SRun(ds, m, n)) == NRun(ds, Abs(m), n)` |

The exercise is the dual: its runs peel off the last step (`n - 1` steps, then one more). Work out
which state and which count the hypothesis is about there before you copy W2's call.

## Traps

- **`Fwd` runs on the old state.** `PStep` hands it `p`, not the committed register file. A `Fwd`
  that reads only `p.x` (through `Rd`) fails `Commute`: it is W1 with the bypass step off.
- **x0.** `Rd` never looks at slot 0, and `Wr` drops a write to x0. Every value your `Fwd` returns
  must be what the ISA would read, so check what it returns for `r == 0` when `w` targets x0, and
  do not read `p.x[r]` directly.
- **Guard the latch.** `p.w.v` needs `p.w.Some?` known first ("destructor 'v' can only be applied
  to datatype values constructed by 'Some'"). Put the test on the left of `&&`, or `match`.
- **`Commute` gives one error for every state.** Find the case with R2's trick: copy `Commute` under
  a new name (say `TryNone`) and add `&& p.w.None?` to its `requires`. Measured with the stale
  `Fwd` (`Rd(p.x, r)`): the copy verifies and `Commute` still fails, so the bug is in a state where
  `w` is full. Narrow further with more conjuncts about `p.w.v`. Delete the copies when done.
- **Flush order.** `w` is older than the instruction at `d`. Running `d`'s instruction first and
  committing `w` afterwards lets the older write overwrite the younger one, and `Commute` fails.
- **Flush's pc.** The ISA state after the in-flight instructions are done has the pc of the next
  instruction to run, not the pc of the one just completed. `p.fpc - 1` where nothing says
  `p.fpc >= 1` (the `None` arm) is also rejected: "value does not satisfy the subset constraints of
  'nat'".
- **`{:induction false}` is load-bearing.** Without it, Dafny proves `RunRefines` with an empty body
  by an induction of its own (measured), and you would learn nothing about the step. With it, the
  recursive call (R3) is yours to write. The spec keeps it; do not try to remove it.
- **W2's call does not fit the exercise.** `RunRefines(prog, PStep(prog, p), n - 1)` gives the
  postcondition error and "cannot prove termination; try supplying a decreases clause". The
  exercise's runs peel off the last step, so its hypothesis is about `n - 1` cycles of the same `p`.
- **The `Commute` call in `RunRefines` is optional.** The verifier finds the last cycle by unfolding
  `PStep` and `Flush` (W2's probe shows the same on the guide's machine). Calling `Commute` at the
  state after `n - 1` cycles says what the step uses, and costs nothing.
- **Register values are mathematical integers.** `MUL` cannot overflow; the lesson is the control,
  not the arithmetic.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** It means the verifier found no proof with what it
  knows.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| read a latch | `if o.Some? then o.v else e`, or `match o case None => … case Some(v) => …` | R1 |
| guard a destructor inside a test | `o.Some? && o.v.rd == r` | R1 |
| the value EX must read | the newest one: the latch's value if it writes that register, else the register file | W1 |
| an abstraction function (flush) | finish the in-flight work, oldest latch first, then read off the state | W1 |
| find which case breaks a test lemma | a copy with an extra `requires` (`p.w.None?`, …) | R2 |
| induction hypothesis in a `{:induction false}` lemma | `if n > 0 { L(args, n - 1); }` | R3 |
| recursion on `n` that also changes another argument | `decreases n` | R4 |
| runs that peel off the first step (one step, then `n - 1` more) | hypothesis at the next state, plus `decreases n` | W2 |
| one more cycle at the end of a run | the commuting lemma at `PRun(prog, p, n - 1)` (optional) | W2 |
| try a checkpoint | edit a copy, then `tools/check-file <copy>` | |
