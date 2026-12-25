# H069 · Four-stage pipeline with load-use stall: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is the lemma or function **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: functions, lemmas, datatypes, `match`, maps (`m[a := v]`, `a in m`);
E104 (the register file `Rd`/`Wr` with x0 hardwired); M121 (`Option` latches, a bypass, Burch-Dill
flushing, the commuting diagram, narrowing a copy of a test lemma to one case, and induction over
cycles with `{:induction false}`). **New here:** a second in-flight latch and which write is newer,
a data memory in the abstraction, nested patterns, a stutter in the commuting diagram, an `exists`
in an ensures (giving its witness, a different one per case, and naming the witness of a known
one), and case lemmas and `match` statements that cut a large goal into smaller ones.

**Symbols.**

| Term | Meaning |
|---|---|
| RV32I, M extension | RISC-V's base integer instruction set, and its multiply extension. Here: `ADD`, `SUB` (`Arith`), `ADDI`, `LUI`, `LW`, `SW` from RV32I, `MUL` (`Arith`) from M |
| word-addressed memory | `m` maps an address to a whole word; real RISC-V addresses bytes, so a word there spans four addresses and two words can overlap. Here they never do |
| IF, EX, MEM, WB | the four stages: fetch (read `prog[fpc]`), execute (compute a result or an address), memory (a load reads, a store writes `m`), write-back (write `x`) |
| `d`, `e`, `w` | the latches IF/EX (a pc), EX/MEM (`EAlu`, `ELw`, `ESw`) and MEM/WB (`WB(rd, val)`) |
| older, newer | `w` holds an older instruction than `e`, and `e` an older one than `d` |
| load-use hazard | the instruction at `d` reads the register that a load in `e` will write; its word is read only in MEM, one cycle too late for EX |
| interlock, stall | the hardware's answer: `Stall(prog, p)` holds, EX gets a bubble, `d` and `fpc` stay for one cycle |
| stutter | a pipeline cycle that the ISA does not see: `Flush(PStep(p)) == Flush(p)` |
| `Drain(p)` | (milestone) the ISA state once `w` and then `e` have landed, before the instruction at `d` |
| stuttering refinement | every run of `n` cycles, seen through `Flush`, is a run of some `k <= n` ISA steps (`RunRefines`) |

The interlock is the classic MIPS/RISC load delay. The original MIPS left the slot after a load to
the compiler (a "load delay slot"); later MIPS and the textbook 5-stage RISC pipeline detect the
hazard in hardware and insert one bubble, as `Stall` does here. Forwarding still serves every other
read-after-write hazard, from `e` and from `w`.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails) |

The R1 and W1 steps are the first line of a two-line `if … then … else` in a function body.
Commenting one out leaves the second line, a simpler function, and the lemma that uses it fails.
Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny H069` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | at `FwdOk`: your `Fwd` (or `Drain`) is wrong for some state; at `NormalStep`: `Fwd`, `Flush` or `Drain` is; at `Commute` or `RunRefines`, reported at an `if` or `else`: that path has no witness for the `exists` | fix the function (narrow a copy of the lemma to one case, M121 R2), or add the witness (R4) |
| assertion might not hold (at `Commute`'s witness 0) | on a stall cycle your `Flush` changes: `Flush` or `Drain` is wrong | fix the function |
| Verification out of resource (Commute), (NormalStep) or (RunRefines) | the verifier gave up within the limit: the goal is too big in one piece, not necessarily false | call the case lemma (R3), split `NormalStep` by a `match` on the instruction at `d`, call `Commute` in `RunRefines` |
| destructor 'rd' can only be applied to datatype values constructed by 'EAlu' or 'ELw' | `p.e.v.rd` is read where the verifier does not know `e` holds a constructor with an `rd` (an `ESw` has none) | test the constructor first: `p.e.v.EAlu? && p.e.v.rd == r`, or `match` (R2) |
| cannot establish the existence of LHS values that satisfy the such-that predicate | a `var k :\| P(k);` where `exists k :: P(k)` is not known | call the lemma whose ensures is that `exists` first (the recursive call) |
| cannot prove termination; try supplying a decreases clause | a recursive call whose arguments do not get smaller in order | call with `n - 1` and the same `p` (Part 4) |
| assertion might not hold (guide probes) | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `Fwd`

Statement: `Fwd(p, r)` is the value EX uses for a source register `r` of the instruction at `d`.
`PStep` calls it on the **old** state, while up to two older instructions are still in flight: one
in `e` and one in `w`. The ISA runs one instruction at a time, so `d`'s instruction must see both
writes. `Fwd` is pinned through `Commute`, and more directly by the milestone `FwdOk`:
`Fwd(p, r) == Rd(Drain(p).x, r)` for every `r` except one that a load in `e` is about to write.

**R1 · an `if … then … else if … then … else …` chain** changes the **context** of each later arm:
an arm is reached only when every test above it failed, so the first test that holds wins. When two
writes in flight may target the same place, the newer one must win, so it is tested first. In the
guide, `Newest(m, o, y, a)` reads address `a` through two pending writes, the older `o` and the
younger `y`, and the test lemma compares it with landing both, oldest first. The probe lands them in
the wrong order: that differs exactly when both write `a`. Placeholders: `m: map<int, int>`,
`o y: Option<Wt>`, `a: int`.

| Experiment | Verifier |
|---|---|
| off R1 `if y.Some? && y.v.a == a then y.v.v else` | ✗ postcondition `ensures Newest(m, o, y, a) == Get(Put(Put(m, o), y), a)` |
| probe `assert Newest(m, o, y, a) == Get(Put(Put(m, y), o), a);` | ✗ unknown |

The guide's writes go to memory and every one of them is known. In the exercise they go to
registers through `Wr`, and one kind of write in `e` has no value yet: work out what `Rd` and `Wr`
do with register 0, and why `Stall` makes the load case unreachable.

## Part 2 · `Flush`

Statement: `Flush(prog, p)` is the ISA state that `p` stands for: complete every instruction in
flight, oldest first (`w`, then `e`, then the instruction at `d`), and read off registers, memory
and pc. Its signature promises 32 registers. `FlushEmpty` pins it on an empty pipeline (`d`, `e`, `w`
all `None`): `ISA(p.fpc, p.x, p.m)`. The milestone `Drain(p)` is the state after `w` and `e`.

**R2 · a nested pattern `case Some(Copy(dst, src)) =>`** changes the **context**: in that arm the
verifier knows `c == Some(Copy(dst, src))`, two constructors at once, and `case _ =>` collects every
other value. A function written by such a `match` unfolds to one arm as soon as the verifier knows
the constructors. In the guide, `Writes(c, m)` is the write that the command in latch `c` will make.
`MemOut` and `MemNext` in the exercise are written the same way. Placeholders: `c: Option<Cmd>`,
`m: map<int, int>`, `dst src: int`.

| Experiment | Verifier |
|---|---|
| off R2 `requires c == Some(Copy(dst, src))` | ✗ postcondition `ensures Writes(c, m) == Some(Wt(dst, Get(m, src)))` |
| probe `assert c.v.Copy? && c.v.src == src;` | ✓ known |

`Drain` does to `w` and `e` what one cycle of WB and MEM does to them: the functions that `PStep`
uses for those stages are already in the spec. The instruction at `d` then runs on Drain's
registers **and** memory: a load at `d` must see a store that is still in `e`.

## Part 3 · `Commute`

Statement: `Commute` says that one cycle commutes with flushing, from every state that satisfies
`Inv`: `Flush(PStep(p))` is `IRun(Flush(p), k)` for some `k <= 1`. `k = 0` is a stutter (a stall
cycle: the bubble and the held `d` change nothing the ISA sees), `k = 1` one ISA step (every other
cycle). The `exists` needs a witness (R4), and the witness depends on the cycle, so the body is an
`if` on `Stall` with one witness per branch. The milestone `NormalStep` is the precise form of the
large branch, `Flush(PStep(p)) == IStep(Flush(p))`.

**R3 · a `requires` that fixes the branch of an `if c then A else B` in an ensures** changes the
**context**: the lemma is that one case on its own. A case lemma per branch, called from
`if c { CaseA(…); } else { CaseB(…); }`, is the standard way to bring a goal that runs out of
resource under the limit: each case lemma is a smaller goal, and the caller only uses their
ensures. In the guide, `R3_busy` is the busy-cycle case of W1's two-case ensures. Without its
requires it claims a stutter for every cycle, which is false. Placeholders: `cs: seq<Cmd>`, `b: Buf`,
`busy: bool`.

| Experiment | Verifier |
|---|---|
| off R3 `requires busy` | ✗ postcondition `ensures Abs(BStep(cs, b, busy)) == Abs(b)` |
| probe `assert BStep(cs, b, busy).q.None? && BStep(cs, b, busy).i == b.i;` | ✓ known |

### Worked combination

**W1 · R1 + R3:** the commuting diagram of the guide's write buffer, with a stutter. The buffer has
one write latch `q` in front of memory and an input `busy`: on a busy cycle `q` lands and nothing is
issued, so the spec machine sees no step. The body is empty: the verifier unfolds `BStep`, `Peek`,
`Put`, `Abs` and `MStep`. The step is the bypass in `Peek` (off: the next command reads memory one
cycle old). The probe forgets the stutter.

| Experiment | Verifier |
|---|---|
| off W1 `if b.q.Some? && b.q.v.a == a then b.q.v.v else` | ✗ postcondition `ensures Abs(BStep(cs, b, busy)) == if busy then Abs(b) else MStep(cs, Abs(b))` |
| probe `assert Abs(BStep(cs, b, busy)) == MStep(cs, Abs(b));` | ✗ unknown |

W1 is small enough for one piece. The exercise's large branch is about the size of the limit, and
how large depends on how you wrote `Fwd` and `Flush`, not only on what they compute. Measured on
equivalent definitions, the branch without the `NormalStep` call cost from under 4M to over 50M
resource units (the learner limit is 10M); one extra lemma call in the stall branch moved one
version from 50M to 4M. So it may fit for your definitions, or not: the case lemma (R3) is the
route that does not depend on luck. In the solution's `Commute`, leaving out the call gives
"Verification out of resource (Commute)".

`NormalStep` has the same issue one level down. A `match` statement on the instruction at `d`
(`match p.d`, then `match prog[k]`, every case empty) gives one goal per instruction kind
(ANNOTATION_EFFECTS: `match` in a lemma). An empty `NormalStep` sits at the learner limit, and
spelling, not meaning, decides the side. With the solution's definitions it costs about 9.9M.
Writing `r == p.e.v.rd` for `p.e.v.rd == r` in `Fwd` (and the same for `w`) gives 10.5M,
"Verification out of resource (NormalStep)". Adding `.(pc := p.fpc)` to Flush's `Some` case
gives 7.8M, and a `Drain` written as a `match` on `p.e` is out of resource. The `match`
statement brings each of them to 2.8M to 4.4M: write it rather than rely on the empty body.
`FwdOk` is a test: nothing has to call it, but a wrong `Fwd` fails there, on its own goal, before
it fails inside `NormalStep`.

## Part 4 · `RunRefines`

Statement: for every `n`, some `k <= n` makes `Flush(prog, PRun(prog, p, n))` equal to
`IRun(prog, Flush(prog, p), k)`: `n` cycles do what `k` ISA steps do. `{:induction false}` turns off Dafny's automatic induction: you write the recursive call.
`PRun` and `IRun` put the LAST step outermost, as in M121.

**R4 · `assert P(t);` before an `exists k :: P(k)` goal** changes the **context**: it puts the term
`P(t)` into the proof, and the `exists` follows with `t` as the witness. The verifier never invents a
witness: it tries only terms already in the proof. Placeholders: `cs: seq<Cmd>`, `s: Mem`.

| Experiment | Verifier |
|---|---|
| off R4 `assert MRun(cs, s, 1) == MStep(cs, s);` | ✗ postcondition `ensures exists k: nat :: k <= 1 && MRun(cs, s, k) == MStep(cs, s)` |

**R5 · `var k :| P(k);`** changes the **context**: a known `exists` (a requires, or the ensures of a
lemma just called) gets a name `k` with `P(k)`, and nothing else about `k`. With the name you can
write the new witness, here `k + 1`. The probe shows that the known `exists` alone does not give the
new one. Placeholders: `cs: seq<Cmd>`, `s t: Mem`, `n: nat`.

| Experiment | Verifier |
|---|---|
| probe `assert exists j: nat :: j <= n + 1 && MRun(cs, s, j) == t;` | ✗ unknown |
| off R5 `assert MRun(cs, s, k + 1) == t;` | ✗ postcondition `ensures exists k: nat :: k <= n + 1 && MRun(cs, s, k) == t` |

### Worked combination

**W2 · R4 + R5:** `|bs|` cycles of the write buffer do what some `k <= |bs|` spec steps do. The
guide's runs put the FIRST cycle innermost, so its hypothesis is about the state after one cycle,
for the rest of `bs`, and needs `decreases |bs|`. The exercise's runs are the other way round. The
recursive call comes first, then `:|` names its `k`, then the commuting diagram for the one cycle
that is not in the hypothesis. A busy cycle keeps `k` (that term is already in the proof); a normal
one needs the witness `k + 1`; the empty run needs `0`.

| Experiment | Verifier |
|---|---|
| off W2 `assert Abs(BRun(cs, b, bs)) == MRun(cs, Abs(b), 0);` | ✗ postcondition `ensures exists k: nat :: k <= \|bs\| && Abs(BRun(cs, b, bs)) == MRun(cs, Abs(b), k)` |
| off W2 `W1_commute(cs, b, bs[0]);` | ✗ postcondition `ensures exists k: nat :: k <= \|bs\| && Abs(BRun(cs, b, bs)) == MRun(cs, Abs(b), k)` |
| off W2 `assert MRun(cs, Abs(b), k + 1) == MRun(cs, Abs(b1), k);` | ✗ postcondition `ensures exists k: nat :: k <= \|bs\| && Abs(BRun(cs, b, bs)) == MRun(cs, Abs(b), k)` |

The error for a missing witness is reported at the `if` that leads to the return path without it
(`if |bs| == 0 {` or `if !bs[0] {`), with the `ensures` as the related location. W2 gets its two
cases from W1, whose ensures says which cycles step. The exercise's `Commute` says only "some
`k <= 1`": name that step count `j` with a second `:|` (R5), and the new witness is `k + j`. For
`j == 0`, `k` is already in the proof; for `j == 1`, assert the witness `k + 1` (R4). In the
exercise, leaving out the `Commute` call gives "Verification out of resource (RunRefines)".

## Traps

- **The newer latch wins.** `e` holds a younger instruction than `w`. When both write `r`, testing
  `w` first fails `FwdOk` (R1).
- **Register 0.** A write to x0 in a latch must not reach a reader of x0: what `Rd` returns for
  register 0 does not depend on any latch. Forgetting it fails `FwdOk`.
- **`ESw` has no `rd`, `ELw` no `val`.** `p.e.Some? && p.e.v.rd == r` is rejected ("destructor 'rd'
  can only be applied to datatype values constructed by 'EAlu' or 'ELw'"): test the constructor
  first, or `match`.
- **A load in `e` cannot be forwarded,** its word is not read until MEM. That is why `Stall` exists.
  `PStep` never calls `Fwd` on that case, so anything `Fwd` returns there is fine.
- **Drain order and memory.** `w` lands before `e`, and the instruction at `d` runs on Drain's memory,
  not on `p.m`: a load at `d` after a store in `e` must read the stored word. Each mistake fails
  `NormalStep` (or `FwdOk`); `FlushEmpty` passes them all, since it pins only the empty pipeline.
- **How big one piece is depends on how you wrote it.** Two pairs of `Fwd` and `Flush` that compute
  the same thing differed by more than five times in what the large branch of `Commute` costs (9.3M
  and 53M, measured), and swapping the two sides of one `==` in `Fwd` moves an empty `NormalStep`
  from 9.9M to 10.5M, across the learner limit. So "it verifies" or "out of resource" in one piece
  says little about `Fwd` and `Flush` being right. "Verification out of resource" is not a wrong definition: call the case
  lemma (R3), or split by a `match`.
- **Testing one case at a time.** `NormalStep` reports one error even when several cases are
  wrong. Copy it under a new name and add a `requires` such as `p.d.Some? && prog[p.d.v].Lw?`
  (M121 R2): the copy verifies exactly when that case is right.
- **The `exists` needs witnesses.** An empty `Commute` fails its `exists` ensures whatever `Fwd` and
  `Flush` are: the verifier never invents `0` or `1`. Likewise without `assert …(0);` in the base
  case, or `assert …(k + 1);` after a cycle that steps, `RunRefines` fails its ensures even though
  the statement is true (R4).
- **`:|` needs a known `exists`.** Write the recursive call before the `var k :| …` line, and the
  `Commute` call before `var j :| …`, or Dafny says "cannot establish the existence of LHS values
  that satisfy the such-that predicate" (R5).
- **Type the name: `var k: nat :| …`.** Without `: nat`, `k` is an `int`, and passing it to `IRun`
  gives "value does not satisfy the subset constraints of 'nat'" at that argument, and again at
  the `k + 1` witness (whose assert then fails too).
- **`{:induction false}`.** Without it Dafny would try the induction itself; with it, the hypothesis
  is known only where you call `RunRefines` on `n - 1`.
- **Several errors: fix the first.** A failing `ensures` is assumed afterwards. `./check` shows the
  first errors of a long report as one line each; run `./check -v dafny H069` or read the editor's
  Problems panel for the rest.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| the newest of two in-flight writes | test the newer latch first in an `if … else if …` chain | R1 |
| a field only some constructors have | `p.e.Some? && p.e.v.EAlu? && p.e.v.rd == r` | R2 |
| a match on a latch of a datatype | `case Some(ELw(rd, a)) => …`, `case _ => …` | R2 |
| the state after the latches land | reuse `Commit`, `MemOut`, `MemNext`, oldest first | R2 |
| one case of a two-case ensures | a lemma with `requires c` | R3 |
| a lemma that runs out of resource | `if c { CaseA(…); } else { CaseB(…); }`, one lemma per case | R3 |
| one goal per instruction kind | `match prog[k] case Arith(_, _, _, _) => case Addi(_, _, _) => …` (empty cases) | |
| prove `exists k :: P(k)` | `assert P(t);` for a concrete `t` | R4 |
| a witness that depends on a case | `if c { assert P(t1); } else { assert P(t2); }` | R4 |
| use a known `exists k :: P(k)` | `var k: nat :\| P(k);` after the call that gives it | R5 |
| stuttering run lemma | recursive call, `:\|`, the one-cycle lemma, `:\|` its `j`, witness `k + j` | W2 |
| try a checkpoint | a copy of the file, checked with `tools/check-file <copy>` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
