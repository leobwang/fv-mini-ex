# H068 · Verifying a machine-code loop: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: functions, lemmas, `requires`/`ensures`, datatypes and `match`,
sequences and maps (`m[k]`, `k in m`), opaque functions and `reveal`. The toy RISC-V core
(`Rd`, `Wr`, `Step`, `Run`, `Wrap`) is described in the GOAL and below; here it is fixed at
xlen = 32. **New here:** proving a
program correct by attaching an assertion to every pc (Floyd's inductive assertion method) on
machine code, partial correctness for every step count, a closed form proved by induction, a
bound obtained from a lemma at a literal plus monotonicity (instead of nonlinear arithmetic), and
"Wrap is the identity on a word" as the bridge from wrapped machine arithmetic to plain integers.

**The machine model** (the conventions of this topic). A state is `State(pc, x)`: the pc is a
byte address, `x` a register file of 32 `int`s. Register values are integers kept in range by
`Wrap(v) = v % XLEN` with `XLEN = 2^32` (`%` is Euclidean, never negative), not bitvectors.
x0 is hardwired: `Rd(x, 0)` is 0 and `Wr(x, 0, v)` returns `x` unchanged. The program is a
`map<int, Instr>` from addresses to instructions; `Run(s, prog, n)` takes up to `n` steps and stops
at an address that holds no instruction. `Step` wraps every pc it computes and every value it
writes. `Jalr` (not in `Prog`) jumps to a register plus an offset, or, when that target is not a
multiple of 4, traps: it goes to `MTVEC = 0x100`, the fixed address of the trap handler, and
writes nothing. Safety only: nothing here says the loop terminates, only
what holds *if* it has.

**Partial correctness, and why "every k".** `SumLoop` says: for every `k`, if `Run(s0, Prog, k)`
is at the exit pc 20, then x10 holds `N * (N + 1) / 2`. A run that has not exited yet satisfies it
trivially. Since `k` is arbitrary, the statement covers the one `k` at which the run does exit. The
proof never computes that `k`: it shows an assertion that holds at every pc the run can be at, after
any number of steps.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors an alternative line gives |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny H068` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | on that path the known facts do not give that `ensures` | the lemma call or `reveal` that supplies the missing fact |
| Related location: this proposition could not be proved | points into `Assn` (or the guide's `At`) at the `case` that fails for the state after the step | a `WrapId` call for a Wrap term of that instruction, or a fix to the assertion at that pc |
| a precondition for this call could not be proved (+ `requires 0 <= v < XLEN`) | a `WrapId(e)` call whose argument is not known to be a word | the bound: `TriBound(N)`, or a missing `0 <= x10` in `Assn` |
| a precondition for this call could not be proved (+ `requires … Assn(N, s)`) | the recursive `RunAssn` call at a state where `Assn` is not known | the `StepAssn` call before it |
| Verification out of resource (TriBound) | the verifier gave up: it was left with a nonlinear bound | the closed form at the literal 65535 plus monotonicity (R4, R3) |
| value does not satisfy the subset constraints of 'nat' | `Tri(s.x[11])` with `s.x[11]` an `int` not known to be `>= 0` | put `0 <= s.x[11] &&` before it in the same conjunction |

---

## Part 1 · `WrapId` and `TriBound` (milestones)

Statement: `WrapId(v)`: for a word `v` (`0 <= v < XLEN`), `Wrap(v) == v`. `TriBound(n)`: for
`n <= 65535`, the triangular number `Tri(n) = n + (n - 1) + … + 1` equals `n * (n + 1) / 2` and is
below `XLEN`. These are the two arithmetic facts the program proof spends: every sum the program
computes is at most `Tri(N)`, so it is a word, so `Wrap` leaves it alone. `TriBound` carries
`{:induction false}`: without it Dafny inducts on `n` by itself and the lemma verifies in ways
that do not carry over (see Traps).

### Opening an opaque function

**R1 · `reveal Clip();`** changes the **context**: the body of the opaque `Clip` becomes known
from that line on, in that lemma only. Before it the verifier knows nothing about `Clip(v)`, not
even for a byte. Callers of the lemma learn its `ensures`, never the body: one lemma that reveals,
called wherever needed, keeps the body out of every other proof. Placeholders: `v: int` with
`0 <= v < 256`.

| Experiment | Verifier |
|---|---|
| probe `assert Clip(v) == v;` | ✗ unknown |
| off R1 `reveal Clip();` | ✗ postcondition `ensures Clip(v) == v` |

### A closed form by induction

**R2 · `{:induction false}` and a recursive call** change the **context**. The call
`R2_OddSquare(n - 1)` adds the lemma's own `ensures` at `n - 1`, the induction hypothesis; without
the call it is not known (the probe). Then `Odd(n)` unfolds one level by itself, and
`2n - 1 + (n - 1) * (n - 1) == n * n` is arithmetic the verifier does. Placeholders: `n: nat`,
`Odd(n) = 1 + 3 + … + (2n - 1)`.

| Experiment | Verifier |
|---|---|
| probe `assert Odd(n - 1) == (n - 1) * (n - 1);` | ✗ unknown |
| off R2 `R2_OddSquare(n - 1);` | ✗ postcondition `ensures Odd(n) == n * n` |

**R3 · induction on the larger argument** changes the **context**. For `n <= m ==> Odd(n) <=
Odd(m)`, step `m` down towards `n`: the call at `(n, m - 1)` gives `Odd(n) <= Odd(m - 1)`, and
`Odd(m)` unfolds to `Odd(m - 1)` plus something non-negative. The call is smaller in Dafny's
default order (the parameters in order: `n` stays, `m` goes down). Placeholders: `n m: nat`.

| Experiment | Verifier |
|---|---|
| off R3 `R3_OddMono(n, m - 1);` | ✗ postcondition `ensures Odd(n) <= Odd(m)` |

**R4 · a lemma call at a literal** changes the **context** by a plain number. Dafny unfolds a
recursive function on a literal only a few levels, so `Odd(255)` has no known value (the probe).
`R2_OddSquare(255)` gives `Odd(255) == 255 * 255`, and a product of two literals the verifier
computes. Placeholders: none.

| Experiment | Verifier |
|---|---|
| probe `assert Odd(255) == 65025;` | ✗ unknown |
| off R4 `R2_OddSquare(255);` | ✗ postcondition `ensures Odd(255) == 65025` |

### Worked combination

**W1 · R3 + R4:** `Odd(n) < 65536` for `n <= 255`. The obvious route, `n * n <= 255 * 255`, is a
nonlinear fact about a variable; go round it. The value at the literal 255 is a number (R4) and
monotonicity carries it down to `n` (R3). Neither call alone is enough: without monotonicity,
`Odd(n)` and `Odd(255)` are unrelated terms (the probe).

| Experiment | Verifier |
|---|---|
| off W1 `R4_Odd255();` | ✗ postcondition `ensures Odd(n) < 65536` |
| probe `assert Odd(n) <= Odd(255);` | ✗ unknown |
| off W1 `R3_OddMono(n, 255);` | ✗ postcondition `ensures Odd(n) < 65536` |

`TriBound` is W1 for `Tri` and 65535, plus the closed form at `n` (R2 for `Tri`). Its own
checkpoints: without the call at 65535, or without the monotonicity call, "Verification out of
resource (TriBound)"; without the closed form at `n`, "a postcondition could not be proved on this
return path" at its `ensures`.

## Part 2 · `Assn` (milestone)

Statement: none in the spec; `Assn(N, s)` is yours. It must hold at pc 0 under `SumLoop`'s
`requires` (any registers except x11 = N), be kept by every instruction of `Prog` (StepAssn), and
give x10 = `Tri(N)` at pc 20. The program, in words:

```
 0: x10 := 0            4: if x11 == 0 goto 20     8: x10 := x10 + x11
12: x11 := x11 - 1     16: goto 4                 20: exit (no instruction)
```

### One assertion per pc

**R5 · a ghost predicate by `match s.pc`** attaches one assertion to each pc. Where the predicate
is known together with the pc, the verifier knows that pc's assertion. With `case _ => false`
the predicate also says the pc is one of those listed. (Either `false` or `true` in the last arm
works for this exercise: `Run` only visits listed pcs. `false` is the honest choice.) Note that the
exit pc is in the predicate but not in the program map, which is why the last probe fails.
Placeholders: the guide's `At(a, m)` for the doubling program `Dbl`, input `a` in `g[2]`.

| Experiment | Verifier |
|---|---|
| probe `assert m.pc == 2 ==> m.g[1] == a;` | ✓ known |
| probe `assert m.pc == 3 ==> m.g[1] == 2 * a;` | ✓ known |
| probe `assert 0 <= m.pc <= 3;` | ✓ known |
| probe `assert m.pc in Dbl;` | ✗ unknown |

What changes for a loop: `At` is straight-line, so each assertion says what each register *is*.
At a loop head the registers change on every trip, so the assertion must say what stays true:
how the part already done (x10) and the part still to do (x11 and below) together make up the
answer. At pc 4 the trip has not started; at 8, 12 and 16 it is part way through, so each of those
says the loop-head fact as it stands after that many instructions of the trip. It must also carry
the bounds that StepAssn needs to call `WrapId`: `0 <= x11 <= N` and `0 <= x10`.

## Part 3 · `StepAssn`, `RunAssn` (milestones) and `SumLoop`

Statement: `StepAssn`: one instruction of `Prog` keeps `Assn`. `RunAssn`: `Assn` holds after any
number of steps. `SumLoop` (the spec): from pc 0 with N in x11 and `N <= 65535`, for every step
count `k`, a run at pc 20 has `|x| == 32` and x10 `== N * (N + 1) / 2`. `RunAssn` carries
`{:induction false}`: the induction hypothesis is known only where you call `RunAssn` yourself.

### One instruction

**R6 · a lemma call at the exact term** changes the **context** by `Clip(e) == e` for that `e`, and
nowhere else. On a known instruction `Exec` unfolds to terms such as `Clip(m.pc + 1)` and
`Clip(m.g[1] + m.g[2])`, and each needs its own call. The call's `requires` (that `e` is a byte) is
a goal at the call: the probe calls it on a value that may not be. Placeholders: `m: M` at pc 7 with
`g[1]` and `g[2]` below 100.

| Experiment | Verifier |
|---|---|
| off R6 `R1_ClipId(m.pc + 1);` | ✗ postcondition `ensures Exec(m, AddR(1, 2)).pc == 8` |
| off R6 `R1_ClipId(m.g[1] + m.g[2]);` | ✗ postcondition `ensures Exec(m, AddR(1, 2)).g[1] == m.g[1] + m.g[2]` |
| probe `R1_ClipId(m.g[1] + m.g[2] + 200);` | ✗ precondition `requires 0 <= v < 256` |

### Worked combinations

**W2 · R1 + R5 + R6:** one instruction of `Dbl` keeps `At`. `match m.pc` gives one case per pc of
the program; in each, `m.pc` is a number, so `Dbl[m.pc]` is a known instruction and `Exec` unfolds
to its arm. Then one `R1_ClipId` call per `Clip` term: the new pc (shared by every case, so before
the `match`), and the value written in that case. Each call's `requires` comes from `At` at that
pc. The argument need only *equal* the term: in case 2, `a + m.g[2]` works for the term
`Clip(m.g[1] + m.g[2])` because `At` says `m.g[1] == a`, and so does `2 * a` (the probe).

| Experiment | Verifier |
|---|---|
| off W2 `R1_ClipId(m.pc + 1);` | ✗ postcondition `case 2 => m.g[1] == a` · ✗ postcondition `case 1 => m.g[1] == 0` · ✗ postcondition `case 3 => m.g[1] == 2 * a` · ✗ postcondition `case _ => false` |
| off W2 `R1_ClipId(0);` | ✗ postcondition `case 1 => m.g[1] == 0` |
| off W2 `R1_ClipId(m.g[1] + m.g[2]);` | ✗ postcondition `case 2 => m.g[1] == a` |
| probe `R1_ClipId(2 * a);` | ✓ known |
| off W2 `R1_ClipId(a + m.g[2]);` | ✗ postcondition `case 3 => m.g[1] == 2 * a` |

Read the related location: it names the case of `At` that fails *for the state after the step*.
A missing call in case 1 (the instruction at pc 1) shows as `case 2` failing, because pc 1 leads
to pc 2.

**W3 · W2 + R2:** a run of any length keeps `At`. Follow `Go`'s own case split: when it stops
(`n == 0` or the pc holds no instruction) there is nothing to do; otherwise one step (W2), then
the recursive call on the next state with `n - 1`. That call's `requires` is `At` at the next
state, which W2 just supplied.

| Experiment | Verifier |
|---|---|
| off W3 `W2_StepAt(a, m);` | ✗ precondition `case 1 => m.g[1] == 0` · ✗ precondition `case 2 => m.g[1] == a` · ✗ precondition `case 3 => m.g[1] == 2 * a` · ✗ precondition `case _ => false` |
| off W3 `W3_GoAt(a, Exec(m, Dbl[m.pc]), n - 1);` | ✗ postcondition `&& \|m.g\| == 4` · ✗ postcondition `&& m.g[2] == a` · ✗ postcondition `case 2 => m.g[1] == a` · ✗ postcondition `case 3 => m.g[1] == 2 * a` · ✗ postcondition `case _ => false` |

**W4 · W3 + R5:** partial correctness of `Dbl`. `At` holds at pc 0, so after any number of steps it
still holds (W3), and at the exit pc its case 3 is the answer. Even the length of the register
file after a run needs W3: `Go` keeps it, but only an induction shows that (the probe). The
`ensures` reads `t.g[1]` only after `|t.g| == 4`, which keeps it well-formed.

| Experiment | Verifier |
|---|---|
| probe `assert \|Go(m0, Dbl, n).g\| == 4;` | ✗ unknown |
| off W4 `W3_GoAt(a, m0, n);` | ✗ postcondition `t.pc == 3 ==> \|t.g\| == 4` · ✗ postcondition `t.g[1] == 2 * a` |

The exercise is W2–W4 on `Prog`, with `WrapId` for `R1_ClipId`, `Assn` for `At`, `TriBound(N)`
called in `StepAssn` and in `SumLoop`, and a loop head in the assertion.

## Traps

- **Bounds are spent at `WrapId`'s `requires`.** Every value the program writes goes through
  `Wrap`, and `WrapId(e)` needs `0 <= e < XLEN`. For `x10 + x11` at pc 8 that is two facts:
  `0 <= x10` (write it into `Assn`), and `x10 + x11 <= Tri(N) < XLEN` (from `TriBound(N)`, with
  `Tri(x11) >= x11`, which the verifier sees by unfolding `Tri` once). Leave either out and you get
  "a precondition for this call could not be proved" at that call, related location
  `requires 0 <= v < XLEN`.
- **`WrapId` at the new pc too.** Every instruction here makes `Wrap(s.pc + 4)` (Beq on its
  fall-through path; Jal as the value it writes to x0, which is dropped). Without that call,
  `StepAssn` fails four times at its `ensures`, and the related locations are cases of `Assn` that
  have nothing to do with the instruction (case 0, case 12, case 20, `case _`): with
  `Wrap(s.pc + 4)` unknown the next pc could be anything, so W2's way of reading the related
  location (it names the pc the step goes to) does not apply to a missing new-pc call. The branch
  target `s.pc + 16` and the jump target `s.pc - 12` need their own calls.
- **The assertion at pc 12 is one term shorter.** After `x10 := x10 + x11`, the part still to be
  added is `Tri(x11 - 1)`, not `Tri(x11)`. Written with `Tri(s.x[11])`, StepAssn fails twice,
  related locations case 12 (reached from pc 8) and case 16 (reached from pc 12).
- **`Tri` takes a `nat`, `s.x[11]` is an `int`.** `Tri(s.x[11])` needs `0 <= s.x[11]` earlier in the
  same conjunction (`&&` checks left to right). Without it: "value does not satisfy the subset
  constraints of 'nat'" at that line.
- **`{:induction false}` on TriBound.** Without the attribute Dafny inducts on `n` by itself, and a
  different set of calls verifies (even with no closed-form call at `n`). That proof leans on what
  the solver happens to find; with the attribute the three calls of the SKELETON are each needed.
  Keep it. RunAssn and the helpers carry it for the same reason as in R2: the recursive call is the
  induction. The helpers are yours, so nothing stops you dropping it there: without the attribute,
  `TriClosed` and `TriMono` verify with empty bodies (Dafny finds the recursive call itself). That
  skips the R2/R3 practice; with the attribute you write the induction.
- **Nonlinear facts about variables are out of reach.** `n * (n + 1) <= 65535 * 65536` from
  `n <= 65535` gives "Verification out of resource (TriBound)". Get the bound from a lemma at the
  literal plus monotonicity (W1).
- **Without `RunAssn`, nothing is known about `Run(s0, Prog, k)`**, not even `|t.x| == 32`: the stub
  fails both parts of `SumLoop`'s `ensures`. With RunAssn but without `TriBound(N)`, one error
  remains: `Assn` at pc 20 says `Tri(N)`, the spec says `N * (N + 1) / 2`.
- **The milestone signatures carry `|s.x| == 32` on their own.** `Step` and `Run` require it, so
  it must be known before `Assn` is (your `Assn` may be anything, even `true`). Keep the conjunct in
  `Assn` as well: its cases index `s.x[10]` and `s.x[11]`.
- **The short `./check` output shows only the last errors in full.** Count them on the "finished
  with … N errors" line, or run `./check -v`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier found no proof with what it
  knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| the body of an opaque function | `reveal Wrap();` inside one small lemma (WrapId) | R1 |
| `Wrap(e) == e` where a step produced `Wrap(e)` | `WrapId(e);` with `e` equal to the term, `0 <= e < XLEN` known | R6 |
| a closed form of a recursive sum | `lemma {:induction false} L(n) { if n > 0 { L(n - 1); } }` | R2 |
| monotonicity of a recursive sum | `lemma {:induction false} M(n, m) requires n <= m { if n < m { M(n, m - 1); } }` | R3 |
| the value of a recursive function at a big literal | call the closed-form lemma at that literal | R4 |
| a bound with no nonlinear arithmetic | value at the literal top (R4) + monotonicity (R3) | W1 |
| one assertion per pc | `ghost predicate Assn(N, s) { … && match s.pc case 0 => … case _ => false }` | R5 |
| one instruction keeps the assertion | `match s.pc` in the lemma, the `WrapId` calls of that instruction per case | W2 |
| a run of any length keeps it | `if k > 0 && s.pc in Prog { StepAssn(N, s); RunAssn(N, Step(s, Prog[s.pc]), k - 1); }` | W3 |
| partial correctness | the run lemma from the start state, then read the exit pc's case | W4 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
