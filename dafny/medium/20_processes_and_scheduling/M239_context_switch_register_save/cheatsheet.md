# M239 · Context switch saves and restores registers: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is the method whose name starts with
**Rn** there (R1 is `R1_cell`, R2 `R2_blank`, R3 `R3_mute_all`, R4 `R4_calls`, W1
`W1_store_until_marker`).
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, `requires`/`ensures`, `for` loops with invariants, arrays,
`modifies` and `old`, array2 (2-D arrays) `m[i, j]` with `m.Length0` (rows) and `m.Length1`
(columns). **New here:** writing one row of an array2 in place with a frame on the other rows, a
method that may write two arrays, the `modifies` clause on a loop, and what a caller knows after a
call: the callee's `ensures` and its frame, even for a method with no body.

**Symbols.** A **context switch** stops the thread running on a CPU and starts another: the kernel
saves the CPU's registers into the outgoing thread's save area and loads the incoming thread's
saved registers into the CPU. Only the **callee-saved** registers need this: the switch is
entered by an ordinary function call, so by the C calling convention the caller has already saved
any **caller-saved** register (rax, rcx, rdx, rsi, rdi, r8–r11) it still needs. On x86-64 the
callee-saved ones are rbx, rbp and r12–r15; with the stack pointer rsp and the instruction pointer
rip (where the thread resumes) that makes the 8 here. xv6's `swtch` saves exactly such a set into
a `struct context` per thread (on RISC-V: ra, sp, s0–s11), which is the model here. Linux x86-64's
`__switch_to_asm` pushes rbp, rbx, r12–r15 on the outgoing thread's kernel stack and stores only
rsp in the task; rip is the return address on that stack.

| Name | Meaning |
|---|---|
| `NREGS` | 8, the number of registers |
| `regs: array<int>` | the CPU's registers that a switch preserves: indices 0..7 are rbx, rbp, r12, r13, r14, r15 (callee-saved), rsp (stack pointer), rip (instruction pointer) |
| `saved: array2<int>` | the save areas: row `t` (cells `saved[t, 0]`, …, `saved[t, 7]`) holds thread `t`'s registers while `t` is not running |
| `saved.Length0` | the number of threads (rows); `saved.Length1 == NREGS` (columns) |
| `from`, `to` | the outgoing and the incoming thread, `from != to` |
| `old(regs[k])`, `old(saved[t, k])` | the cell when the method started |
| `RunThread(regs)` | another thread runs: a frozen method (given in a spec region, not to be changed) with no body and only `modifies regs` |
| `regs[..]` | the registers as a `seq<int>`; `regs[..] == old(regs[..])` says every register is as it was |

Switch is one atomic step under the kernel lock: nothing else runs meanwhile. The subset is the 8
callee-saved registers plus rsp and rip, saved to a per-thread area: no FPU or SSE state, no flags,
no segment registers, no address-space switch (CR3), no kernel stacks or trap frames (those come in
H138). Row `to` keeps
its stale copy after a switch: real kernels do not clear a save area when they load it.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors a broken alternative gives |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny M239` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end does not imply that `ensures` | an invariant, a loop `modifies` (R3), or the missing call (R4) |
| this invariant could not be proved to be maintained by the loop | invariant + guard at the start of the body, then the body, do not give the invariant for `k + 1` | often the loop forgot the array it reads: a loop `modifies` line (R3), or the "other rows" invariant (R2) |
| this loop invariant could not be proved on entry | the invariant is false before the first pass | check what an earlier loop or write left behind |
| index 0 out of range / index 1 out of range | in `m[i, j]`, `i` is not known to be in `0 .. m.Length0 - 1`, or `j` in `0 .. m.Length1 - 1` | rows first, columns second (R1) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `Switch`

Statement: with `from != to`, both rows in range, `regs.Length == NREGS` and
`saved.Length1 == NREGS`, `Switch` may write both `regs` and `saved`. Afterwards row `from` holds
the registers the CPU had, the CPU's registers are the old row `to`, and every row other than
`from` is unchanged. The first ensures rules out loading before saving; the third rules out
touching any other thread's save area (row `to` included).

### Writing one cell of an array2

**R1 · `m[i, j] := v`** changes the **context**: afterwards `m[i, j] == v`, every other cell of
`m` keeps its value (in every row), and every other array is unchanged. It first adds two
**goals**: index 0 in range (`0 <= i < m.Length0`) and index 1 in range (`0 <= j < m.Length1`).
The second probe swaps the two indices: it fails with "index 0 out of range" and "index 1 out of
range", since `c` is a column number and `s` a row number. Placeholders: `scenes: array2<int>`, a
row `s` and a column `c` in range.

| Experiment | Verifier |
|---|---|
| off R1 `scenes[s, c] := 0;` | ✗ postcondition `ensures scenes[s, c] == 0` |
| probe `assert forall t, j :: 0 <= t < scenes.Length0 && 0 <= j < scenes.Length1 && t != s ==> scenes[t, j] == old(scenes[t, j]);` | ✓ known |
| probe `scenes[c, s] := 0;` | ✗ unknown |

### A loop that writes one row

**R2 · the written part of row `r`, and the other rows** change the **goal list**. A loop that
writes `m` forgets every cell of `m` at the loop head, the other rows included. So writing row `r`
needs two invariants: the part already written, `forall j :: 0 <= j < i ==> m[r, j] == …` (the
postcondition with `i` for the bound), and every other row untouched,
`forall t, j :: 0 <= t < m.Length0 && t != r && 0 <= j < m.Length1 ==> m[t, j] == old(m[t, j])`.
In the exercise the second is the third ensures as it stands, with `j` for `k`. Placeholders:
`scenes: array2<int>`, a row `s`; the loop blanks scene `s` (every level 0).

| Experiment | Verifier |
|---|---|
| off R2 `invariant forall j :: 0 <= j < i ==> scenes[s, j] == 0` | ✗ postcondition `ensures forall j :: 0 <= j < scenes.Length1 ==> scenes[s, j] == 0` |
| off R2 `invariant forall t, j :: 0 <= t < scenes.Length0 && t != s && 0 <= j < scenes.Length1 ==> scenes[t, j] == old(scenes[t, j])` | ✗ postcondition `ensures forall t, j :: 0 <= t < scenes.Length0 && t != s && 0 <= j < scenes.Length1 ==> scenes[t, j] == old(scenes[t, j])` |

### A loop in a method that may write two arrays

**R3 · `modifies x` on a loop** changes the **context**. When the method's `modifies` lists two
arrays, a loop that writes either of them forgets the cells of **both** at its head, even the
array it never writes. A `modifies faders` line among the loop's invariants says the loop writes
only `faders`, so everything known about `scenes` before the loop stays known in it and after it.
The longer alternative is one more invariant, `forall t, j :: … ==> scenes[t, j] == old(scenes[t, j])`.
The probe sits inside the loop body: with the step it is known, without it it is not. In the
exercise, the save loop reads `regs` (so it must not forget them) and the load loop reads row
`to` and must keep row `from` (so it must not forget `saved`). Placeholders:
`faders: array<int>`, `scenes: array2<int>`; the loop mutes every fader.

| Experiment | Verifier |
|---|---|
| off R3 `modifies faders` | ✗ postcondition `ensures scenes[0, 0] == old(scenes[0, 0])` |
| probe `assert scenes[0, 0] == old(scenes[0, 0]);` | ✓ known |

## Part 2 · `RoundTrip`

Statement: switch from `a` to `b`, let `b` run (`RunThread(regs)`), and switch back. Afterwards
`regs` is what it was at the start, row `a` holds those registers too, and every row other than
`a` and `b` is unchanged. Row `b` holds whatever `b` left in the CPU, which no ensures can name.
These ensures are only the net effect: the verifier does not check that the body makes the three
calls (see Traps). The calls are the exercise, and R4 is what makes them enough.

### What a caller knows after a call

**R4 · a method call `M(x);`** changes the **context**. `M`'s `ensures` become known, with `old`
in them meaning the state just before this call, and every object outside `M`'s `modifies` keeps
its value. `M`'s body is never looked at. So a method with no body and only `modifies faders`
(the guide's `Jam`, the exercise's `RunThread`) tells the caller one thing: nothing but `faders`
changed. `faders` is an `array<int>` and `scenes` an `array2<int>`, different types, so the
verifier knows they are different objects with no `requires a != b`. Placeholders:
`faders: array<int>`, `scenes: array2<int>`, `Tap(scenes)` (adds 1 to `scenes[0, 0]`), `Jam`
(modifies `faders`), `Wreck` (modifies `faders` and `scenes`).

| Experiment | Verifier |
|---|---|
| probe `assert scenes[0, 0] == old(scenes[0, 0]) + 1;` | ✓ known |
| probe `Wreck(faders, scenes);` | ✗ postcondition `ensures scenes[0, 0] == old(scenes[0, 0]) + 2` |
| probe `assert scenes[0, 0] - 1 == old(scenes[0, 0]);` | ✓ known |
| probe `assert faders[c] == old(faders[c]);` | ✗ unknown |
| off R4 `Tap(scenes);` | ✗ postcondition `ensures scenes[0, 0] == old(scenes[0, 0]) + 2` |

The first probe is after the first `Tap`; the next three are after `Jam`. The fact about `scenes`
survives `Jam`, the faders are unknown, and `Wreck` (a callee that may write `scenes`) erases the
fact, so the final `ensures` fails. In the exercise, row `a` survives `RunThread` the same way.

### Worked combination

**W1 · R1 + R2 + R3:** store the faders into scene `s`, channel by channel, but stop at the first
negative level (an end marker) and return `n`, the number of channels stored. It differs from the
exercise's save loop in two ways: it can `return` early, so the part of row `s` it never reaches
must be covered by an invariant of its own (`scenes[s, j] == old(scenes[s, j])` for `i <= j`), and
it must leave the faders as they were, which its `modifies scenes` line (R3) gives. The invariant
on the written part needs no `old`: the faders are never written.

| Experiment | Verifier |
|---|---|
| off W1 `invariant forall j :: i <= j < faders.Length ==> scenes[s, j] == old(scenes[s, j])` | ✗ postcondition `ensures forall j :: n <= j < faders.Length ==> scenes[s, j] == old(scenes[s, j])` |
| off W1 `invariant forall t, j :: 0 <= t < scenes.Length0 && t != s && 0 <= j < scenes.Length1 ==> scenes[t, j] == old(scenes[t, j])` | ✗ postcondition `ensures forall t, j :: 0 <= t < scenes.Length0 && t != s && 0 <= j < scenes.Length1 ==> scenes[t, j] == old(scenes[t, j])` |
| off W1 `modifies scenes` | ✗ postcondition `ensures forall j :: 0 <= j < faders.Length ==> faders[j] == old(faders[j])` |

The exercise's save loop overwrites the whole row, so it needs no invariant for the part not yet
reached, and its load loop is a second loop that W1 does not have.

## Traps

- **Save before load.** Loading first overwrites `regs`, and the save loop then copies the new
  registers (the old row `to`) into row `from`: "this invariant could not be proved to be
  maintained by the loop" on the row-`from` invariant.
- **A loop forgets both arrays.** `Switch` has `modifies regs, saved`, so without a loop
  `modifies` line the save loop forgets `regs` (it then copies values it knows nothing about)
  and the load loop forgets `saved`, losing the row it just saved (R3).
- **The other rows are forgotten too.** Writing row `from` makes the loop forget every row of
  `saved`; the "other rows untouched" invariant brings them back (R2). Row `to` is one of them,
  and the load loop needs it.
- **Rows first, columns second.** `saved[k, from] := regs[k];` fails with "index 0 out of range"
  and "index 1 out of range" on that line (R1), plus "maintained" errors on both invariants of
  the save loop.
- **One loop also works.** `saved[from, k], regs[k] := regs[k], saved[to, k];` in a single loop
  verifies, but that loop writes both arrays, so no `modifies` line can help: it needs four
  invariants (row `from` written, `regs` loaded, the rest of `regs` untouched, the other rows
  untouched). Two loops are shorter.
- **The verifier checks only `RoundTrip`'s net effect.** Its ensures say what holds at the end,
  not how: a single save loop on row `a` (two invariants and `modifies saved`, no calls) verifies,
  and so does the body without `RunThread(regs);`, since no ensures can tell whether `b` ran (row
  `b` is whatever `b` left behind). The GOAL asks for the three calls; the verifier cannot.
- **No `forall` statement.** `forall k | 0 <= k < NREGS { saved[from, k] := regs[k]; }` (or
  `forall k <- {0, …, 7}`) copies a row in one statement with no invariants, and skips R2 and R3.
  The problem's `BANNED: |, <-` line rejects both forms outside the spec ("banned for this
  problem"); `||` goes with it, and nothing here needs it. Quantifiers in invariants use `::` and
  are fine.
- **Unrolling is not the exercise.** NREGS is the constant 8, so sixteen single-cell assignments
  in a row verify with no loop; they skip R2 and R3, the lesson of the problem.
- **`RunThread` has no body on purpose.** Dafny accepts a bodyless method with only a `modifies`
  clause. With an `ensures` and no body it would warn, and warnings fail the checker.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| read or write one register save slot | `saved[t, k]` (row = thread, column = register) | R1 |
| a loop over the registers | `for k := 0 to NREGS invariant … { … }` | R2 |
| "the part of row `r` written so far is right" | `invariant forall j :: 0 <= j < k ==> saved[r, j] == …` | R2 |
| "every other row is untouched" | `invariant forall t, j :: 0 <= t < saved.Length0 && t != r && 0 <= j < NREGS ==> saved[t, j] == old(saved[t, j])` | R2 |
| a loop writes only one of the method's arrays | `modifies x` among the loop's invariants | R3 |
| a fact that must survive a call | the callee's `ensures`, or the object is outside its `modifies` | R4 |
| two arrays of different types | different objects: no `requires a != b` needed | R4 |
| an ensures that is an invariant at the loop's end | nothing after the loop | R2 |
| try a checkpoint | copy the file, run `tools/check-file <copy>` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
