# M205 · Single-bank DRAM timing: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is the lemma or method whose name
starts with **Rn** there (R3 is `R3_witness` with `R3_alone`; R4 is the datatype `Pump` with
`R4_record`; W1 is `W1_Ok` with `W1_start`). Toggle its step and watch the same errors appear.
Generic annotations are in [`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: functions, lemmas, methods, `requires`/`ensures`, datatypes with update
syntax `d.(f := v)`, sequences, `if` and `match` statements, ghost predicates (E046), and the
earliest-legal-cycle running maximum of E127. **New here:** a `ghost` field in a datatype (a trace
the code builds but never reads); a summary invariant `Valid` that ties registers to that trace,
made of bound lines ("every ACT is at or before `lastAct`") and witness lines ("an ACT at
`lastAct` is in the trace"); how a recursive predicate unfolds on `tr + [x]`; asserting that
unfolding to see which rule fails.

**Symbols.** A DRAM bank stores rows of cells; a command works on the bank as a whole. Time is a
`nat` cycle counter, at most one command per cycle. JEDEC subset: one bank, three commands, three
timing rules, in scaled-down cycle counts (not real DDR4/HBM values):

| Command | Needs (`StateOK`) | Afterwards | Must wait, after every earlier… |
|---|---|---|---|
| `ACT(row)` (activate) | a closed bank | `row` is open | `PRE`: `tRP = 4` cycles |
| `RD` (read) | an open row | unchanged | `ACT`: `tRCD = 4` cycles |
| `PRE` (precharge) | an open row | closed | `ACT`: `tRAS = 8` cycles |

A trace `tr: seq<Issued>` lists the commands issued, each `Issued(t, cmd)` stamped with its cycle.
`OpenAfter(tr)` replays `tr` from a closed bank and gives the open row (`Option<int>`: the file's
own `None | Some(val)`, there is no standard library). `Fits(tr, x)`: command `x` may follow
`tr`: it is state-legal, later than every earlier command, and obeys its rule against **every**
earlier command. `Legal(tr)`: every command fits the ones before it. The controller's registers
are `Bank(lastAct, lastPre, lastCmd, open, trace)`: the cycles of the last ACT, last PRE and last
command, the open row, and the ghost trace. Power-up is `Bank(0, 0, 0, None, [])`. No command
goes out at cycle 0, so `lastPre == 0` means "no PRE yet". "Earliest": no cycle `u` with
`lastCmd < u < t` would also be legal. Safety only: no refresh, no other banks.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails), or the errors it gives |

A step can be one line of a predicate or one `requires`: commenting it out removes that clause.
Error kinds are the messages under *Reading the verifier output*. The clause can be the line of a
related location, such as the rule of `After` that failed. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny M205` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end does not imply that `ensures` | a missing line of `Valid` (or a wrong register update) |
| Related location: this proposition could not be proved | points into a predicate's body: a line of your `Valid`, a rule of `Fits`, or just `Legal`'s body `tr == [] \|\| …` | for `Legal`'s body, assert the unfolding (R5) to see the rule |
| assertion might not hold (at `assert Fits(c.trace, Issued(t, cmd));`) | the new command breaks the rule named in the related location | the bound line for that rule's register (R2), or the `if` that waits for it |
| a ghost field is allowed only in specification contexts | compiled code reads the ghost `trace` | compute from the registers; the trace is only for specs (R4) |
| out-parameter 't', which is subject to definite-assignment rules, might be uninitialized | a path of `Issue` never assigns `t` | assign `t` before the `match` |
| Verification of 'Issue' timed out after 30 seconds | the verifier gave up on a failing proof | keep `{:isolate_assertions}` on `Issue` (Traps) |

---

## Part 1 · `Valid`

Statement: write the body of `ghost predicate Valid(c: Bank)`, the registers summarize the ghost
trace, so that the frozen `ValidInit` (power-up is Valid, empty body) and `Issue` verify. Its
errors show up there, not in `Valid`. `Valid = true` fails `Issue`; `Valid = false` fails
`ValidInit`.

### Extending a legal trace

**R1 · a recursive predicate on `log + [e]`** changes the **context** with no step: the verifier
knows `(log + [e])[..|log|] == log`, so `Good(log + [e])` unfolds one level, to
`Good(log) && After(log, e)`. To extend a legal trace you need both: the old trace legal (a line
of `Valid`, since nothing else says it) and `Fits` for the new command. Two levels do not unfold
by themselves. Placeholders: the pump's `log: seq<Stamp>`, `e: Stamp`; `Good`/`After` play
`Legal`/`Fits`.

| Experiment | Verifier |
|---|---|
| probe `assert (log + [e])[..\|log\|] == log;` | ✓ known |
| probe `assert Good(log + [e]) == (Good(log) && After(log, e));` | ✓ known |
| probe `assert Good(log + [e, e]) ==> Good(log);` | ✗ assertion `log == [] \|\| (Good(log[..\|log\| - 1]) && After(log[..\|log\| - 1], log[\|log\| - 1]))` |

### One register for every earlier command

**R2 · a bound line `forall i :: 0 <= i < |log| && log[i].ev == Stop ==> log[i].at <= stop`**
changes the **context**: one comparison with the number `stop` covers every earlier Stop. `After`
(like `Fits`) checks the new event against **every** earlier one; with one bound line per rule,
`t >= stop + REST` answers for all of them. The constraint is pairwise, the check is against one
register: that is why the register must bound all of the trace, not just equal its last entry.
Without the line, the error's related location is the rule it serves. Placeholders: `stop`,
`last: nat` (registers), `t: nat` (the new cycle).

| Experiment | Verifier |
|---|---|
| off R2 `requires forall i :: 0 <= i < \|log\| ==> log[i].at <= last` | ✗ postcondition `&& (forall i :: 0 <= i < \|log\| ==> log[i].at < e.at)` · ✗ postcondition `ensures After(log, Stamp(t, Start))` |
| off R2 `requires forall i :: 0 <= i < \|log\| && log[i].ev == Stop ==> log[i].at <= stop` | ✗ postcondition `e.at >= log[i].at + REST` · ✗ postcondition `ensures After(log, Stamp(t, Start))` |
| probe `assert forall i :: 0 <= i < \|log\| && log[i].ev == Stop ==> t >= log[i].at + REST;` | ✓ known |

### A witness for "no earlier cycle works"

**R3 · a witness line `exists i :: 0 <= i < |log| && log[i] == Stamp(stop, Stop)`** changes the
**context**: a Stop at cycle `stop` **is** in the log. An earlier cycle `u < stop + REST` breaks
the rule against that one Stop, so `!After(log, Stamp(u, Start))` follows. A bound line alone
(`R3_alone`) says every Stop is at or before `stop`, which is also true of a log with no Stop at
all, so it cannot rule `u` out. In `Valid` the same holds per register: a witness for `lastAct`
when a row is open, and one for `lastPre` when the bank is closed and `lastPre != 0` (power-up
has `lastPre == 0` and no PRE, and `ValidInit` must verify). Placeholders: `stop: nat`, `u: nat`.

| Experiment | Verifier |
|---|---|
| off R3 `requires exists i :: 0 <= i < \|log\| && log[i] == Stamp(stop, Stop)` | ✗ postcondition `ensures !After(log, Stamp(u, Start))` |
| probe `assert !After(log, Stamp(u, Start));` | ✗ unknown (in `R3_alone`) |

The SKELETON's `Valid` has R1's line (the old trace is `Legal`), the open register equal to
`OpenAfter(c.trace)`, three R2 lines (one per register) and two R3 lines.

## Part 2 · `Issue`

Statement: from a Valid bank and a command its open register allows, return `c'` and `t` with
`c'.trace == c.trace + [Issued(t, cmd)]`, `Legal(c'.trace)`, `Valid(c')`, `c.lastCmd < t`,
`c'.lastCmd == t`, `c'.open == OpenAfter(c'.trace)`, and no `u` with `c.lastCmd < u < t` that
fits after `c.trace` (`!Fits(c.trace, Issued(u, cmd))`). `Issue` carries `{:isolate_assertions}`
(part of the spec, Traps).

### Writing the ghost trace

**R4 · a `ghost` field in a datatype** changes the **goal list**: compiled code may build and
update it (`Pump(…, p.log + [e])`, `q.(log := …)`), and the verifier tracks its value, but
compiled code may not read it into a compiled value. That is rejected before verification ("a
ghost field is allowed only in specification contexts"). So `Issue` computes `t` from the
registers alone, and appends to the trace as it goes. Placeholders: `Pump(stop, last, log)`, `t`.

| Experiment | Verifier |
|---|---|
| off R4 `q := q.(log := q.log + [Stamp(t, Stop)]);` | ✗ postcondition `ensures q.stop == t && q.log == p.log + [Stamp(t, Stop)]` |
| probe `q := q.(last := \|p.log\|);` | ✗ unknown (rejected: a ghost field is allowed only in specification contexts) |

### Seeing which rule fails

**R5 · asserting the one-level unfolding** changes the **goal**. A failing `Good(log + [e])` (in
the exercise, `ensures Legal(c'.trace)`) has `Good`'s body as its only related location.
`assert After(log, e);` (in the exercise, `assert Fits(c.trace, Issued(t, cmd));` after the
`match`) fails instead with the related location on the **rule** that does not hold. That tells you
which bound line or which `if` is missing. Placeholders: `log`, `last`, `t` with nothing bounding the
earlier Stops.

| Experiment | Verifier |
|---|---|
| probe `assert Good(log + [Stamp(t, Start)]);` | ✗ assertion `log == [] \|\| (Good(log[..\|log\| - 1]) && After(log[..\|log\| - 1], log[\|log\| - 1]))` |
| probe `assert After(log, Stamp(t, Start));` | ✗ assertion `e.at >= log[i].at + REST` |

### Worked combination

**W1 · R1 + R2 + R3 + R4:** a pump controller. `W1_Ok` says the registers summarize the ghost
log: the log is good (R1), two bound lines (R2), one witness line (R3). `W1_start` issues a Start
at the first cycle after `last` that the rule allows (E127's running maximum) and appends it to
the ghost log (R4). The method body has no proof steps; only `W1_Ok` makes it verify.

| Experiment | Verifier |
|---|---|
| off W1 `&& Good(p.log)` | ✗ postcondition `ensures Good(q.log) && W1_Ok(q)` |
| off W1 `&& (forall i :: 0 <= i < \|p.log\| ==> p.log[i].at <= p.last)` | ✗ postcondition `ensures Good(q.log) && W1_Ok(q)` |
| off W1 `&& (forall i :: 0 <= i < \|p.log\| && p.log[i].ev == Stop ==> p.log[i].at <= p.stop)` | ✗ postcondition `ensures Good(q.log) && W1_Ok(q)` |
| off W1 `&& (exists i :: 0 <= i < \|p.log\| && p.log[i] == Stamp(p.stop, Stop))` | ✗ postcondition `ensures forall u: nat :: p.last < u < t ==> !Good(p.log + [Stamp(u, Start)])` |

The first three report only `Good`'s body as the related location: R5's assert would name the
rule. `Issue` is W1 with three commands, one rule each, and the open register.

## Traps

- **`Valid`'s errors appear in `Issue` and `ValidInit`.** `Valid` itself always verifies. Write
  `Issue`'s code first, then add `Valid` lines until its errors go.
- **`Legal`'s error names only its body.** A missing bound line, open-register line or `if`
  all give the same "postcondition" at `ensures Legal(c'.trace)` with related location
  `tr == [] || …`. Put `assert Fits(c.trace, Issued(t, cmd));` after the `match` (R5): the
  related location is then the rule of `Fits`.
- **A bound line is not a witness.** "Every ACT is at or before `lastAct`" gives `Legal`, but the
  last `ensures` (no earlier `u`) needs an ACT **at** `lastAct` in the trace (R3), and the same
  for `lastPre`.
- **`lastPre == 0` means "no PRE yet".** At power-up the bank is closed and has no PRE: "closed
  implies a PRE at `lastPre`" is false there, and `ValidInit` fails with your line as the related
  location. Guard the PRE witness with `c.lastPre != 0`, and ACT's wait the same way: an
  unguarded `if t < c.lastPre + tRP` makes the first ACT wait until cycle 4, though cycle 1
  already fits (one error, at the last `ensures`). Guarding the witness with "the trace is
  nonempty" instead also fails the last `ensures`: `Valid` then holds for
  `Bank(0, 5, 0, None, [])`, a `lastPre` with no PRE behind it, and ACT's wait is not justified.
- **Braces round the `match` cases.** In `match cmd { case … }` each case ends at the next
  `case`; without braces, a statement after the last case belongs to that case, so the R5 assert
  would check only `PRE`.
- **The trace is ghost.** `t := |c.trace|;` in `Issue` is rejected ("a ghost field is allowed
  only in specification contexts"). Testing for power-up with `if c.trace == [] { t := 1; }`
  makes its branch ghost, and the assignment is rejected too ("… because the statement is in a
  ghost context"). Test the register (`c.lastPre != 0`) instead: the registers are the only
  input the code has, which is the point.
- **`{:isolate_assertions}` on `Issue` is part of the spec.** The solution also verifies without
  it, but then a `Valid` with a missing bound line plus the R5 assert can end in "Verification of
  'Issue' timed out after 30 seconds" instead of naming the rule. With it, each assertion and
  postcondition is proved on its own, so a failing one is reported quickly. It does not change
  what is proved; the "verified" count is higher (30 for the solution) because each piece counts.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** It means the verifier found no proof with what it
  knows. Look for the missing fact.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| extend a legal trace | keep `Legal(c.trace)` in the invariant; `Legal(tr + [x])` is `Legal(tr) && Fits(tr, x)` | R1 |
| one register covers every earlier command | `&& (forall i :: 0 <= i < \|c.trace\| && c.trace[i].cmd.ACT? ==> c.trace[i].t <= c.lastAct)` | R2 |
| a state register agrees with the trace | `&& c.open == OpenAfter(c.trace)` | |
| "no earlier cycle works" | a witness line `exists i :: 0 <= i < \|tr\| && tr[i] == …` for the register the rule waits on | R3 |
| a register that is 0 before its first event | guard its witness and its wait: `c.lastPre != 0 && …` | |
| a log the code builds but never reads | `ghost` field in the datatype; update with `c.(f := v, trace := c.trace + [x])` | R4 |
| which rule of a big predicate fails | `assert` its one-level unfolding (`assert Fits(…);`), read the related location | R5 |
| failing proofs time out instead of reporting | `method {:isolate_assertions} M` (here: part of the spec) | |
| the earliest cycle after `last` | `t := last + 1; if t < bound { t := bound; }` | W1, E127 |
| try a checkpoint | on a copy: `tools/check-file <copy>` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
