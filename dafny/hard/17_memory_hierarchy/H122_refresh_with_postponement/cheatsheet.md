# H122 · Refresh within the retention window: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is the predicate, function or lemma
whose name starts with **Rn** there, or the one named here (R1 is `R1_divmod`; R2 is `R2_spent`
with `Spent`; R3 is `Good` with `R3_step`; R4 is `R4_recent`; R5 is `R5_spin`; W1 is `W1_start`).
Toggle its step and watch the same errors appear.
Generic annotations are in [`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: functions, lemmas, `requires`/`ensures`, datatypes with update syntax
`d.(f := v)`, sequences, ghost predicates and functions, `if` in a lemma body; M197's induction
over a run (a recursive lemma call with `decreases |ops|`, stated for every state it can reach).
**New here:** an inductive invariant you design for a timed machine; a count the state does not
store, written as a ghost function of its fields; `/` and `%` by literal constants; a
round-robin pointer tied to a count; a fact stated per event number instead of per slot; a witness
index inside a `forall` statement.

**Symbols.** DRAM (dynamic RAM) keeps each bit as charge in a cell, and the charge leaks: every
row must be **refreshed** (read and written back) in time, or its data is lost. The controller
does it with the **REF** command. The subset of JEDEC DDR4 here (JEDEC, the Joint Electron
Device Engineering Council, writes the DRAM standards): one bank of `ROWS = 8` rows and REF with
refresh postponement, nothing else. Each REF refreshes the row at the pointer `ptr`, which then
moves round-robin (`ptr := (ptr + 1) % ROWS`); one REF falls due every `tREFI = 8` cycles, so the
**refresh window** `tREFW = ROWS * tREFI = 64` cycles covers every row once (DDR4: 8192 REFs in
64 ms); up to `MaxOwed = 3` due REFs may be **postponed** (DDR4 allows 8). These are scaled-down
cycle counts, not real DDR4/HBM values. Time is a `nat` cycle counter and every cycle carries one
command:

| Command | Enabled when | Next state (one cycle later) |
|---|---|---|
| `NOP` (no operation) | `owed + Due(now) <= MaxOwed` | `now + 1`; `owed + Due(now)` |
| `REF` | `owed > 0` | `now + 1`; `lastRef[ptr] := now`; `ptr := (ptr + 1) % ROWS`; `owed - 1 + Due(now)` |

The state is `Ctl(now, ptr, owed, lastRef)`: the cycle, the next row to refresh, the REFs due but
not yet issued, and `lastRef[r]`, the cycle of row `r`'s last refresh. `Due(now)` is `1` when the
next cycle `now + 1` is a multiple of `tREFI`, else `0`. `Sized(s)`: `|lastRef| == ROWS` and
`ptr < ROWS`. `Runs(s, cmds)`: each command is enabled where it runs; `After(s, cmds)`: the state at
the end. Power-up is `Ctl(0, 0, 0, seq(ROWS, r => 0))`. `Safe(s)`: every row was refreshed less
than `(ROWS + MaxOwed) * tREFI = 88` cycles ago: the window the controller guarantees, `tREFW`
plus the postponement slack `MaxOwed * tREFI`. The bound is tight: some run reaches 87. `x % m`
is Euclidean (`0 <= x % m < m`, also for negative `x`), and `x / m` rounds down.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails), or the errors it gives |

A step can be one line of a predicate: commenting it out removes that clause, from every
`requires` and `ensures` that mentions the predicate. Error kinds are the messages under *Reading
the verifier output*. The clause can be the line of a related location, such as the part of a
predicate that failed. Every row is a result the verifier really gives on `guide.dfy`;
`tools/guide_sync.py dafny H122` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end does not imply that `ensures` | a stronger invariant, or a lemma call that supplies the fact |
| Related location: this proposition could not be proved | points into a predicate's body (a line of your `Inv`, the body of `Safe`): the part that does not hold | look at which step breaks that line; the missing fact is often in another line |
| possible violation of postcondition of forall statement | the body of a `forall r \| … ensures Q(r) { … }` does not prove `Q(r)` | a witness (R4), or a missing line of `Inv` |
| assertion might not hold | the asserted fact is not known there | the line of `Inv` or the call that would supply it |
| a precondition for this call could not be proved | a lemma is called where its `requires` (here `Inv(s)`) is not known | call the lemma that gives it first (`InvRun` before `InvSafe`) |
| Verification out of resource (`L`) | the verifier gave up on lemma `L` within the resource limit | a simpler form of the invariant (per event number, no lower bound), or a lemma call that splits the work |
| cannot prove termination; try supplying a decreases clause | the recursive call is not known to be on something smaller | `decreases \|cmds\|` (R5) |

---

## Part 1 · `Inv`

Statement: `Inv` is not in the spec. It is a hole with a frozen-looking signature,
`ghost predicate Inv(s: Ctl) requires Sized(s)`, that you design so that the milestones and
`RunSafe` go through. The `requires` makes `s.lastRef[x]` safe for `0 <= x < ROWS`, and so
`s.lastRef[i % ROWS]` for every `int` `i`. Three lines after one helper of your own: a count of
the REFs issued so far (no field stores it), the bound on what is owed, where the pointer is, and
one fact per REF number.

### Arithmetic by constants

**R1 · `x / 5` and `x % 5` by a literal divisor** change the **context** with no step: the
verifier knows `5 * (x / 5) <= x < 5 * (x / 5) + 5`, how `x / 5` moves when `x` goes up by one,
that adding a multiple of 5 adds to the quotient, and how a round-robin pointer `(k + 1) % 3`
moves. With a symbolic divisor `m` the same facts run out of resource. That is why the
exercise's `tREFI` and `ROWS` are constants, and why its `Next`, `Due` and `%` need no proof steps.
Placeholders: `x k: nat`, `m: nat` with `m > 0`.

| Experiment | Verifier |
|---|---|
| probe `assert 5 * (x / 5) <= x < 5 * (x / 5) + 5;` | ✓ known |
| probe `assert (x + 1) / 5 == x / 5 + (if (x + 1) % 5 == 0 then 1 else 0);` | ✓ known |
| probe `assert (k + 1) % 3 == (k % 3 + 1) % 3;` | ✓ known |
| probe `assert (x + 5 * k) / 5 == x / 5 + k;` | ✓ known |
| probe `assert (x + 1) / m == x / m + (if (x + 1) % m == 0 then 1 else 0);` | ✗ out of resource `lemma R1_divmod(x: nat, k: nat, m: nat)` |
| probe `assert (x + m * k) / m == x / m + k;` | ✗ out of resource `lemma R1_divmod(x: nat, k: nat, m: nat)` |

### A count the state does not store

**R2 · a derived count**, a ghost function of the fields, changes the **context** of every lemma
that mentions it: it unfolds to its body, so each step's effect on it is known with no step of
yours. In the guide, a token bucket gains a token whenever its clock reaches a multiple of 5, and
`Take` uses one up; no field counts the tokens taken, but `Spent(b) = b.clock / 5 - b.tokens`
does. `Take` raises it by exactly one, `Wait` keeps it. And because `Take` needs a token, the clock
has passed one multiple of 5 per token taken, this one included: the last two ✓ probes are that
fact, the timing fact the exercise's refresh line needs. Its range is not free: `Spent(b) >= 0`
is not known (here it would be a line of an invariant). Placeholders: `b: Bucket` with
`b.tokens > 0`.

| Experiment | Verifier |
|---|---|
| probe `assert Spent(WaitB(b)) == Spent(b);` | ✓ known |
| probe `assert Spent(TakeB(b)) == Spent(b) + 1;` | ✓ known |
| probe `assert Spent(b) + 1 <= b.clock / 5;` | ✓ known |
| probe `assert b.clock >= 5 * (Spent(b) + 1);` | ✓ known |
| probe `assert Spent(b) >= 0;` | ✗ unknown |

### A pointer tied to a count, and a fact per event number

**R3 · the conjunct `r.p == r.n % 3`** changes the **context** of the step lemma. The guide's ring
writes number `n` into slot `p` (its stamp becomes `n`), then moves `p` round-robin. The fact
about the slots is stated **per write number** `k`, `forall k :: 0 <= k < r.n ==> r.stamp[k % 3] >= k`
(write `k` went to slot `k % 3`, and a later write there only raises the stamp), not per slot. A
step adds one instance, `k = n`, at slot `p`; it needs `p == n % 3`, which only the pointer line
says. Every other instance is untouched or raised. A per-slot form would make the step shift
every slot's index arithmetic: in the exercise that runs out of resource. The error points at the
per-write line, the one that breaks, not at the missing pointer line. Without the pointer line
R4 fails too, since its witness lands in slot `j` only through `p`. Placeholders: `r: Ring`.

| Experiment | Verifier |
|---|---|
| off R3 `&& r.p == r.n % 3` | ✗ postcondition `&& (forall k :: 0 <= k < r.n ==> r.stamp[k % 3] >= k)` · ✗ assertion `assert k % 3 == j;` |

The exercise's `Inv` has R3's two kinds of line, with `Issued(s)` (R2's kind of count) in place of
`n`, a timing bound in place of `>= k`, and one more line for the owed bound.

## Part 2 · `RunSafe`

Statement: every run from power-up ends in a `Safe` state:
`requires Runs(Ctl(0, 0, 0, seq(ROWS, r => 0)), cmds)` and
`ensures Safe(After(Ctl(0, 0, 0, seq(ROWS, r => 0)), cmds))`. The four milestones are the plan:
`InvInit`, `InvStep`, `InvSafe`, `InvRun`.

### From a fact per event to a fact per slot

**R4 · a witness index inside a `forall` statement** changes the **context**. The goal is per
slot `j`; the known fact is per write number `k`. The verifier uses a `forall` fact only at terms
it sees, and never invents `k`. The body names `k`, the most recent write to slot `j` among the
last three, counting on from `p`: `k := r.n - 3 + (j - r.p) % 3`. Asserting `k % 3 == j`
mentions it, and then the fact at `k` is used. `k` may be negative (slot `j` never written); the
goal still holds, since stamps are `>= 0`, so no `if` is needed. Placeholders: `r: Ring` with
`Good(r)`, `j` in `0 .. 2`.

| Experiment | Verifier |
|---|---|
| probe `assert r.stamp[j] >= r.n - 3;` | ✗ unknown |
| off R4 `assert k % 3 == j;` | ✗ forall postcondition `ensures r.stamp[j] >= r.n - 3` |

### Induction along a run

**R5 · an induction along a run that keeps an invariant** (M197's R4) changes the **context**:
the recursive call gives `Good` at the end of the shorter run from the **next** state, so the
lemma is stated for every `Good` state, not just the start. `decreases t` is the measure: the
default starts with `r`, which a step does not make smaller. `{:induction false}` turns off
Dafny's own induction, so the call is needed. The `R3_step` call is not needed in the guide (the
verifier reads `Good`'s body and redoes R3's proof inline), so it has no `◀`; in the exercise the
`InvStep` call keeps that work out of `InvRun`. Placeholders: `r: Ring`, `t: nat`; `Spin` applies
`t` steps.

| Experiment | Verifier |
|---|---|
| off R5 `decreases t` | ✗ termination `R5_spin(StepRing(r), t - 1);` |
| off R5 `R5_spin(StepRing(r), t - 1);` | ✗ postcondition `&& r.p == r.n % 3` · ✗ postcondition `&& (forall k :: 0 <= k < r.n ==> r.stamp[k % 3] >= k)` |

### Worked combination

**W1 · R4 + R5:** from the start ring, after any number of steps, every slot was written within
the last three writes. Carry `Good` along the run (R5, called once at the start), then turn it
into the per-slot claim at the end state (R4).

| Experiment | Verifier |
|---|---|
| off W1 `R5_spin(Ring(0, 0, [0, 0, 0]), t);` | ✗ precondition `&& r.p == r.n % 3` · ✗ precondition `&& (forall k :: 0 <= k < r.n ==> r.stamp[k % 3] >= k)` |
| off W1 `R4_recent(Spin(Ring(0, 0, [0, 0, 0]), t));` | ✗ postcondition `forall j :: 0 <= j < 3 ==> e.stamp[j] >= e.n - 3` |

`RunSafe` is W1 with `Inv` for `Good`, `InvRun` for `R5_spin` and `InvSafe` for `R4_recent`;
`InvSafe` adds the owed bound, which caps how far `now` is past the last REF's earliest cycle.

## Traps

- **Safe is not inductive.** A row 87 cycles old is `Safe`; one `NOP` later it is not. Prove
  `Inv` along the run and `Safe` only at the end.
- **The refresh line is per REF number, with no lower bound.** A bound on the stamp of the row
  REF `i` refreshed stays true for every `i` below the count, since a later REF to the same row
  stamps a later cycle. Limiting it to the last `ROWS` REFs (`Issued(s) - ROWS <= i`), or
  writing it per row, is also true but gives "Verification out of resource (InvStep)".
- **A missing pointer line shows up at the refresh line.** Without the pointer line, `InvStep`
  reports the refresh line, the one REF breaks, not the missing line (R3).
- **The witness is yours to name.** `InvSafe` needs the REF number of row `r`'s last refresh in
  an `assert`; without it the `forall` statement's `ensures` fails (R4). It may be negative: no
  `if` needed.
- **`{:induction false}` on `InvRun`.** Without it, Dafny's own induction proves `InvRun` with
  an empty body: still a solution, but you do not see the induction.
- **Call `InvStep` in `InvRun`.** Without it the verifier redoes `InvStep`'s proof inside `InvRun`.
  With the three-line `Inv` of SKELETON · Inv (line 2 calling `Issued(s)`) that still verifies;
  with `Issued`'s body pasted into line 2 in place of the call it runs out of resource.
- **The stub's milestones already verify.** With `Inv = true`, `InvInit`, `InvStep` and `InvRun`
  verify (any lemma about `true` does). They are not done until `Inv` is.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** It means the verifier found no proof with what it
  knows. Look for the missing fact.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a quotient or remainder by a constant | `x / tREFI`, `x % ROWS`: known with no step | R1 |
| a count no field stores | `ghost function Count(s): int { … fields … }` | R2 |
| "an event needs a token, so time has passed" | the derived count plus `tokens > 0` gives `clock >= 5 * (Spent + 1)` | R2 |
| a round-robin pointer | `&& p == n % K` in the invariant | R3 |
| a fact about slots kept by a step | per event number: `forall k :: 0 <= k < n ==> slot[k % K] …` | R3 |
| a per-slot goal from a per-event fact | `forall j \| 0 <= j < K ensures … { var k := …; assert k % K == j; }` | R4 |
| keep an invariant along a run | `if cmds != [] { Step(s, cmds[0]); Run(Next(s, cmds[0]), cmds[1..]); }`, `decreases \|cmds\|` | R5 |
| a claim about the start state | the run lemma at the start, then the safety lemma at the end state | W1 |
| try a checkpoint | on a copy: `tools/check-file <copy>` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
