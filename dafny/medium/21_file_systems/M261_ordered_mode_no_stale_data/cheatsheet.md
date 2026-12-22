# M261 · Ordered mode never exposes stale data: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas with `requires`/`ensures`, recursive functions, `if`, sequences,
slices `s[1..]`, `s[..k]` and update `s[i := v]`; the topic's crash model from E140 (`Write`,
`InBounds`, `Apply`, `Crash`). Optional: M260's `ApplySnoc`, which gives a second route to
`CrashStep` (see the Traps). **New here:** the topic's crash model put to
work on a journaling protocol; a prefix-step lemma (one more write at the back of a plan that is
applied from the front), proved by induction under `{:induction false}` with a `decreases` clause;
extensionality on a slice of a slice; a stepping-stone assert for a recursive function reached
through a wrapper; lemma calls at every point of a fixed plan; and a lemma that returns its
witness.

**The model.** `type Blk = int` (block contents), `type Disk = seq<Blk>` (block `a` holds `d[a]`),
`datatype Write = Write(addr: nat, val: Blk)` (overwrite block `addr` with `val`). An operation is
a planned `seq<Write>`; `InBounds(d, ws)` says every write addresses a block of `d`. `Apply(d, ws)`
does the writes front to back. Each write is atomic and writes reach the disk in program order, so
a crash after `k` writes leaves `Crash(d, ws, k) = Apply(d, ws[..k])`. The disk here has four
blocks: 0 is the inode's block pointer (`-1` = none, `1` = block 1), 1 the data block (it still
holds a previous owner's contents, which the file must never show), 2 the journal copy of block 0,
and 3 the commit flag. `Ordered(v)` is ext4's `data=ordered`: the data write first, then the
journaled pointer update (journal copy, commit flag, pointer in place, clear the flag).
`Writeback(v)` is `data=writeback`: the same pointer update with the data write last.
`Recover(d)` replays the journal copy into block 0 when the commit flag is set. `NoStale(r, v)`:
if the pointer in `r` is set, the data block holds `v`.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M261` checks that. To try a step of the
exercise, copy `solution.dfy` or your own file and run `tools/check-file <copy>` on it.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | on that path (an `if` branch, or the end of the lemma) the context does not give the `ensures` | the missing step: the induction call (R1), an extensionality assert (R2), a stepping stone (R3), a call at a missing point (R4), or a better witness (R5) |
| Related location: this proposition could not be proved (`r[1] == v` in `NoStale`) | the part of the predicate that fails: at some crash point the pointer is set but the data block was not shown to hold `v` | pin that crash point down with a `CrashStep` call (R4) |
| cannot prove termination; try supplying a decreases clause | a recursive call does not shrink the default measure, the parameters in order; here the first parameter (the disk) is a new value, not a smaller one | `decreases` on what does shrink, after `// END SPEC` (R1) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it; for a one-write fact, assert it about `Apply`, not `Crash` (R3) |
| a precondition for this call could not be proved | a `CrashStep` call where `k < \|ws\|` is not known, such as a call at a symbolic `k <= 5` | call at literal points `0 .. 4` (R4) |

---

## Part 1 · `CrashStep`

Statement: `Crash(d, ws, k + 1) == Crash(d, ws, k)[ws[k].addr := ws[k].val]`. The disk after
`k + 1` writes is the disk after `k` writes with write `k` done on it. This is the fact that turns
a plan into a sequence of disks, one per crash point. `Apply` peels the plan from the **front**,
while this lemma adds a write at the **back**, so neither side unfolds into the other: the proof is
an induction on `k` that peels the first write off both prefixes.

### Induction with a changing first argument

**R1 · a recursive lemma call whose first argument changes, with `decreases`** changes the **goal
list**. The call (`R1_up(f + ms[0], ms[1..])` in the guide, a call on the disk after `ws[0]` in
the exercise) is the induction hypothesis: the lemma's `ensures` at the new arguments. Under
`{:induction false}` this call is the only way to get it. The call also adds a termination goal.
Without a `decreases`, Dafny compares the parameters in order, first parameter first, and the new
floor (the new disk) is not smaller, so the goal fails. `decreases ms` (`decreases k` or
`decreases ws` in the exercise) names what does get smaller. In the exercise it goes on its own
line after `// END SPEC`, before the body. Placeholders: the elevator `Ride(f, ms)`, the moves
`ms`, all `>= 0`.

| Experiment | Verifier |
|---|---|
| off R1 `decreases ms` | ✗ termination `R1_up(f + ms[0], ms[1..]);` |
| off R1 `R1_up(f + ms[0], ms[1..]);` | ✗ postcondition `ensures Ride(f, ms) >= f` |

### A slice of a slice

**R2 · `assert s[..k][1..] == s[1..][..k - 1];`** changes the **context**. `Stop(f, ms, k)` (in the
exercise `Crash(d, ws, k)`) unfolds to `Ride` on `ms[..k]`, and `Ride` peels off the first move,
which leaves `ms[..k][1..]`. That is the first `k - 1` moves of the rest, `ms[1..][..k - 1]`, but
the verifier does not see the two as the same sequence. It knows the length and the first element
(the probes), not the equality. The assert makes it compare them element by element; afterwards
`Stop` part-way through `ms` is `Stop` part-way through `ms[1..]` from the floor after `ms[0]`.
The exercise needs it twice, once for each prefix (`k + 1` writes and `k` writes). Placeholders:
`Stop(f, ms, k) = Ride(f, ms[..k])`, `0 < k <= |ms|`.

| Experiment | Verifier |
|---|---|
| probe `assert \|ms[..k][1..]\| == k - 1;` | ✓ known |
| probe `assert ms[..k][0] == ms[0];` | ✓ known |
| off R2 `assert ms[..k][1..] == ms[1..][..k - 1];` | ✗ postcondition `ensures Stop(f, ms, k) == Stop(f + ms[0], ms[1..], k - 1)` |

### The base case: a stepping stone

**R3 · `assert Ride(f, ms[..1]) == f + ms[0];`** changes the **context**. `Stop` is not recursive,
so `Stop(f, ms, 1)` unfolds to `Ride(f, ms[..1])` by itself (the first probe). But `Ride` on a
one-move plan has to unfold **twice**: one move, then the empty rest. A `Ride` term that appears
only inside `Stop`'s body unfolds once, so the second probe fails. Written directly in an assert,
the `Ride` term unfolds twice and the assert verifies; after it, `Stop(f, ms, 1)` follows. In the
exercise this is the `k == 0` case: assert what `Apply` does with `ws[..1]`. The same fact stated
about `Crash` fails ("assertion might not hold"), like the second probe. Placeholders: `ms` with
`|ms| > 0`.

| Experiment | Verifier |
|---|---|
| probe `assert Stop(f, ms, 1) == Ride(f, ms[..1]);` | ✓ known |
| probe `assert Stop(f, ms, 1) == f + ms[0];` | ✗ unknown |
| off R3 `assert Ride(f, ms[..1]) == f + ms[0];` | ✗ postcondition `ensures Stop(f, ms, 1) == f + ms[0]` |

### Worked combination

**W1 · R1 + R2:** one more move at the end of the plan, written `ms + [m]` instead of as a prefix:
`Ride(f, ms + [m]) == Ride(f, ms) + m`. The induction is R1's. The step case peels `ms[0]` off
`ms + [m]` and needs the R2-style fact that what is left is `ms[1..] + [m]`. The base case needs
no step here (the probe): `Ride(f, ms + [m])` is written directly in the `ensures`, not reached
through a wrapper such as `Stop`, so it unfolds twice by itself. The exercise states the same idea
with prefixes, so it needs two slice facts and the R3 stepping stone.

| Experiment | Verifier |
|---|---|
| off W1 `decreases ms` | ✗ termination `W1_snoc(f + ms[0], ms[1..], m);` |
| probe `assert Ride(f, ms + [m]) == f + m;` | ✓ known |
| off W1 `assert (ms + [m])[1..] == ms[1..] + [m];` | ✗ postcondition `ensures Ride(f, ms + [m]) == Ride(f, ms) + m` |
| off W1 `W1_snoc(f + ms[0], ms[1..], m);` | ✗ postcondition `ensures Ride(f, ms + [m]) == Ride(f, ms) + m` |

## Part 2 · `OrderedSafe`

Statement: from a disk with no pointer (`d[0] == -1`) and no commit (`d[3] == 0`), for every crash
point `k <= 5` of `Ordered(v)`, the recovered disk satisfies `NoStale`. The safety argument is the
write order: the pointer can read `1` after recovery only once the commit flag or the in-place
pointer write has landed (points 3, 4, 5), and by then write 0 has put `v` in the data block.

### Every crash point of a fixed plan

**R4 · a lemma call at each point of a fixed plan** changes the **context**. A call adds the
lemma's `ensures` at the arguments given, and only there. To know the floor (in the exercise, the
disk) at every point `k = 0 .. n` of a fixed plan, pin each point down with calls at literal
arguments. Point 0 needs none: `Ride` of the empty prefix is the start (the first probe), as
`Crash(d, ws, 0)` is `d`. Each later point needs the calls that reach it (the second probe fails
before them). With every point known, the verifier splits a bounded `k` into the cases by itself:
no `if k == 0 … else if …` is needed. In the guide the points are reached with R3 and R2; in the
exercise, `CrashStep(d, Ordered(v), j)` at `j = 0 .. 4` links each point to the next. A single
call at the symbolic `k` does not work: it links `k` to `k + 1` only, and fails its precondition
when `k` may be 5. Placeholders: the plan `[3, -1]`, its stops `k <= 2`.

| Experiment | Verifier |
|---|---|
| probe `assert Stop(f, ms, 0) == f;` | ✓ known |
| probe `assert Stop(f, ms, 1) == f + 3;` | ✗ unknown |
| off R4 `R3_first(f, ms);` | ✗ postcondition `ensures Stop(f, ms, k) >= f` |
| off R4 `R2_peel(f, ms, 2);` | ✗ postcondition `ensures Stop(f, ms, k) >= f` |
| off R4 `R3_first(f + ms[0], ms[1..]);` | ✗ postcondition `ensures Stop(f, ms, k) >= f` |

## Part 3 · `WritebackUnsafe`

Statement: if the data block held something other than `v` (`d[1] != v`), return a crash point
`k <= 5` of `Writeback(v)` whose recovered disk breaks `NoStale`: the pointer is set and the data
block still holds the previous owner's contents. In `data=writeback` the journal commit makes the
pointer durable before the data write, which comes last.

### Returning the witness

**R5 · a lemma with `returns (k: nat)`** changes the **goal list**. Its `ensures` mention `k`, so
the body must give `k` a value, and the `ensures` are checked at that value. This is how a lemma
proves "there is a crash point such that …" with the point in hand: the verifier never searches
for `k` itself. The stub's placeholder `k := 0` fails (the probe: the disk before any write shows
nothing stale); the right literal, plus the facts about the disk there, makes it verify.
Placeholders: the elevator must reach `f + 2` in one move.

| Experiment | Verifier |
|---|---|
| probe `assert Ride(f, [k]) == f + 2;` | ✗ unknown |
| off R5 `k := 2;` | ✗ postcondition `ensures k < 4 && Ride(f, [k]) == f + 2` |

### Worked combination

**W2 · R4 + R5:** the same two moves as R4 in the other order, `[-1, 3]`, dip below the start at
stop 1. The lemma returns that stop (R5) and pins its floor down with one call (R4). Stop 2 is back
above the start, so returning it fails (the probe). R4 and W2 together are the shape of the
exercise: one order is safe at every point, the other is unsafe at some point.

| Experiment | Verifier |
|---|---|
| probe `k := 2;` | ✗ postcondition `ensures k <= 2 && Stop(f, [-1, 3], k) < f` |
| off W2 `R3_first(f, [-1, 3]);` | ✗ postcondition `ensures k <= 2 && Stop(f, [-1, 3], k) < f` |

## Traps

- **The default termination measure.** The recursive `CrashStep` call changes the disk, the first
  parameter, so it fails with "cannot prove termination; try supplying a decreases clause". Add
  `decreases k` (or `decreases ws`) on its own line after `// END SPEC`, before `{`.
- **`{:induction false}` is frozen on `CrashStep`.** The induction hypothesis comes only from your
  own recursive call, on the disk after `ws[0]`, `ws[1..]` and `k - 1`.
- **The `k == 0` case is not free.** Without a step it fails with the postcondition error. Assert
  the one-write fact about `Apply(d, ws[..1])`. The same fact about `Crash(d, ws, 1)` is "assertion
  might not hold": through `Crash`'s body, `Apply` unfolds only once (R3).
- **The time is for the induction from scratch.** `CrashStep` is not M260's `ApplySnoc`: it adds
  a write at the back of a *prefix*, so the direct proof needs two slice facts and a stepping
  stone. If you solved M260 you may copy its `ApplySnoc` (signature and proof) above `CrashStep`
  as a helper; then `CrashStep` is `assert ws[..k + 1] == ws[..k] + [ws[k]];` and one call
  `ApplySnoc(d, ws[..k], ws[k]);`. Without that rewrite assert: the postcondition error.
- **Two slice facts, not one.** The step case peels `ws[0]` off both `ws[..k + 1]` and `ws[..k]`.
  Leaving out either extensionality assert gives the postcondition error.
- **No case split on `k` is needed in `OrderedSafe`,** but every one of the five `CrashStep`
  calls is. Leaving out any one gives the postcondition error, with related location `r[1] == v`
  in `NoStale`. A single call `CrashStep(d, Ordered(v), k)` at the symbolic `k` also fails, with
  "a precondition for this call could not be proved" besides.
- **Pick a crash point where recovery sets the pointer.** Point 1 (only the journal copy written)
  is not one: there is no commit yet, so `Recover` leaves the pointer at `-1`. Points 2, 3 and 4 all
  work, each with the `CrashStep` calls for the writes before it. Point 5 does not: the data has
  been written.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| induction on a plan whose first argument changes | a recursive call on the new disk, `ws[1..]`, `k - 1`, and `decreases k` after `// END SPEC` | R1 |
| peel the first element off a prefix | `assert s[..k][1..] == s[1..][..k - 1];` | R2 |
| unfold a recursive function reached through a wrapper | assert the fact about the recursive function itself: `assert Apply(d, ws[..1]) == …;` | R3 |
| one more element at the end, written with `+` | `assert (s + [x])[1..] == s[1..] + [x];` before the recursive call | W1 |
| a prefix step from a back-append lemma | `assert s[..k + 1] == s[..k] + [s[k]];`, then the W1-style lemma on `s[..k]`, `s[k]` | W1 |
| know the state at every point of a fixed plan | one step-lemma call per point, at literal arguments; no case split | R4 |
| prove "some point works" | `returns (k: nat)`, then `k := <literal>;` and the facts about that point | R5 |
| a crash point that breaks the property | the first point where recovery sees the commit but the data is not written | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
