# M238 · Cyclic PID allocation: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is the method whose name starts with
**Rn** there (R1 is `R1_back_free`, R2 `R2_leave`, R3 `R3_seat`, W1 `W1_last_free`).
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, `requires`/`ensures`, `for` loops with invariants, arrays,
sequences and slices `a[..]`, `modifies` and `old`, ghost functions. **New here:** a `return`
from inside a loop with a `-1` sentinel after it, a write just before that `return` (which the
loop head never sees), a wraparound index written as a case split, and a loop invariant indexed
by a scan position (a ghost function of the index) rather than by the index itself.

**Symbols.** A **PID** (process identifier) names a process. The kernel keeps a bitmap of the
PIDs in use, and **pid_max** is the number of PIDs (`/proc/sys/kernel/pid_max`). Linux hands PIDs
out **cyclically** (`alloc_pid`, through `idr_alloc_cyclic`): the search starts just after the PID
handed out last, so a PID that has just been freed is not handed out again at once, which would
confuse a program still holding the old number.

| Name | Meaning |
|---|---|
| `used: array<bool>` | the PID bitmap; `used[p]` says PID `p` is taken |
| `n = used.Length` | pid_max: the PIDs are `0, …, n-1` |
| `last` | the PID handed out last; `RESERVED <= last < n` |
| `RESERVED` | 2, a small stand-in for Linux's `RESERVED_PIDS` (300). PIDs below it belong to boot-time processes; after a wrap the scan restarts at `RESERVED`, never at 0 |
| scan order | `last + 1, …, n-1`, then `RESERVED, …, last`: every PID in `RESERVED, …, n-1` exactly once, `last` itself at the end |
| `ScanPos(last, p, n)` | PID `p`'s position in the scan order: position 0 is `last + 1` (or `RESERVED` when `last = n - 1`), position `n - RESERVED - 1` is `last`. Ghost: specs and invariants only |
| `pid` | `AllocPid`'s result: the PID taken, or `-1` when every PID in `RESERVED, …, n-1` is used (Linux returns `-EAGAIN`) |
| `old(used[..])[pid := true]` | the bitmap as it was, with entry `pid` set to `true` |

AllocPid is one atomic step under the kernel lock: nothing else runs while it does. The subset
is one PID namespace and a fixed pid_max. The caller stores the result as the next `last`.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M238` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | at that `return` (or the end), what the verifier knows does not imply that `ensures` | the invariant that supplies the missing fact (R1), or the missing write (R2) |
| this invariant could not be proved to be maintained by the loop | invariant + bounds at the start of the body, then the body, do not give the invariant for `k + 1` | check that the body visits the PID at position `k`: the wrap and the start (R3) |
| index out of range | `used[p]` with `p` not known to be in `0 .. n - 1` | the loop should make only `n - RESERVED` passes; otherwise the wrap is wrong |
| non-ghost variable cannot be assigned a value that depends on a ghost | code computes a value from a ghost function (`var p :\| … ScanPos(…) …`) | compute `p` from `k` with arithmetic (R3) |
| assignment to array element is not allowed in this context, because the statement is in a ghost context | an `if` that tests a ghost function makes its branch ghost, so its write (and `return`) is rejected | test only compiled values (`!used[p]`) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `AllocPid`

Statement: scan the PIDs in the scan order, starting after `last`, and take the first free one:
set its entry to `true` and return it. Nothing else in the bitmap changes, and every PID that
comes before it in the scan order was used. If every PID in `RESERVED, …, n-1` is used, return
`-1` and leave the bitmap unchanged. The "every PID before it was used" postcondition rules out
taking the lowest free PID, or any free PID other than the first in scan order; the `-1`
postcondition rules out giving up while a PID is free.

### Leaving a loop early, and an invariant by scan position

**R1 · a `return` inside a loop, and an invariant indexed by scan position** change the **goal
list**. At a `return` every `ensures` is a goal, proved from the invariant, the loop bounds and the
`if` test; the invariant is not checked on that pass. The code after the loop runs only when the
loop ran to the end, so it knows the invariant at the last value. When the postconditions speak of
a scan order through a position function, the invariant says the same thing: every element at a
position below `k` has been checked. One pass keeps it, because exactly one element has position
`k`, the one the pass looks at; the verifier sees that by itself for a linear or case-split
position function. In the exercise the position function is `ScanPos`, and `k` counts
`n - RESERVED` positions. Placeholders: `taken: array<bool>`, the scan "from the back of the row",
`FromBack(s, n) = n - 1 - s`.

| Experiment | Verifier |
|---|---|
| off R1 `invariant forall j :: 0 <= j < n && FromBack(j, n) < k ==> taken[j]` | ✗ postcondition `ensures s != -1 ==> forall j :: 0 <= j < taken.Length && FromBack(j, taken.Length) < FromBack(s, taken.Length) ==> taken[j]` · ✗ postcondition `ensures s == -1 ==> forall j :: 0 <= j < taken.Length ==> taken[j]` |
| probe `assert FromBack(seat, n) == k;` | ✓ known |
| probe `assert forall j :: 0 <= j < n ==> taken[j];` | ✓ known |

The first probe is the position of the seat the pass looks at, known with no step. The second sits
after the loop: the invariant at `k = n` covers every seat, since every position is below `n`.

### A write just before `return`

**R2 · a write followed by `return` inside a loop** changes the **context**. The verifier forgets
an array's cells at the loop head only because of writes on the way back to the loop head. A
write followed by `return` never goes back there, so at the loop
head the array is still the one the method started with, with no "unchanged" invariant, and at
the `return` it is that array with one cell changed. A write that the loop continues after, even
one that stores the value already there, makes the loop head forget every cell: that is the second
probe, a broken alternative. In the exercise the write `used[p] := true;` is followed by `return p;`,
so the bitmap needs no frame invariant. Placeholders: `taken: array<bool>`, "the first guest from
the front leaves".

| Experiment | Verifier |
|---|---|
| probe `assert taken[..] == old(taken[..]);` | ✓ known |
| probe `taken[i] := taken[i];` | ✗ postcondition `ensures s != -1 ==> 0 <= s < taken.Length && old(taken[s]) && taken[..] == old(taken[..])[s := false]` · ✗ postcondition `ensures s == -1 ==> taken[..] == old(taken[..])` |
| off R2 `taken[i] := false;` | ✗ postcondition `ensures s != -1 ==> 0 <= s < taken.Length && old(taken[s]) && taken[..] == old(taken[..])[s := false]` |

### A wraparound index

**R3 · a wraparound index written as a case split** changes the **context**. After
`s := from + 1 + k; if s >= n { s := s - n; }` the verifier knows `s` on each path. A position
function written with its own if-then-else (`Clockwise` here, `ScanPos` in the exercise) splits the
same way, so `0 <= s < n` and the position `k` need no lemma. The if-then-else expression says the
same as the `if` statement, and so does the `%` form (the two `assert` probes). Starting one seat
too early, at `from` instead of `from + 1`, is the broken alternative. In the exercise the wrap
lands on `RESERVED`, not on 0, so the wrapped branch must be worked out from `ScanPos`'s second
case. Placeholders: a round table of `n`
seats, the host's start seat `from`, a position `0 <= k < n`.

| Experiment | Verifier |
|---|---|
| off R3 `if s >= n { s := s - n; }` | ✗ postcondition `ensures 0 <= s < n && Clockwise(from, s, n) == k` |
| probe `assert s == (if from + 1 + k < n then from + 1 + k else from + 1 + k - n);` | ✓ known |
| probe `assert s == (from + 1 + k) % n;` | ✓ known |
| probe `s := if from + k < n then from + k else from + k - n;` | ✗ postcondition `ensures 0 <= s < n && Clockwise(from, s, n) == k` |

### Worked combination

**W1 · R1 + R3, with no early exit:** the free seat that comes *last* when the host walks clockwise
from `from`, or `-1` if every seat is taken. The loop visits every position `k`, computes the seat
there as in R3, and carries its answer in `best` instead of returning. So its three invariants are
about `best`: while `best` is `-1`, every seat already passed is taken (R1's invariant); once set,
`best` is a free seat already passed; and every seat passed after it is taken. No write happens,
so R2 does not apply. The exercise stops at the first free PID instead, so it needs only the first
kind of invariant, and its `return` replaces `best`.

| Experiment | Verifier |
|---|---|
| off W1 `invariant best == -1 ==> forall j :: 0 <= j < n && Clockwise(from, j, n) < k ==> taken[j]` | ✗ postcondition `ensures best == -1 ==> forall j :: 0 <= j < taken.Length ==> taken[j]` |
| off W1 `invariant best != -1 ==> 0 <= best < n && !taken[best] && Clockwise(from, best, n) < k` | ✗ postcondition `ensures best != -1 ==> 0 <= best < taken.Length && !taken[best]` |
| off W1 `invariant best != -1 ==> forall j :: 0 <= j < n && Clockwise(from, best, n) < Clockwise(from, j, n) < k ==> taken[j]` | ✗ postcondition `ensures best != -1 ==> forall j :: 0 <= j < taken.Length && Clockwise(from, j, taken.Length) > Clockwise(from, best, taken.Length) ==> taken[j]` |
| probe `assert Clockwise(from, seat, n) == k;` | ✓ known |

## Traps

- **The wrap lands on `RESERVED`, not on 0.** Copying R3's wrap unchanged hands out PIDs 0 and 1:
  the invariant is "not maintained" and the postcondition `RESERVED <= pid < used.Length` fails (R3).
- **Start at `last + 1`.** Starting at `last` visits `last` twice and misses `last + 1`: the
  invariant is "not maintained" and the scan-order postcondition fails.
- **`n - RESERVED` passes, not `n`.** `for k := 0 to n` computes PIDs past the end of the table:
  "index out of range" at `used[p]`.
- **`ScanPos` is ghost.** Code may not compute with it: `var p :| … ScanPos(last, p, n) == k;` is
  rejected ("non-ghost variable cannot be assigned a value that depends on a ghost"), and an `if`
  that tests `ScanPos` makes its branch ghost, so the write and the `return` inside it are rejected
  ("… because the statement is in a ghost context"). Compute `p` from `k` with arithmetic.
- **No "unchanged" invariant is needed.** The only write is followed by `return`, so the loop head
  never sees it (R2). An extra `invariant used[..] == old(used[..])` is true and harmless.
- **Any of R3's three forms works.** An if-then-else expression, an `if` statement and a `%`
  form of the wrap all verify at the strict limit. What ran out of resource in an early draft was
  a position function written with `%`; `ScanPos` is a case split for that reason.
- **Two loops also work.** One loop over `last + 1, …, n-1` and a second over `RESERVED, …, last`,
  each with "every PID passed so far is used" as an invariant over PID ranges, verifies too: the
  second loop keeps what the first learned, because neither writes on the way back to its head.
  The one-loop version is the shape the scan order describes, and its single invariant is stated
  exactly as the postcondition is.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| leave a loop with an answer | `if … { …; return x; }` in the body | R1 |
| the "nothing found" answer | `return -1;` after the loop | R1 |
| "every element already scanned was checked" | `invariant forall j :: … && Pos(j) < k ==> …`, with `Pos` the spec's position function | R1 |
| an index that wraps around | a case split: `if s >= n { s := s - n; }`, or the same as an if-then-else expression | R3 |
| relate an index to its position | nothing, when the index's case split matches the position function's own | R3 |
| keep an array known across the loop | nothing, when the only write is followed by `return` | R2 |
| an array with one entry changed | `old(a[..])[i := v]` (specs only) | R2 |
| try a checkpoint | copy the file, run `tools/check-file <copy>` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
