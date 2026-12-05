# H126 · Crash-atomic log append over RDMA: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas, `requires`/`ensures`, datatypes and update syntax `s.(f := v)`,
sequences, slices `s[..k]` and `s + t`; a recursive lemma call as an induction hypothesis with
`{:induction false}` (M209); M214's persistent-memory model and its front-recursive fold `ApplyW`
with a mask. **New here:** a program written as data (a `seq<Verb>` you build) and run by a fold
that peels off the LAST verb; induction on the length of a prefix of that program; a frame lemma
over a fold that peels off the FIRST element; the tail of a sequence comprehension; rewriting a
whole-length prefix `s[..|s|]` into `s`; writing a one-element fold out on its literal list; and
splitting a proof into phases by the prefix length.

**The domain in one paragraph.** An RDMA WRITE copies data from a client into a server's memory
without the server's CPU. On an RC (reliable connected) queue pair the WRITE's completion means the
data is *placed*: visible, but possibly still in the NIC or a volatile cache in front of persistent
memory (PM), and lost if the power fails. IBTA 1.5's FLUSH verb (persistence placement) completes
only when every earlier WRITE on that QP is in PM. Worse, if the power fails while writes are
still pending, an arbitrary subset of them has made it to PM. The model writes that subset as a
mask (M214) and applies the kept writes in issue order; here every pending write has its own
address, so their order does not matter. To append to a log in PM (cell 0 holds the length,
the entries follow), the client must make sure no subset ever shows a log that is neither the old
nor the new one. The named subset: one RC QP in RTS (the other states RESET, INIT, RTR, ERR and the
seven ModifyQP edges are in the GOAL and are not used), RDMA WRITE and FLUSH only, 8-byte cells
written atomically, requests executed in issue order (a per-QP FIFO: RC hides Drop and Dup, and
nothing is reordered). One more model assumption: the client posts the verb after a FLUSH only once
that FLUSH has completed. In-order execution alone does not give this, since a later WRITE need not
wait for an earlier FLUSH to finish; real logs either wait for the FLUSH completion, as here, or
commit the tail with the 8-byte ATOMIC WRITE that IBTA 1.5 adds next to FLUSH. Not modeled: READ,
SEND, atomics (ATOMIC WRITE included), posts in ERR being flushed, memory windows, zero-length
requests.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny H126` checks that. To try a step on the
exercise itself, work on a copy and run `tools/check-file <copy>`.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | on this path the verifier lacks a fact: an unfolded prefix, the induction hypothesis, a rewritten sequence, or the state at some prefix | R1's extensionality assert, the recursive call (R2, R3), a rewriting assert (R4, R5), the written-out fold (R6), or a call to the milestone that computes the state |
| Related location: this is the postcondition that could not be proved | the `ensures` clause (or, for `TailPhase`, the one state equation) that fails | look at that clause only: the other clauses are proved |
| assertion might not hold | the asserted fact is not known there | the step that would supply it; a probe that fails shows the gap |
| upper bound below lower bound or above length of sequence | a slice `s[..k]` where `k <= \|s\|` is not known; with the stub `[]`, every prefix of `AppendProg(n, entries)` longer than 0 | a length fact (the program's length), or the real program |
| a precondition for this call could not be proved | a lemma is called where its `requires` is not known, e.g. `FrameBelow` with a mask whose length is not known to match the pending list | call the milestone that computes the state first (`DataPrefix`) |
| Verification out of resource | the verifier gave up, usually because a step it needs is missing and it searched too long | add the missing assert; split the goal |

---

## Part 1 · `AppendProg`

Statement: the body of `AppendProg(n, entries)`, the verbs that append `entries` to a log of length
`n`. It is ordinary code over `n` and `entries` only; it never sees the memory. Write it as a
sequence of verbs: a comprehension `seq(|entries|, i requires 0 <= i < |entries| => …)` (like the
guide's `Fill`, R4) for the per-entry writes, then single verbs appended with `+`.

The design question is the order. `Recover` reads cell 0 first, so the tail write is the commit
point: once it is in PM, the new entries must already be there. A crash may keep any subset of the
writes not yet flushed, so "the entries before the tail" holds only if a `Flush` separates them.
The two lemmas then check your choice: `AppendCrashAtomic` alone is satisfied by the empty program
(nothing ever changes), and `AppendDurable` rules it out.

## Part 2 · `AppendDurable` (and the milestones)

Statement: from any `s` with `Holds(s, L)`, running the whole program leaves nothing pending, and
`Recover` gives `L + entries`. The milestones compute the state at every prefix: `RunSnoc` (one more
verb), `DataPrefix` (the data phase), `FrameBelow` (cells below an address survive), `Placed` (all
data writes applied), `TailPhase` (the last three prefixes).

### One more verb at the end

**R1 · `assert cs[..k + 1][..k] == cs[..k];`** changes the **context**. A fold that peels off the
last element (`Tally` in the guide, `Run` in the exercise) unfolds `Tally(st, cs[..k + 1])` to
`Tally(st, cs[..k + 1][..k])` plus the last click. The verifier does not see by itself that
`cs[..k + 1][..k]` is `cs[..k]`; the assert makes it compare the two element by element
(extensionality). This is `RunSnoc` in one line. Placeholders: `st: int`, `cs: seq<int>`,
`k: nat` with `k < |cs|`.

| Experiment | Verifier |
|---|---|
| probe `assert \|cs[..k + 1]\| == k + 1;` | ✓ known |
| off R1 `assert cs[..k + 1][..k] == cs[..k];` | ✗ postcondition `ensures Tally(st, cs[..k + 1]) == Tally(st, cs[..k]) + cs[k]` |

### Every prefix of a fixed program

**R2 · induction on a prefix length `k`** changes the **context**. A fact about every prefix
`Prog(n)[..k]` is proved from the fact at `k - 1`: the recursive call at `k - 1` is the induction
hypothesis (with `{:induction false}` there is no other), and R1's lemma at `k - 1` unfolds the
prefix of length `k` by one element. The element at `k - 1` of a comprehension (or of a
comprehension with more appended, as `Prog(n)` and `AppendProg` are) is known by itself. This is
`DataPrefix`. Placeholders: `n k: nat` with `k <= n`; `Prog(n)` is `n` clicks of 2, then a 5.

| Experiment | Verifier |
|---|---|
| probe `assert Prog(n)[k - 1] == 2;` | ✓ known |
| off R2 `R2_prefix(n, k - 1);` | ✗ postcondition `ensures Tally(0, Prog(n)[..k]) == 2 * k` |
| off R2 `R1_unfold(0, Prog(n), k - 1);` | ✗ postcondition `ensures Tally(0, Prog(n)[..k]) == 2 * k` |

### Cells the writes never touch

**R3 · a frame lemma by induction on a first-element fold** changes the **context**. `PutAll` (like
`ApplyW`) carries out the first order and passes the new row on. If every order is at a locker
`lo` or above, the lockers below `lo` never change, whether an order is carried out or not. For
one order the verifier knows it (the probe: a slice below an updated index is unchanged). For the
list, the recursive call goes at the row the first order leaves, `Put(row, os[0], c[0])`, with
`os[1..]` and `c[1..]`; a call at `row` would be about a fold that never happens. This is
`FrameBelow`. Placeholders: `row: seq<int>`, `os: seq<Order>`, `c: seq<bool>`, `lo: nat`.

| Experiment | Verifier |
|---|---|
| probe `assert Put(row, os[0], c[0])[..lo] == row[..lo];` | ✓ known |
| off R3 `R3_frame(Put(row, os[0], c[0]), os[1..], c[1..], lo);` | ✗ postcondition `ensures PutAll(row, os, c)[..lo] == row[..lo]` |

### The tail of a comprehension

**R4 · `assert Fill(lo, items)[1..] == Fill(lo + 1, items[1..]);`** changes the **context**.
Unfolding `PutAll` one level leaves it about `Fill(lo, items)[1..]` and `AllYes(|items|)[1..]`.
To the verifier these are not the comprehensions you would write for them, `Fill(lo + 1,
items[1..])` and `AllYes(|items| - 1)`, so a lemma about the latter does not apply. One assert
each, proved element by element with no help, lets it rewrite them. The first element needs no
step. `Fill` is built like the exercise's `DataW`, `AllYes` like `AllTrue`. Placeholders:
`row: seq<int>`, `lo: nat`, `items: seq<int>` nonempty.

| Experiment | Verifier |
|---|---|
| probe `assert Fill(lo, items)[0] == Order(lo, items[0]);` | ✓ known |
| off R4 `assert Fill(lo, items)[1..] == Fill(lo + 1, items[1..]);` | ✗ postcondition `== PutAll(Put(row, Order(lo, items[0]), true), Fill(lo + 1, items[1..]), AllYes(\|items\| - 1))` |
| off R4 `assert AllYes(\|items\|)[1..] == AllYes(\|items\| - 1);` | ✗ postcondition `== PutAll(Put(row, Order(lo, items[0]), true), Fill(lo + 1, items[1..]), AllYes(\|items\| - 1))` |

**W1 · R4 + R3's call shape:** carrying out every order of `Fill(lo, items)` puts the items into
lockers `lo .. lo + |items| - 1` and leaves the rest alone. Induction on `items`: R4's two asserts,
then the call at `lo + 1` and `items[1..]` on the row with locker `lo` already filled. `Placed` has
exactly this shape, with `DataW` for `Fill`, `AllTrue` for `AllYes` and `1 + n` for `lo`.

| Experiment | Verifier |
|---|---|
| off W1 `assert Fill(lo, items)[1..] == Fill(lo + 1, items[1..]);` | ✗ postcondition `ensures PutAll(row, Fill(lo, items), AllYes(\|items\|)) == row[..lo] + items + row[lo + \|items\|..]` |
| off W1 `assert AllYes(\|items\|)[1..] == AllYes(\|items\| - 1);` | ✗ postcondition `ensures PutAll(row, Fill(lo, items), AllYes(\|items\|)) == row[..lo] + items + row[lo + \|items\|..]` |
| probe `assert row[lo := items[0]][..lo] == row[..lo];` | ✓ known |
| off W1 `W1_fill(row[lo := items[0]], lo + 1, items[1..]);` | ✗ postcondition `ensures PutAll(row, Fill(lo, items), AllYes(\|items\|)) == row[..lo] + items + row[lo + \|items\|..]` |

### A prefix that is the whole sequence

**R5 · `assert items[..m] == items;`** (with `m == |items|`) changes the **context**. A lemma about
`Fill(lo, items[..m])` says nothing about `Fill(lo, items)` until the verifier knows the arguments
are equal, and it does not rewrite inside a function by itself. The equation is provable (the
probe), but only asserting it makes the rewrite happen. `TailPhase` needs this between
`DataPrefix` at `m` (about `DataW(n, entries[..m])`) and `Placed` (about `DataW(n, entries)`), and
`AppendDurable` needs it once more: `TailPhase` speaks of `Run` on the prefix of length `m + 3`,
the `ensures` of `Run` on the whole program. Placeholders: `row: seq<int>`, `lo m: nat`,
`items: seq<int>`.

| Experiment | Verifier |
|---|---|
| probe `assert items[..m] == items;` | ✓ known |
| off R5 `assert items[..m] == items;` | ✗ postcondition `ensures PutAll(row, Fill(lo, items[..m]), AllYes(m)) == PutAll(row, Fill(lo, items), AllYes(m))` |

## Part 3 · `AppendCrashAtomic`

Statement: for every prefix length `k` of the program and every crash mask of the pending list's
length, `Recover` after the crash gives `L` or `L + entries`. The proof splits on `k` into phases;
in each the milestones give the state, and only the phase with exactly one pending write needs more.

### One pending write

**R6 · writing a one-element fold out on its literal list** changes the **context**. In the guide,
`Blackout(s, c)` is `PutAll(s.row, s.queue, c)` with `s.queue` only known to equal `[o]`; in the
exercise, `Crash` of the state `TailPhase` gives for the prefix of length `m + 2`, with the tail
write `[W(0, n + m)]` pending. Reached that way, the verifier does not evaluate the fold, not even
for one element (both probes fail). The assert names `PutAll(row, [o], c)` with its one-level
unfolding, which ends at the empty lists; afterwards the result is `Put(row, o, c[0])`, and both
values of `c[0]` are covered. Placeholders: `s: Shelf`, `row: seq<int>`, `o: Order`, `c: seq<bool>`
of length 1.

| Experiment | Verifier |
|---|---|
| probe `assert Blackout(s, c) == Put(row, o, c[0]);` | ✗ assertion `assert Blackout(s, c) == Put(row, o, c[0]);` |
| probe `assert c == [true] \|\| c == [false];` | ✗ assertion `assert c == [true] \|\| c == [false];` |
| off R6 `assert PutAll(row, [o], c) == PutAll(Put(row, o, c[0]), [], []);` | ✗ postcondition `ensures Blackout(s, c) == row \|\| Blackout(s, c) == row[o.slot := o.item]` |

`TailPhase`'s last assert does a related job for the final FLUSH, but states the result directly,
`assert ApplyW(P1, [W(0, n + m)], AllTrue(1)) == P1[0 := n + m];`, without writing out the
one-level unfolding: with the mask known to be `AllTrue(1)` that is enough.

### Phases

**W2 · R1 + R2: the prefixes of a program, split on `k`.** For `k <= n` the prefix lies inside the
first part, and R2's lemma at `k` gives it. For `k == n + 1`, R2's lemma at `n` gives the first `n`
clicks and R1's lemma at `n` adds the last one; the verifier knows `Prog(n)[..n + 1]` is the whole
program. Write the phases as separate cases, `if k <= n { … } else { … }`. The exercise has four
phases: `k <= m` (data writes pending: `DataPrefix`, then `FrameBelow` with `lo = 1 + n`), and
`k == m + 1`, `m + 2`, `m + 3` (all from `TailPhase`; only `m + 2` needs R6). Before splitting
the last three, assert what `Recover` gives on the only two memories they can leave,
`Recover(P1) == L` and `Recover(P1[0 := n + m]) == L + entries`: each case is then short, and the
proof no longer depends on the solver's seed (see Traps).

| Experiment | Verifier |
|---|---|
| off W2 `R2_prefix(n, k);` | ✗ postcondition `ensures Tally(0, Prog(n)[..k]) == (if k <= n then 2 * k else 2 * n + 5)` |
| probe `assert Prog(n)[..k] == Prog(n);` | ✓ known |
| off W2 `R2_prefix(n, n);` | ✗ postcondition `ensures Tally(0, Prog(n)[..k]) == (if k <= n then 2 * k else 2 * n + 5)` |
| off W2 `R1_unfold(0, Prog(n), n);` | ✗ postcondition `ensures Tally(0, Prog(n)[..k]) == (if k <= n then 2 * k else 2 * n + 5)` |

## Traps

- **The empty program passes half the spec.** `AppendCrashAtomic` holds for `[]`: nothing pending,
  nothing changed, `Recover` gives `L`. `AppendDurable` is what forces the entries in; the stub
  fails only there among the two spec lemmas.
- **The tail before the data FLUSH is wrong.** With the data writes and the tail write pending
  together, the mask that keeps only the tail write gives a log of the new length whose new cells
  hold whatever was there before: from the empty log, with entries `[7]` and cell 1 holding 0,
  `Write(1, 7), Write(0, 1)` and the mask `[false, true]` recover `[0]`. No proof exists;
  `AppendCrashAtomic` is false for that program.
- **Other correct programs are accepted.** A FLUSH after every entry, for example, also meets both
  lemmas, with a longer proof. The milestones are written for data, FLUSH, tail, FLUSH; change them
  if your program differs.
- **`Run` and `ApplyW` peel off opposite ends.** `Run` takes the LAST verb off, so prefixes
  `prog[..k]` unfold with R1's assert; `ApplyW` takes the FIRST write off, so its hypothesis is at
  the memory after the first write (R3), and its tails need R4's asserts.
- **`{:induction false}` on the recursive milestones.** Without it Dafny may add an induction
  hypothesis of its own; with it the only one is your recursive call. The spec lemmas need no
  attribute: neither is proved by induction.
- **`DataW(n, entries[..k])`, not `DataW(n, entries)[..k]`.** `DataPrefix` states the pending list
  as `DataW` of a prefix of `entries`. At `k = m` it must meet `Placed`, which is about
  `DataW(n, entries)`: R5's assert `entries[..m] == entries` connects them.
- **A proof that passes only by luck.** Without the two `Recover` asserts before the tail-phase
  split, `AppendCrashAtomic` verifies at the given settings but fails for some solver seeds
  (measured: about 1 in 50, more if `P1` is declared inside the `if`), with "a postcondition could
  not be proved" at `if k == m + 2`. A small change in your text can have the same effect as a new
  seed. If a case that "needs nothing" fails, state the fact it needs as an assert.
- **The 8-byte tail cell is atomic by assumption.** The model writes cell 0 as one value; a real
  log whose header spans two words would need a different commit (a checksum or a second flag).
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a program as a sequence of verbs | `seq(\|e\|, i requires 0 <= i < \|e\| => Write(…, e[i])) + [Flush, …]` | R4 |
| unfold `Run` on a prefix of length `k + 1` | `assert prog[..k + 1][..k] == prog[..k];` | R1 |
| a fact about every prefix `prog[..k]` | `{:induction false}` lemma; for `k > 0`: `L(…, k - 1); RunSnoc(s, prog, k - 1);` | R2 |
| cells below `lo` survive any masked writes at `lo` and above | `FrameBelow(ApplyOne(pm, ws[0], mask[0]), ws[1..], mask[1..], lo);` for `\|ws\| > 0` | R3 |
| unfold a fold on a comprehension | `assert DataW(n, e)[1..] == DataW(n + 1, e[1..]);` and `assert AllTrue(\|e\|)[1..] == AllTrue(\|e\| - 1);` | R4, W1 |
| a whole-length prefix as the sequence | `assert e[..m] == e;` with `m == \|e\|`; `assert P[..m + 3] == P;` | R5 |
| `ApplyW` on one pending write | `assert ApplyW(pm, [w], mask) == ApplyW(ApplyOne(pm, w, mask[0]), [], []);` | R6 |
| phases of a program | `if k <= m { … } else { …; if k == m + 2 { … } }` (separate cases) | W2 |
| keep the tail-phase cases stable | before the split: `assert Recover(P1) == L;` and `assert Recover(P1[0 := n + m]) == L + entries;` | W2 |
| try a step on the exercise | a copy of `problem.dfy`, then `tools/check-file <copy>` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
