# H113 · Feed recovery with reorder buffer and snapshot: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method or lemma **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, `requires`/`ensures`, `while` and `for` loops with invariants,
datatypes, sequences and slices `s[..k]`, sets and maps (`m[k := v]`, `k in m`, `m - {k}`).
Classes with `var` fields, `ghost predicate Valid() reads this` and `modifies this` (M192). M194's
feed model: the log, `Apply`, `Replay`, and the unfold step for a fold that peels off the last
entry. **New here:** a class whose invariant is tied to a `ghost const` log, a drain loop with a
membership guard and an explicit measure, a loop invariant weaker than the class invariant,
`old(f)` inside a loop invariant, what a caller learns from a method call on an object, a map
comprehension that prunes a map, and a set-comprehension membership that brings a witness in.

**The feed model** (the conventions of this topic). Prices are integer ticks (`int`), quantities
integer lots (`nat`); there are no floats. A market-data feed is the exchange's log of book
changes, each with a **sequence number** `seqNo` (log entry `j` has seqNo `j + 1`). The subset
here is ITCH-style (Nasdaq's market-data protocol) `Add`/`Modify`/`Delete` order messages, plus
recovery: a **reorder buffer** and **snapshots**. The book is a `map<nat, Entry>` from order id to
price and quantity; `Replay(log)` is the book after the whole log. The network between exchange
and handler is one of this topic's four frozen channel models, worded the same in every problem:
FIFO; at-least-once (duplicates, no loss, no reorder of first copies); reorder + duplicate with no
loss (`forall r :: r in rx <==> r in log`); or loss + duplicate + reorder. Messages are never
corrupted: every received message is a faithful copy of its log entry
(`rx[k].op == log[rx[k].seqNo - 1]`), which is `FaithfulMsg(log, rx[k])`. The no-loss formula is
the topic's generic wording, for a channel whose messages and log entries have one type. It does
not type-check here: `rx: seq<Msg>` holds messages and `log: seq<Op>` holds ops. So this problem
writes the same model as faithfulness plus coverage: `Faithful(log, rx)`, and every seqNo
`1..|log|` is in `SeqNos(rx)`. `Receive` takes any faithful message and `Snapshot` any correct
snapshot (`s <= |log|`, `snap == Replay(log[..s])`), so each step is safe under the lossy model
too. Only `RunAll`, the end-to-end theorem, assumes **reorder + duplicate with no loss**.

**Recovery.** M194's handler stops at the first gap. A real feed handler (for example a client of
ITCH, or of CME's MDP 3.0, the Market Data Platform feed of the CME futures exchange) keeps going:
a message that arrives early waits in a reorder buffer keyed by its seqNo, and when the missing
message arrives the handler applies it and then **drains** the buffer, applying every buffered
message that now continues the run. If messages are really lost, the handler asks the exchange's
recovery channel for a **snapshot**: the whole book as of some seqNo `s`. It installs the book,
jumps to `s + 1`, throws away the buffered messages the snapshot already covers, and drains. A
snapshot that is not ahead of the handler (`s < next`: it covers nothing the handler has not
applied) is ignored. The proof obligation that ties it together: nothing buffered is ever lost, so
if every seqNo arrives at least once, in any order, the handler ends with the whole log applied.
This problem proves that end to end only for the no-loss channel (RunAll). For a lossy feed it
proves each step's contract: Receive and Snapshot keep `Valid()` and lose nothing, but no theorem
here says a lossy feed plus snapshots ends with the whole log applied.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny H113` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | on that path (an `if` branch, the loop exit) the known facts do not give that `ensures` | an invariant, a callee `ensures`, or an `assert` that supplies the missing fact |
| Related location: this proposition could not be proved | points into `Valid()` or `Loose()` at the conjunct that fails | the step that supplies that conjunct (a ReplaySnoc call, a prune, a Drain call) |
| a precondition for this call could not be proved (+ `requires Loose()` or `requires Valid()`) | the state before `Drain()` or `h.Receive(…)` is not known to satisfy its `requires` | the step before the call (ReplaySnoc, the prune), or the invariant `h.Valid()` |
| this loop invariant could not be proved on entry | the invariant is false before the first pass | a weaker invariant (R3) |
| this invariant could not be proved to be maintained by the loop | invariant + guard, then one pass, do not give the invariant again | a step in the body (ReplaySnoc, removing `next` from `buf`) |
| cannot prove termination; try supplying a decreases clause for the loop | the guard is not a comparison, so Dafny guessed no measure | `decreases \|log\| + 1 - next` (R2) |
| Verification out of resource (Handler.Drain) | the verifier gave up within the limit | a cheaper measure: `\|log\| + 1 - next`, not `\|buf\|` |
| a ghost const field is allowed only in specification contexts | code reads `log` | read the message's own `m.op` or `buf[next]` |
| a call to a ghost function is allowed only in specification contexts | code calls `Replay` | `Apply` in code, `Replay` in invariants |

---

## Part 1 · `Drain` (milestones `ReplaySnoc`, `Loose`, `Drain`)

Statement: none in the spec; Drain is the shared piece of Receive and Snapshot, given as a
milestone. It starts in `Loose()`: Valid() except that `next` itself may be buffered, which is the
state right after the handler applied message `next` and moved on. It applies the buffered run that
starts at `next` and ends in `Valid()`, with `next` never moved back and every message buffered at
entry either applied (`t < next`) or still buffered. ReplaySnoc, the first milestone, is the unfold
step for `Replay` on `log[..n + 1]`.

### Unfolding the replay

**R1 · `assert vs[..k + 1][..k] == vs[..k];`** changes the **context**. A fold that peels off the
last entry (`Tally` in the guide, `Replay` in the exercise) unfolds on `vs[..k + 1]` only once the
verifier knows that `vs[..k + 1]` without its last element is `vs[..k]`. It does not see that by
itself. The assert makes it compare the two sequences element by element (extensionality), and then
`Tally(vs[..k + 1])` unfolds to `Bump(Tally(vs[..k]), vs[k])`. In the exercise this is ReplaySnoc,
called at `next - 1` before each apply. Placeholders: `vs: seq<nat>`, `k < |vs|`.

| Experiment | Verifier |
|---|---|
| off R1 `assert vs[..k + 1][..k] == vs[..k];` | ✗ postcondition `ensures Tally(vs[..k + 1]) == Bump(Tally(vs[..k]), vs[k])` |

### Termination of a membership loop

**R2 · `decreases e` on a loop** changes the **goal list**. Dafny guesses a measure only from a
comparison guard (`i < n` gives `n - i`). For a guard such as `h in rungs` or `next in buf` it
guesses none and cannot prove termination. With `decreases top + 1 - h` it proves two goals: every
pass lowers the measure, and the measure is `>= 0` at the start of every pass. Here the guard
`h in rungs` and the requires `r <= top` give `h <= top` there (the probe). In the exercise the
measure is `|log| + 1 - next`; `Loose()` bounds every buffered seqNo by `|log|`, so the guard
`next in buf` gives `next <= |log|`. Placeholders: `rungs: set<nat>`, `top: nat`.

| Experiment | Verifier |
|---|---|
| off R2 `decreases top + 1 - h` | ✗ termination `while h in rungs` |
| probe `assert h <= top;` | ✓ known |

### An invariant weaker than the class invariant

**R3 · a loose loop invariant** changes the **goal list**. The postcondition says every flag left
is strictly ahead of `q`. That is false at entry when `q` itself has a flag, and false again after
any pass that lands on one, so it cannot be the invariant: it fails on entry (the probe). The
invariant is the loose form (`q <= t`). At the exit the negated guard `q !in left` turns `q <= t`
into `q < t`. The invariant's bound `<= top` also keeps the measure `>= 0`, which is why the
step's row has two errors. In the exercise the loose form is the milestone `Loose()`, and
`Valid()` is the strict one: `invariant Valid()` fails on entry exactly as the probe does.
Placeholders: `flags: set<nat>`, the start `p`, the bound `top`.

| Experiment | Verifier |
|---|---|
| off R3 `invariant forall t :: t in left ==> q <= t <= top` | ✗ postcondition `ensures forall t :: t in left ==> q < t` · ✗ termination `decreases top + 1 - q` |
| probe `invariant forall t :: t in left ==> q < t` | ✗ invariant on entry `invariant forall t :: t in left ==> q < t` |

### The entry state inside a loop

**R4 · `old(e)` in a loop invariant** changes the **goal list**. In a method, `old(tr.flags)` is
the field's value when the **method** started, also inside a loop. So an invariant can relate the
current state to the entry state, here: every flag planted at entry is behind the hiker or still
planted (the **no-loss** clause). A loop that writes an object forgets every fact about its fields
that no invariant keeps: after R4's `for` loop not even `old(tr.at) <= tr.at` is known (the probe).
Placeholders: a `Trail` with fields `at` and `flags`, `n` steps.

| Experiment | Verifier |
|---|---|
| off R4 `invariant forall t :: t in old(tr.flags) ==> t < tr.at \|\| t in tr.flags` | ✗ postcondition `ensures forall t :: t in old(tr.flags) ==> t < tr.at \|\| t in tr.flags` |
| probe `assert old(tr.at) <= tr.at;` | ✗ unknown |

### Worked combination

**W1 · R2 + R3 + R4:** `W1_walk(tr)` walks on while the hiker's post has a flag, collecting each
one: the drain loop on a trail. At entry the hiker may stand on a flag (`at <= t`); at the end every
flag is strictly ahead (`at < t`). The measure is the distance past the last post (R2), the first
invariant is the loose form (R3), and the second is the no-loss clause with `old` (R4). The probe
after the loop holds with no invariant, unlike R4's: Dafny knows that a loop's measure,
`last + 1 - at`, never exceeds its value on entry, so `at` never went down. That is why the
exercise's `ensures old(next) <= next` needs no invariant with the measure `|log| + 1 - next`.

| Experiment | Verifier |
|---|---|
| off W1 `invariant forall t :: t in tr.flags ==> tr.at <= t <= tr.last` | ✗ postcondition `ensures forall t :: t in tr.flags ==> tr.at < t <= tr.last` · ✗ termination `decreases tr.last + 1 - tr.at` |
| off W1 `invariant forall t :: t in old(tr.flags) ==> t < tr.at \|\| t in tr.flags` | ✗ postcondition `ensures forall t :: t in old(tr.flags) ==> t < tr.at \|\| t in tr.flags` |
| off W1 `decreases tr.last + 1 - tr.at` | ✗ termination `while tr.at in tr.flags` |
| probe `assert tr.at >= old(tr.at);` | ✓ known |

The exercise's Drain is W1 with two more things in each pass: the book follows the log
(`Loose`'s book conjunct, kept by a ReplaySnoc call before `Apply`), and the applied message
leaves the buffer (`buf - {next}`). Its loose invariant is `Loose()` itself.

## Part 2 · `Receive`

Statement: `Receive(m)` takes one faithful message. `m.seqNo == next`: apply it and drain. Later:
buffer it. Earlier: drop it (a duplicate). It keeps `Valid()`, never moves `next` back, loses no
buffered message, and leaves `m` itself applied or buffered (`m.seqNo < next || m.seqNo in buf`).

### What a caller learns

**R5 · a call `a.Stick(x);` on an object** changes the **context**: afterwards the caller knows
`Stick`'s `ensures` about `a`'s fields, and nothing else. `modifies this` lets `Stick` change every
field, and the caller never sees the body. So a fact the caller needs about the old contents, here
that the stamps already stuck stay stuck, must be an `ensures`. The second probe fails for the same
reason: no `ensures` says what else is in the album. In the exercise, Receive and Snapshot learn
about `this` after `Drain()` only from Drain's three `ensures`. Its no-loss clause and
`old(next) <= next` are what give their own last ensures, and RunAll in turn knows only Receive's.
Placeholders: an `Album` with `stamps: set<nat>` and `Valid()` (`0 !in stamps`).

| Experiment | Verifier |
|---|---|
| off R5 `ensures old(stamps) <= stamps` | ✗ postcondition `ensures 1 in a.stamps` · ✗ invariant maintained `invariant forall k :: 0 <= k < i ==> ts[k].no in a.stamps` |
| probe `assert 2 in a.stamps;` | ✓ known |
| probe `assert a.stamps == {1, 2};` | ✗ unknown |

The second failure of the off row is in W2, which also calls `Stick`.

## Part 3 · `Snapshot`

Statement: `Snapshot(s, snap)` gets the exchange's book after seqNo `s` (`snap == Replay(log[..s])`).
If it is ahead of the handler (`next <= s`) it installs it: `book := snap`, `next := s + 1`, the
buffered messages with seqNo `<= s` are discarded, and the buffer drains. A snapshot not ahead
(`s < next`) is ignored; that is a no-op guard, not a precondition. The guard `next - 1 <= s`
also verifies: at `s = next - 1` the snapshot equals the current book, so installing it changes
nothing. Same ensures as Receive, plus `s < next`.

### Pruning a map

**R6 · a map comprehension `map d | d in shelf && d > today :: shelf[d]`** changes the
**context**: its keys are exactly the `d` with `d in shelf && d > today`, and each keeps `shelf`'s
value, with no step. The range must bound `d` (here by `shelf`'s keys). In the exercise the prune
keeps the seqNos above `s`. Placeholders: a pantry `shelf: map<nat, nat>` from a best-before day to
a number of jars, `today: nat`.

| Experiment | Verifier |
|---|---|
| probe `assert today !in keep;` | ✓ known |
| probe `assert keep == shelf;` | ✗ unknown |

## Part 4 · `RunAll`

Statement: under reorder + duplicate with no loss (`Faithful(log, rx)`, and every seqNo
`1..|log|` in `SeqNos(rx)`), a new handler for `log` (`fresh(h)`: allocated by this call) that
receives `rx` in order ends `Valid()` with `h.log == log`, `h.next == |log| + 1` and
`h.book == Replay(log)`. Snapshots are not needed when nothing is lost.

### A membership that brings a witness

**R7 · `assert n in Nums(ts);`** changes the **context**. A requires
`forall m :: 1 <= m <= 9 ==> m in Nums(ts)` is used only at a term `m in Nums(ts)` already in the
proof, and the goal `n == 0 || n > 9` mentions none. The assert puts one in, at `n`. Membership in
the set comprehension `set k | 0 <= k < |ts| :: ts[k].no` then gives an index `k` with
`ts[k].no == n` (the probe, no `:|` needed), and the term `ts[k]` instantiates the second requires.
The `if` makes it a proof by contradiction: inside it the facts clash, so only `n == 0 || n > 9`
is left. In the exercise, `h.next in SeqNos(rx)` plays this role, the coverage invariant the
second requires, and `Valid()` the clash. Placeholders: raffle tickets `ts: seq<Ticket>`, a set
`used`, a number `n !in used`.

| Experiment | Verifier |
|---|---|
| off R7 `assert n in Nums(ts);` | ✗ postcondition `ensures n == 0 \|\| n > 9` |
| probe `assert exists k :: 0 <= k < \|ts\| && ts[k].no == n;` | ✓ known |

### Worked combination

**W2 · R5 + R7:** stick every drawn ticket's number into a new album. The loop calls a method on
the album, so it keeps only what an invariant says about the album's fields: `a.Valid()`, which
`Stick` requires, and "every ticket so far is stuck", which `Stick`'s ensures keep (R5). At the end
one membership assert brings in a ticket numbered 7 (R7).

| Experiment | Verifier |
|---|---|
| off W2 `invariant a.Valid()` | ✗ precondition `requires Valid() && x > 0` |
| off W2 `invariant forall k :: 0 <= k < i ==> ts[k].no in a.stamps` | ✗ postcondition `ensures 7 in a.stamps` |
| off W2 `assert 7 in Nums(ts);` | ✗ postcondition `ensures 7 in a.stamps` |

RunAll is W2 with the handler for the album: `invariant h.Valid()`, the coverage invariant
(every `rx[k]` already received is below `h.next` or in `h.buf`), the membership assert inside
`if h.next <= |log| { … }`, and one R1-style step, `assert log[..|log|] == log;`, for the book.

## Traps

- **`Valid()` is too strong inside the drain loop** (R3). `invariant Valid()` fails on entry,
  related location Valid's buf conjunct: right after an apply, `next` may itself be buffered. Use
  `Loose()`, with `next <= s` for `next < s`.
- **The measure `|buf|` runs out of resource.** `decreases |buf|` is true (each pass removes one
  key), but Drain then gives "Verification out of resource (Handler.Drain)". Use `|log| + 1 - next`,
  which also gives `old(next) <= next` for free (W1's probe). Without any `decreases`: "cannot
  prove termination; try supplying a decreases clause for the loop".
- **Drain's ensures are all its callers know** (R5). Delete its no-loss ensures (on a copy) and
  both Receive and Snapshot fail on their own no-loss ensures. Delete `old(next) <= next` and
  Receive fails on `old(next) <= next` and `m.seqNo < next || m.seqNo in buf`, Snapshot on
  `old(next) <= next` and `s < next`: 4 errors. The short `./check` output shows only the
  last errors of a long report in full, and one line for each earlier place; count them on the
  "finished with … N errors" line, or use `./check -v`.
- **Call ReplaySnoc before the apply, at `next - 1`.** Without it Receive fails at `Drain()`, "a
  precondition for this call could not be proved", related location Loose's book conjunct; in
  Drain the loop invariant `Loose()` is "not maintained".
- **The stale-snapshot guard is `next <= s`.** No guard moves `next` back (`s = 0` at `next = 3`):
  the postcondition error on `old(next) <= next`. `next < s` ignores a snapshot at `s = next`: the
  postcondition error on `s < next`.
- **Prune exactly `t > s`.** Keeping `s` itself (`t >= s`) or not pruning breaks Drain's
  precondition (Loose's buf conjunct); dropping `s + 1` too (`t > s + 1`) loses a message: the
  postcondition error on the no-loss ensures.
- **Buffer every `m.seqNo > next`.** Buffering only `m.seqNo > next + 1` drops message `next + 1`:
  the postcondition error on `m.seqNo < next || m.seqNo in buf`.
- **`log` is a ghost const.** Code that reads it is rejected before verification: "a ghost const
  field is allowed only in specification contexts". Code applies `m.op` and `buf[next]`, which
  Valid() ties to the log. `old(log)` in an ensures gives the warning "Argument to 'old' does not
  dereference the mutable heap, so this use of 'old' has no effect", and warnings fail the
  checker: a `const` never changes, so write `log`.
- **No `decreases *`.** Dafny proves partial correctness: a method declared `decreases *` whose
  body loops forever satisfies every `ensures`. The frozen `MustTerminate` at the end of the file
  calls Receive, Snapshot and RunAll and is itself required to terminate. So `decreases *` on any
  of them, or on Drain (which they call), is rejected before verification: "a call to a possibly
  non-terminating method is allowed only if the calling method is also declared (with 'decreases
  \*') to be possibly non-terminating" at the call. A `while … decreases *` inside a method
  without it gives "a possibly infinite loop is allowed only if the enclosing method is declared
  (with 'decreases \*') to be possibly non-terminating".
- **Write "some received message has seqNo s" through `SeqNos(rx)`.** The spec's requires uses
  `s in SeqNos(rx)`. Written as `exists k :: 0 <= k < |rx| && rx[k].seqNo == s` it gives "Could not
  find a trigger for this quantifier" (a warning, so the checker fails), and the R7 assert no longer
  works. Use the set function in your own helpers too.
- **RunAll's loop forgets the handler** (W2). Without `invariant h.Valid()`, `h.Receive(rx[i])`
  fails its precondition: 5 errors, four of them at that call with related locations in Valid's
  body, one on `ensures fresh(h) && h.Valid() && h.log == log`.
- **A failed `ensures` is assumed while the later ones are checked.** Dafny checks every `ensures`
  on a path in order and reports each one that fails, but after a failure it assumes that clause.
  Without the coverage invariant RunAll reports only `ensures h.next == |log| + 1`: the book
  `ensures` below it passes because `h.next == |log| + 1` is then assumed (with Valid() and the
  extensionality assert it gives the book). Remove the extensionality assert as well and both
  are reported. A later `ensures` that passes is proved only given the earlier ones: fix the
  earliest error first, then re-check.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a
  probe can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier found no proof with what it
  knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| unfold `Replay` one entry | `assert log[..n + 1][..n] == log[..n];` (the milestone ReplaySnoc) | R1 |
| terminate a membership loop | `while next in buf decreases \|log\| + 1 - next` | R2 |
| a loop invariant weaker than `Valid()` | `Loose()`: `next <= s` for `next < s` | R3 |
| nothing lost since entry | `invariant forall t :: t in old(buf) ==> t < next \|\| t in buf` | R4 |
| `next` never goes back | free from the measure `\|log\| + 1 - next`; else an invariant | W1 |
| what a caller knows after `Drain()` | exactly Drain's `ensures` | R5 |
| prune a map | `buf := map t \| t in buf && t > s :: buf[t];` | R6 |
| a witness from a set comprehension | `assert x in SeqNos(rx);` (gives `rx[k].seqNo == x` for some `k`) | R7 |
| a loop that calls methods on an object | `invariant h.Valid()` plus what the caller needs | W2 |
| turn `log[..\|log\|]` into `log` | `assert log[..\|log\|] == log;` | R1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
