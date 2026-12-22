# H120 · TLB shootdown on three cores: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** M202's moves: a protocol as a ghost state machine (`Enabled`, a `Next` function,
`Runs`/`After` over a sequence of ops) with an inductive invariant written as one conjunct per
line, frozen step lemmas with empty bodies, and a counterexample run with stepping stones. M197's
induction over a run from any related pair (`{:induction false}`, `decreases |ops|`). **New
here:** designing the inductive invariant yourself (hard protocol rule: only `Next`, `Boot` and
`Safety` are frozen); per-core state as a sequence with one entry per core, quantified by a
subset-type binder; an injectivity line; a disjunctive "current, or stale on
a core still pending" line, for TLB entries and for walks in flight; and a witness for a negated
`forall` (`!Safety`).

**TLB shootdown.** A TLB (translation lookaside buffer) is a core's cache of page-table entries,
VPN (virtual page number) to PFN (physical frame number). When the kernel unmaps a page, every
core that may cache the translation must flush it before the frame goes back to the allocator;
otherwise a core keeps reading and writing a frame that now belongs to someone else (a use after
unmap). The initiator flushes its own TLB and sends an IPI (inter-processor interrupt) to the
others; each handler flushes and acknowledges, and the last acknowledgment lets the frame be
freed. The race this problem is about: a page walk takes two steps, so a core can read the old
`pt[v]` before the unmap and install it after. Two frozen guards close it: `StartUnmap` waits for
the initiator's own walk, and `Ack` runs only between instructions, so a pending core finishes
its walk (installing the stale entry) before its handler flushes it.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny H120` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`, then "this proposition could not be proved" at a line inside a predicate) | at the end of the lemma, the context does not imply that `ensures`; the last related location is the line of the predicate that fails | in `InvStep`: the line named broke in some step; add the fact about the old state that rules the bad state out (often a line elsewhere, not the one named) |
| a precondition for this call could not be proved (+ related location: a line of `Inv`) | a call needs `Inv` at a state where that line is not known | call the lemma that gives it first (`InvRun` before `InvSafe`) |
| function precondition could not be proved | a function such as `After`/`Final` is applied where its `requires` (`Runs`/`Adds` there) is not known | assert the predicate at that suffix first |
| index out of range | `s.walk[c]` with `0 <= c < 3` not known | give the binder its type: `forall c: Core :: …` |
| cannot prove termination; try supplying a decreases clause | the recursive call does not shrink the default measure (the state comes first) | `decreases \|ops\|` |
| assertion might not hold | the asserted fact is not known there | a stepping stone closer to the end of the run, or the step it needs |

---

## Part 1 · `RunsAreSafe` and its milestones

Statement: every state that a run from `Boot(free)` reaches is safe: no TLB entry and no walk in
flight maps a free frame, and every TLB entry is current or stale on a pending core. You write
`Inv` and prove `InitInv`, `InvStep`, `InvSafe` (all empty bodies once `Inv` is right) and
`InvRun`, then call them.

### Per-core state

**R1 · `forall i: Desk :: P(memo[i])` over a sequence with one entry per desk** changes the **goal
list**: every `memo[i]` in the line adds the goal `0 <= i < |memo|`. The subset type gives
`0 <= i < 3`, so the line needs `|memo| == 3` known; in the exercise `requires WF(s)` gives it for
`s.tlb` and `s.walk`. An untyped binder ranges over every `int` and its index fails whatever the
`requires` says. Updating one entry, `memo[j := m]`, keeps the others with no step. Placeholders:
`memo: seq<map<int, int>>` (three speed-dial lists), `who`, `j: Desk`, `m`.

| Experiment | Verifier |
|---|---|
| off R1 `requires \|memo\| == 3` | ✗ index `who in memo[i]` |
| probe `&& (forall i :: who in memo[i])` | ✗ index `&& (forall i :: who in memo[i])` · ✗ postcondition `ensures AllListed(memo[j := m], who)` |
| probe `assert memo[j := m][j] == m;` | ✓ known |
| probe `assert forall i: Desk :: i != j ==> memo[j := m][i] == memo[i];` | ✓ known |

A binder over map keys needs no type: `forall c: Core, v :: v in s.tlb[c] ==> …` types `c` only;
`v in s.tlb[c]` makes the lookup safe.

### Removing one mapping

**R2 · an injectivity line `forall a, b :: a in m && b in m && m[a] == m[b] ==> a == b`** changes
the **context**: after removing one key `k`, the value `m[k]` is no longer a value of `m - {k}`,
because no other key had it. Without the line another key may share it. In the exercise
`StartUnmap` removes one VPN from `pt`. Placeholders: `m: map<int, int>`, `k`.

| Experiment | Verifier |
|---|---|
| off R2 `requires OneToOne(m)` | ✗ postcondition `ensures forall a :: a in m - {k} ==> (m - {k})[a] != m[k]` |
| probe `assert forall a :: a in m - {k} ==> a != k;` | ✓ known |

### Two reasons to be fine

**R3 · a disjunctive line "A \|\| B"** changes the **context** where it is known: each entry is
fine for one of two reasons. A step that breaks `A` for some entries keeps the line only if it
makes `B` true for exactly those entries. In the guide, `k` leaves the directory, so every copy
of `k`'s entry stops being `Fresh` and is kept by `B`, "it is `k`'s old entry". In the exercise
`A` is `Current` and `B` is `StaleOnPending`; `StartUnmap` makes `B` true by marking the other
cores pending with the unmapped pair. Placeholders: `dir` (the directory), `memo`, `k`.

| Experiment | Verifier |
|---|---|
| off R3 `requires forall i: Desk, who :: who in memo[i] ==> Fresh(dir, who, memo[i][who])` | ✗ postcondition `ensures forall i: Desk, who :: who in memo[i] ==>` |
| probe `assert forall i: Desk, who :: who in memo[i] ==> Fresh(dir - {k}, who, memo[i][who]);` | ✗ unknown |

**W1 · R1 + R3:** a recall of `k`'s old extension `x` is in progress and `w` is the set of desks
that have not confirmed. Desk `j` confirms: it deletes `k` from its list and leaves `w`. The line
is kept because the deletion removes exactly the entries whose only reason was "`j` in `w`". This
is the exercise's `Ack`. Confirming without deleting (the probe) breaks the line.

| Experiment | Verifier |
|---|---|
| off W1 `requires FreshOrWaiting(dir, memo, k, x, w)` | ✗ postcondition `ensures FreshOrWaiting(dir, memo[j := memo[j] - {k}], k, x, w - {j})` |
| probe `assert FreshOrWaiting(dir, memo, k, x, w - {j});` | ✗ unknown |

**Designing `Inv` (no entry: this is the exercise).** Start from what `InvSafe` asks (Safety's
third line), run `InvStep` with empty body, and read the last related location: it is the line a
step broke. Ask which step breaks it from which state, and what fact about the old state rules
that state out. Write that fact as a new line. The error then usually moves to the new line, until
none is left. The fact is often *not* the line named. With Safety's third line and the same
promise for walks, `InvStep` verifies and `InvSafe` fails only on Safety's two free lines: that
is where the other lines start.

### From the invariant to every state of a run

**R4 · induction over a run from ANY good state** changes the **context**: the recursive call at
the state after the first step is the induction hypothesis for the rest of the run. With
`{:induction false}` that call is the only hypothesis. `decreases |ds|` is the measure; the
default measure starts with the state, which a step does not make smaller. A run from one fixed
start is then one call of the general lemma. In the exercise: `InvRun(s, ops)` for every `s` with
`Inv`, and `RunsAreSafe` calls it at `Boot(free)`. Placeholders: `Push`, `Goes`, `Ends` (a tally
that never goes down).

| Experiment | Verifier |
|---|---|
| off R4 `decreases \|ds\|` | ✗ termination `R4_run(Push(x, ds[0]), ds[1..]);` |
| off R4 `R4_run(Push(x, ds[0]), ds[1..]);` | ✗ postcondition `ensures Ends(x, ds) >= 0` |
| off R4 `R4_run(0, ds);` | ✗ postcondition `ensures Ends(0, ds) >= 0` |

## Part 2 · `LocalUnmapIsUnsafe`

Statement: the buggy kernel `NextLocal` (its `StartUnmap` flushes only the initiator and marks
nobody pending) has a run from `Boot({p})` that ends in a state that is not safe. The run is the
race of the GOAL: another core caches the translation, the unmap does not reach it, and `Finish`
frees the frame at once.

**R5 · a witness for a negated `forall`** changes the **context**. `!AllSmall(m)` means some key
breaks the line: an `exists` in disguise, and the verifier never invents the key. Asserting the
bad key's facts (it is a key; its value is too big) puts the term in, and the negation follows.
In the exercise `!Safety(s5)`: assert that core 1's TLB holds the VPN and that its frame is in
`s5.free`. Placeholders: `AllSmall`, `Grow(m, k)` (sets `k` to 12).

| Experiment | Verifier |
|---|---|
| off R5 `assert 4 in Grow(Grow(m, 3), 4) && Grow(Grow(m, 3), 4)[4] >= 10;` | ✗ postcondition `ensures !AllSmall(Grow(Grow(m, 3), 4))` |

**R6 · a stepping-stone assert along a written run** changes the **context**. From the goal
`Goes(x, ds)` the verifier unfolds the recursive predicate about two levels by itself; a run of
five needs one assert at a suffix further on (here the state after three steps). The slice of a
written sequence is known with no step. In the exercise `RunsLocal(s3, ops[3..])` plays this
role. Placeholders: `x`, `k > 0`.

| Experiment | Verifier |
|---|---|
| probe `assert ds[3..] == [k, k];` | ✓ known |
| off R6 `assert Goes(Push(Push(Push(x, k), k), k), ds[3..]);` | ✗ postcondition `ensures Goes(x, [k, k, k, k, k])` |

**W2 · R5 + R6:** some run of `Adds` (insert key `k` with value `5 * k`) from the empty map ends
with a value of 10 or more. The witness is a written sequence of five keys. Name the state after
each step, assert the bad key of the end state (R5), then the stones from the end back to the
start: `Adds` on a suffix and on the whole run, `Final` on two suffixes and on the whole run.
`Final` requires `Adds`, so `Adds` comes first. Here every stone is needed; in the exercise
some turn out redundant, and writing all of them always verifies.

| Experiment | Verifier |
|---|---|
| off W2 `assert a + 4 in m5 && m5[a + 4] >= 10;` | ✗ postcondition `ensures exists ks :: Adds(map[], ks) && !AllSmall(Final(map[], ks))` |
| off W2 `assert Adds(m3, ks[3..]);` | ✗ assertion `assert Adds(m0, ks);` · ✗ precondition `assert Final(m2, ks[2..]) == m5;` |
| off W2 `assert Adds(m0, ks);` | ✗ postcondition `ensures exists ks :: Adds(map[], ks) && !AllSmall(Final(map[], ks))` |
| off W2 `assert Final(m4, ks[4..]) == m5;` | ✗ assertion `assert Final(m2, ks[2..]) == m5;` |
| off W2 `assert Final(m2, ks[2..]) == m5;` | ✗ assertion `assert Final(m0, ks) == m5;` |
| off W2 `assert Final(m0, ks) == m5;` | ✗ postcondition `ensures exists ks :: Adds(map[], ks) && !AllSmall(Final(map[], ks))` |

Without the `Adds` stone on the suffix, two later stones fail: the whole-run `Adds` and the
precondition of a `Final` stone. Read the first error, and put the stone back.

## Traps

- **Safety is not inductive.** `Inv` = Safety's third line alone fails at `InvStep` (related
  location: that line): a `WalkFinish` installs a pair that `Inv` said nothing about. Walks in
  flight need the same promise as TLB entries.
- **The error points at the line that breaks, not at the missing one.** In the solution, removing
  one line can make `InvStep` fail at a different line, which the missing one protected. Ask
  which step breaks the named line, from which state, and rule that state out.
- **Type the core binder.** `forall c :: s.walk[c].Some? ==> …` is "index out of range" on that
  line; write `forall c: Core :: …`. A VPN binder guarded by `v in s.pt` needs no type.
- **The step lemmas have empty bodies.** If `InvStep` fails, `Inv` is too weak (or wrong); proof
  steps there would only hide which line is missing.
- **`{:induction false}` on `InvRun`.** It turns off Dafny's automatic induction. Without it,
  `InvRun` verifies with an empty body: Dafny inducts on `ops` by itself. With it, the recursive
  call is the induction hypothesis, and you write it.
- **State the run lemma for every state with `Inv`.** An induction stated from `Boot(free)` only
  fails at the second step, where the state is no longer `Boot`. Keep `decreases |ops|`: the
  default measure starts with the state, and the recursive call fails termination.
- **The walking core must not be the unmapping core.** `StartUnmap` waits for the initiator's
  own walk, and its flush then removes the entry: that run is legal but ends safe, and the
  witness assert is "assertion might not hold".
- **The verifier unfolds `RunsLocal` and `AfterLocal` only a level or two from a goal.** Build up
  from the end of the run (R6, W2). `AfterLocal` requires `RunsLocal`, so assert `RunsLocal` on a
  suffix before `AfterLocal` there.
- **`!Safety(s5)` needs the bad entry asserted** (R5): without it, every stone verifies and only
  the postcondition fails.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** It means the verifier found no proof with what it
  knows. Look for the missing fact.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a fact about every core's state | `&& (forall c: Core :: P(s.walk[c]))`, with `\|s.walk\| == 3` known | R1 |
| a fact about every TLB entry of every core | `&& (forall c: Core, v :: v in s.tlb[c] ==> P(c, v, s.tlb[c][v]))` | R1 |
| removing a key removes its value | an injectivity line `forall a, b :: a in m && b in m && m[a] == m[b] ==> a == b` | R2 |
| entries fine for one of two reasons | `&& (forall … ==> A(…) \|\| B(…))`; the step that breaks `A` makes `B` true | R3 |
| a desk/core leaves the waiting set | delete its stale entry in the same step | W1 |
| find the next invariant line | empty `InvStep`, read the last related location, ask which step breaks it | |
| an invariant along every run | `lemma {:induction false} L(s, ops) requires Inv(s) …` + `decreases \|ops\|` + recursive call at the next state | R4 |
| a run from the start state | one call of the general lemma there | R4 |
| prove `!AllP(m)` (a negated forall) | `assert k in m && !P(m[k]);` at the bad key | R5 |
| unfold a recursive predicate along a written run | name each state, then assert it at suffixes, last first | R6, W2 |
| a function that requires the predicate | assert the predicate at that suffix first | W2 |
| try a checkpoint | on a copy: `tools/check-file <copy>` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
