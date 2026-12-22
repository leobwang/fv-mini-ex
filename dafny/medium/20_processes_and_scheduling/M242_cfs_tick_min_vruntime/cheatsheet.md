# M242 · CFS tick and monotone min_vruntime: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is the method or lemma whose name
starts with **Rn** there (R1 is `R1_last_best`, R2 `R2_write`, R3 `R3_unfold`, R4 `R4_best`, R5
`R5_unknown` and `R5_bound`, W1 `W1_bonus`).
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, `requires`/`ensures`, `for` loops with invariants, arrays,
sequences and slices, ghost functions; and from M236, `modifies a`, `old(a[k])` in specs and
invariants, and the two invariants of a loop that rewrites an array in place. **New here:** a
running index with a tie-break, one cell write seen as a sequence update
`old(a[..])[k := v]`, a recursive ghost function of a nonempty sequence followed by a compiled
running value, and an ordering fact about that function carried as a loop invariant.

**Symbols.** Linux's **CFS** (Completely Fair Scheduler) gives every runnable task a
**vruntime**: the CPU time it has received, scaled by its weight. At nice level 0 (weight
`NICE_0`, the only weight here) one time unit of running adds one to the vruntime. CFS always runs the
task with the smallest vruntime (`pick_next_entity` takes the leftmost task of its red-black
tree). At each scheduler tick, `update_curr` adds the time run to that task's vruntime, and
`update_min_vruntime` moves the run queue's **min_vruntime** up to the smallest vruntime, never
down. New and woken tasks are placed relative to min_vruntime, which is why it must never
decrease.

| Name | Meaning |
|---|---|
| `vr: array<int>` | the run queue: `vr[t]` is task `t`'s vruntime, in time units |
| `minv` | the queue's min_vruntime before this call to `Tick` |
| `SLICE` | 4: the most time units one call to `Tick` may charge, and the width of the window |
| `d` | how many time units the picked task runs in this call to `Tick`, `0 <= d <= SLICE` |
| `Min(x, y)`, `Max(x, y)` | the smaller and larger of two ints; compiled, so code may call them |
| `MinSeq(s)` | the smallest element of a nonempty sequence, peeling off the last element; ghost (specs and invariants only) |
| `InWindow(s, m)` | every element of `s` lies between `m` and `m + SLICE` |
| `vr[..]` | the queue as a `seq<int>`; `vr[..][t]` is `vr[t]` |
| `old(vr[t])`, `old(vr[..])` | task `t`'s vruntime, and the whole queue, when `Tick` started |
| `k` | `Tick`'s first result: the picked task |
| `newMin` | `Tick`'s second result: the new min_vruntime |

Tick is one atomic step under the kernel lock: nothing else runs while it does. The subset is
`pick_next_entity`, then `update_curr`, then `update_min_vruntime`, with every task at weight
`NICE_0`: no other weights, no sleeper credit for woken tasks, and no EEVDF lag (Linux 6.6 replaced
CFS's pick with EEVDF). Two simplifications: Linux breaks a tie by red-black-tree insertion order,
while here the lowest index wins; and Linux charges the running task (`update_curr`) before it picks
the next one, while here one call picks, then charges the picked task. `InWindow` is a modeling
invariant, not a Linux guarantee: it says no task has run more than `SLICE` time units ahead of the
floor, and the exercise shows that one call to `Tick` with `d <= SLICE` keeps it.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M242` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end does not imply that `ensures` | an invariant or `assert` that supplies the missing fact |
| … + related location "this proposition could not be proved" inside `InWindow` | the `ensures InWindow(…)` failed, and the related location is the `forall` in `InWindow`'s body | find which half (`m <= s[i]` or `s[i] <= m + SLICE`) and which slot lacks a fact |
| this invariant could not be proved to be maintained by the loop | invariant + guard at the start of the body, then the body, do not give the invariant for `i + 1` | a step in the body (R3), a stronger invariant, or the right test (R1) |
| index out of range | `a[k]` with `k` not known to be in `0 .. a.Length - 1` | the bound invariant `0 <= k < i` (R1) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |
| a call to a ghost function is allowed only in specification contexts | code called `MinSeq` | keep a compiled running value instead (R4) |
| out-parameter 'newMin', which is subject to definite-assignment rules, might be uninitialized | a result is never assigned on some path | assign it at the end |

---

## Part 1 · `Tick`

Statement: the queue is in the window of `minv`, and `0 <= d <= SLICE`. `Tick` returns the task
`k` with the smallest vruntime, the lowest index on a tie (the first two `ensures` say "smallest",
the third "lowest index"). It adds `d` to `vr[k]` and changes nothing else (the `vr[..]`
postcondition). It returns `newMin`, the larger of `minv` and the smallest new vruntime, so the
floor never decreases. And the queue is in the window of `newMin`. The last postcondition is a
theorem, not a definition: it follows from the others, but the verifier needs the right facts.

### Picking the task

**R1 · a running index with a tie-break** changes the **goal list**: the loop needs three
invariants. `k` is read as `a[k]`, so it needs a bound, `0 <= k < i`; without it every `a[k]` is
"index out of range". "`a[k]` is a best so far" (`a[j] <= a[k]` for every visited `j`) is the main
one. On a tie the test decides which index is kept: `>=` moves `k` to the later one, so the guide
keeps the **last** best, and the third invariant says so (every visited index after `k` is
strictly lower). The exercise wants the minimum and the **lowest** index, so both the test and
the third invariant turn round. Placeholders: `a: array<int>` of scores, nonempty.

| Experiment | Verifier |
|---|---|
| off R1 `invariant 0 <= k < i` | ✗ postcondition `ensures 0 <= k < a.Length` · ✗ index `invariant forall j :: 0 <= j < i ==> a[j] <= a[k]` · ✗ index `if a[i] >= a[k] {` |
| off R1 `invariant forall j :: 0 <= j < i ==> a[j] <= a[k]` | ✗ postcondition `ensures forall j :: 0 <= j < a.Length ==> a[j] <= a[k]` |
| off R1 `invariant forall j :: k < j < i ==> a[j] < a[k]` | ✗ postcondition `ensures forall j :: k < j < a.Length ==> a[j] < a[k]` |
| probe `assert a[i] < a[k] \|\| a[k] < a[i];` | ✗ unknown |

The probe is why a tie-break exists: two players may have the same score, so "the best" is not
one index until the test picks one.

### Charging the picked task

**R2 · one write `a[k] := a[k] + d`** changes the **context**. Afterwards the array as a sequence
is the old one with entry `k` replaced, `a[..] == old(a[..])[k := old(a[k]) + d]`, with no step.
What was known about the cells before the write is now known about `old(a[j])`, and about `a[j]`
only for the other cells. Placeholders: `a: array<int>`, `0 <= k < a.Length` holding a best
score, any `d`.

| Experiment | Verifier |
|---|---|
| off R2 `a[k] := a[k] + d;` | ✗ postcondition `ensures a[..] == old(a[..])[k := old(a[k]) + d]` |
| probe `assert forall j :: 0 <= j < a.Length && j != k ==> a[j] == old(a[j]);` | ✓ known |
| probe `assert forall j :: 0 <= j < a.Length ==> old(a[j]) <= old(a[k]);` | ✓ known |
| probe `assert forall j :: 0 <= j < a.Length ==> a[j] <= a[k];` | ✗ unknown |

The last probe is unknown, not false for every `d`: with `d < 0` slot `k` may no longer be the
best. In the exercise `d >= 0`, and what step 1 proved about `vr[j]` is what the window needs,
now as facts about `old(vr[j])`.

### The new minimum

**R3 · `assert s[..i + 1][..i] == s[..i];`** changes the **context**. `Best` (and `MinSeq` in the
exercise) peels off the last element, so unfolding `Best(s[..i + 1])` needs "`s[..i + 1]` without
its last element is `s[..i]`". The verifier does not see that by itself. The assert makes it
compare the two sequences element by element (extensionality), and then `Best(s[..i + 1])`
unfolds to `Larger(Best(s[..i]), s[i])`. The one-element case needs no step. Placeholders:
`s: seq<int>`, `1 <= i < |s|`.

| Experiment | Verifier |
|---|---|
| probe `assert Best(s[..1]) == s[0];` | ✓ known |
| off R3 `assert s[..i + 1][..i] == s[..i];` | ✗ postcondition `ensures Best(s[..i + 1]) == Larger(Best(s[..i]), s[i])` |

**R4 · `invariant b == Best(a[..i])`** changes the **goal list**. Code cannot call the ghost
`Best`, so a compiled `b` follows it: it starts at `a[0]` (the one-element case) and the loop runs
from 1. In the body the R3 step comes first. After the loop the invariant holds at `i = a.Length`,
and `a[..a.Length]` is different text from `a[..]` until one more extensionality step.
Placeholders: `a: array<int>`, nonempty.

| Experiment | Verifier |
|---|---|
| off R4 `invariant b == Best(a[..i])` | ✗ postcondition `ensures b == Best(a[..])` |
| off R4 `assert a[..i + 1][..i] == a[..i];` | ✗ invariant maintained `invariant b == Best(a[..i])` |
| probe `assert b == Best(a[..a.Length]);` | ✓ known |
| probe `assert b == Best(a[..]);` | ✗ unknown |
| off R4 `assert a[..a.Length] == a[..];` | ✗ postcondition `ensures b == Best(a[..])` |

The two probes sit after the loop, before the last step: the invariant at `i = a.Length` is
known, but it is about `a[..a.Length]`.

**R5 · an ordering fact about a recursive function** changes the **goal list** of a loop that
must carry it. "`Best(s)` is at least every element of `s`" is true, but it takes an induction,
so the verifier does not know it, not even at `s[0]`. A loop that already follows `Best` with `b`
can carry the fact itself, as a second invariant about the visited cells, and then needs no lemma.
In the exercise the same goes for `MinSeq` and the lower half of the window. Placeholders:
`s: seq<int>` nonempty (`R5_unknown`); `a: array<int>` nonempty (`R5_bound`).

| Experiment | Verifier |
|---|---|
| probe `assert s[0] <= Best(s);` | ✗ unknown |
| off R5 `invariant forall j :: 0 <= j < i ==> a[j] <= b` | ✗ postcondition `ensures forall j :: 0 <= j < a.Length ==> a[j] <= b` |

### Worked combination

**W1 · R2 + R4 + R5 in one pass that writes as it goes:** a bonus round adds `d` to every score
in place, and the same loop keeps the new best `b`. Here `b` is carried from slot to slot while
the slots change under it, so the loop needs M236's two in-place invariants (visited cells are
`old + d`, unvisited cells untouched) as well as R4's and R5's, and the unfold step comes after
the write of cell `i`, because it is about the array as it is then. The exercise is simpler in
one way (its minimum loop writes nothing, so it needs no "untouched" invariant) and harder in
another: its window postcondition needs one more fact about `m`, which W1 has no analog of.

| Experiment | Verifier |
|---|---|
| off W1 `invariant forall j :: i <= j < a.Length ==> a[j] == old(a[j])` | ✗ invariant maintained `invariant forall j :: 0 <= j < i ==> a[j] == old(a[j]) + d` |
| off W1 `invariant b == Best(a[..i])` | ✗ postcondition `ensures b == Best(a[..])` |
| off W1 `invariant forall j :: 0 <= j < i ==> a[j] <= b` | ✗ postcondition `ensures forall j :: 0 <= j < a.Length ==> a[j] <= b` |
| off W1 `assert a[..i + 1][..i] == a[..i];` | ✗ invariant maintained `invariant b == Best(a[..i])` |

## Traps

- **The tie-break is in the test.** `if vr[i] <= vr[k]` moves `k` to the last of equal
  vruntimes, and "every visited index before `k` is strictly larger" is "not maintained". The
  strict test keeps the lowest index (R1, turned round).
- **The bound on `k`.** Without `0 <= k < i` every `vr[k]` in the loop and the write after it is
  "index out of range" (five errors in the exercise).
- **Recompute after the write, over the new vruntimes.** A minimum loop placed before the write
  computes the old minimum, and the `newMin` postcondition fails: the picked task may have been
  the only one at the old minimum.
- **`MinSeq` is ghost.** `newMin := Max(minv, MinSeq(vr[..]));` is rejected before verification
  ("a call to a ghost function is allowed only in specification contexts"). Follow `MinSeq` with
  a compiled `m` (R4).
- **Two extensionality steps.** `assert vr[..i + 1][..i] == vr[..i];` first in the body (R3), and
  `assert vr[..vr.Length] == vr[..];` after the loop (R4). Without the first the `MinSeq`
  invariant is "not maintained"; without the second the `newMin` postcondition fails.
- **`MinSeq`'s ordering is not known.** "`MinSeq(s)` is at most every element" takes an induction.
  Carry it as an invariant of the minimum loop (R5), or `InWindow` fails on its lower half.
- **The window at slot `k`.** The other slots keep their old vruntimes, which were in the window
  of `minv`, and `newMin >= minv`, so their upper half is free. Slot `k` grew by `d`. The two
  ordering invariants are not enough for it: `InWindow` still fails until the minimum loop
  carries one more fact about `m`. Work out what `old(vr[k]) + d <= newMin + SLICE` needs, given
  `d <= SLICE`; H3 has it. An invariant may mention `old(…)`, even in a loop that writes nothing.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with
  what it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| the index of a best value, last on a tie | `if a[i] >= a[k] { k := i; }`; strict `>` (or `<` for a minimum) keeps the first | R1 |
| a running index read as `a[k]` | `invariant 0 <= k < i` | R1 |
| "`k` is a best so far" | `invariant forall j :: 0 <= j < i ==> a[j] <= a[k]` | R1 |
| "which of the tied indices `k` is" | an invariant that every visited index on the other side of `k` is strictly worse | R1 |
| one cell changes, the rest stay | `a[k] := a[k] + d;` gives `a[..] == old(a[..])[k := old(a[k]) + d]` with no step | R2 |
| facts from before a write | they hold of `old(a[j])` (specs and invariants only) | R2 |
| unfold a last-element recursive function one step | `assert s[..i + 1][..i] == s[..i];`, first in the loop body | R3 |
| follow a ghost function with a compiled value | `b := a[0];`, loop from 1, `invariant b == F(a[..i])` | R4 |
| turn `a[..a.Length]` into `a[..]` | `assert a[..a.Length] == a[..];` after the loop | R4 |
| an ordering fact the verifier cannot induct | carry it: `invariant forall j :: 0 <= j < i ==> a[j] <= b` | R5 |
| try a checkpoint | copy the file, run `tools/check-file <copy>` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
