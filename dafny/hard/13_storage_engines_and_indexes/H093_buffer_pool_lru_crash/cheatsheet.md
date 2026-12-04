# H093 · Buffer pool with LRU, pins and crash safety: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is the method **Rn_…** there. Toggle
its step or uncomment its probe and watch the same results appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** M157 (the buffer pool: frames, page table `pt`, dirty and pinned pages, `Inv` and
`View`, map removal `m - {k}`, datatype update `f.(x := v)`), M149 (a search loop and its bound
invariant `i <= |s|`) and Dafny basics (`for` loops, sequences, `return` with several results).
**New here:** a minimum over a filtered sequence (argmin) with a "none yet" sentinel and a
tie-break, a `return` inside a `for` loop, a loop that rewrites a record's sequence field cell by
cell, a ghost view as a loop invariant, and the replacement policy: LRU with pins and a logical
clock, plus the crash model.

**Replacement, pins and crashes.** A miss must find a frame for the new page. A Free frame costs
nothing, so it is taken first. Otherwise some page must leave: never a **pinned** one (someone is
working on it), and among the unpinned ones the **least recently used** (LRU), the one whose last
access is oldest. Time is a **logical clock**, a counter that a successful `Fetch` stamps into the
frame (`lastUse := clock`) and then advances, so a smaller `lastUse` means an older access, and
`Inv` keeps every `lastUse` below `clock` (the frame just fetched is then the newest). Ties go to
the lowest frame index, so the choice is a function of the frames. If every frame is pinned, the
fetch fails and changes nothing. Leaving means **eviction**: a dirty page is written back first,
and its entry leaves the page table. PostgreSQL's buffer manager has the same parts: `ReadBuffer`
pins a buffer (its reference count), `MarkBufferDirty` sets `BM_DIRTY`, `ReleaseBuffer` unpins, a
victim must have reference count 0, and its old tag is deleted from the buffer mapping table. It
picks the victim by a clock sweep that approximates LRU; this problem uses exact LRU. **Crash:**
frames, page table and clock live in memory and are lost; the disk survives. A restarted pool
has every frame Free and an empty page table, so its `View` is the disk, and only dirty pages lose data
(`CrashLosesOnlyDirty`, given). `FlushAll` writes every dirty page back (a checkpoint, as in
PostgreSQL's `BufferSync`); after it a crash loses nothing. Logging changes so that a crash loses
nothing *without* a flush is the write-ahead log, topic 14.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies), or `✗` and what fails |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny H093` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related locations: the `ensures`, then "this proposition could not be proved" at a conjunct of `IsVictim`, `LeastRecent` or `Inv`) | at that return (or the end of the method) the context does not give that conjunct | the invariant or the code that supplies that conjunct |
| this invariant could not be proved to be maintained by the loop | invariant + guard, then one pass, do not give the invariant again | a companion invariant (R5's "rest unchanged", R3's sentinel), or a strict update (R2) |
| index out of range (in an invariant) | the invariant reads `fs[v]` or `p'.frames[k]`, and the index is not known to be in range | the range invariant `-1 <= v < i`, or "the number of frames is p's" |
| function precondition could not be proved | a function is applied where its `requires` is not known: `FlushFrame` without `Inv(p')`, `Load` on a frame that is not Free | the invariant or the call (`Evict`) that gives it |
| destructor 'pins' can only be applied to datatype values constructed by 'Holds' | `fs[k].pins` where `fs[k].Holds?` is not known | the invariant "every frame before `i` Holds", or a guard `fs[k].Holds? &&` |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |
| return statement is not allowed in this context (because it is guarded by a specification-only expression), with "assignment to non-ghost variable is not allowed in this context, because the statement is in a ghost context" at each returned value | code branches on a ghost predicate such as `AllPinned` | test the compiled result instead (`v == -1`) |

---

## Part 1 · `Victim`

Statement: `IsVictim(fs, v)` says which frame a miss uses. If some frame is Free, `v` is the first
Free one (`NoFreeBefore(fs, v)`: every frame before `v` Holds). If none is, `v` is an `Unpinned`
frame (`Holds` with `pins == 0`) whose `lastUse` is `<=` that of every Unpinned frame and `<` that
of every Unpinned frame before it (`LeastRecent`). If every frame is pinned, `v` is `-1`
(`AllPinned`). Exactly one `v` satisfies this, so the method has no freedom: one pass over the
frames, with a candidate `v`.

### The running minimum

**R1 · a running minimum** `if a[i] < a[b] { b := i; }` with
`invariant forall k :: 0 <= k < i ==> a[b] <= a[k]` changes the **goal list**: the invariant says
`b` is a cheapest index among those scanned. It holds at the start (only index 0 scanned), and one
pass keeps it: either `a[i] < a[b]` and `i` becomes the best, or `a[b] <= a[i]` already (the
probe). At `i = |a|` it is the `ensures`. The bound `b < i` lets the invariant read `a[b]` (M149's
R1). In the exercise `a[b]` is `fs[v].lastUse` and only Unpinned frames count. Placeholders:
`a: seq<int>`, nonempty.

| Experiment | Verifier |
|---|---|
| off R1 `invariant forall k :: 0 <= k < i ==> a[b] <= a[k]` | ✗ postcondition `ensures forall k :: 0 <= k < \|a\| ==> a[b] <= a[k]` |
| probe `assert forall k :: 0 <= k <= i ==> a[b] <= a[k];` | ✓ known |

**R2 · a tie-break invariant** `forall k :: 0 <= k < b ==> a[b] < a[k]` changes the **goal list**:
`b` is the *first* cheapest index, strictly cheaper than every index before it. A strict update
(`<`) keeps it, because on a tie `b` stays. The probe moves `b` on a tie, as a `<=` test would: the
old `b` is then an earlier index with the same price, and the invariant is not maintained. This is
`LeastRecent`'s second `forall`, "ties to the lowest index". Placeholders: as R1.

| Experiment | Verifier |
|---|---|
| off R2 `invariant forall k :: 0 <= k < b ==> a[b] < a[k]` | ✗ postcondition `ensures forall k :: 0 <= k < b ==> a[b] < a[k]` |
| probe `if a[i] == a[b] { b := i; }` | ✗ invariant maintained `invariant forall k :: 0 <= k < b ==> a[b] < a[k]` |

### A filter and "none yet"

**R3 · a sentinel `b := -1` with a filter** changes the **goal list**. Only open shops count, and
there may be none, so `b` is an `int` that starts at `-1`. Each fact about `b` splits by case:
`b == -1 ==> …` (no open shop scanned yet) and `b >= 0 ==> …` (b is open and cheapest so far). The
update takes shop `i` when it passes the filter and beats `b`: `b == -1`, or cheaper. The range
invariant `-1 <= b < i` lets the `b >= 0` facts read `a[b]`. Without the `-1` case the verifier
does not know, when `b` first becomes `i`, that no earlier open shop was cheaper. In the exercise
the filter is `Unpinned` and the `-1` case is "every frame passed is pinned". Placeholders:
`a: seq<int>`, `open: seq<bool>` of the same length.

| Experiment | Verifier |
|---|---|
| off R3 `invariant b == -1 ==> forall k :: 0 <= k < i ==> !open[k]` | ✗ postcondition `ensures b == -1 ==> forall k :: 0 <= k < \|a\| ==> !open[k]` · ✗ invariant maintained `invariant b >= 0 ==> open[b] && forall k :: 0 <= k < i && open[k] ==> a[b] <= a[k]` |

### Leaving at the first Free frame

**R4 · `return i;` inside a `for` loop** changes the **goal list**: the loop gets a second exit.
At that `return` every `ensures` is a goal, proved from the invariant at this `i` and the test that
led there (the probe); the invariant is not checked on that pass. After the loop, the invariant at
`i = |a|` covers the other exit. One invariant, "no hit before `i`", serves both. In the exercise
the hit is a Free frame, and the same invariant ("every frame before `i` Holds") also gives
`NoFreeBefore(fs, |fs|)` at the end, which the LRU case needs. Placeholders: `a: seq<int>`, the
hit `a[i] == 0`.

| Experiment | Verifier |
|---|---|
| off R4 `invariant forall k :: 0 <= k < i ==> a[k] != 0` | ✗ postcondition `ensures r >= 0 ==> a[r] == 0 && forall k :: 0 <= k < r ==> a[k] != 0` · ✗ postcondition `ensures r == -1 ==> forall k :: 0 <= k < \|a\| ==> a[k] != 0` |
| probe `assert forall k :: 0 <= k < i ==> a[k] != 0;` | ✓ known |

### Worked combination

**W1 · R1 + R2 + R3:** the bike to tow: the filter is "a `Bike`, not locked", the answer `-1` when
there is none, else the least `km`, the first on a tie. Five invariants: the range of `v`, the `-1`
case (R3), `v` passes the filter, least so far (R1), strictly least before `v` (R2). "`v` passes
the filter" has no row: without it `d[v].km` is not even well-formed. `Victim` is W1 with
`Unpinned` as the filter, `lastUse` for `km`, plus R4's early return for Free frames and its
invariant.

| Experiment | Verifier |
|---|---|
| off W1 `invariant -1 <= v < i` | ✗ index `invariant v >= 0 ==> d[v].Bike? && !d[v].locked` · ✗ index `invariant v >= 0 ==> forall k :: 0 <= k < v && d[k].Bike? && !d[k].locked ==> d[v].km < d[k].km` |
| off W1 `invariant v == -1 ==> forall k :: 0 <= k < i ==> !(d[k].Bike? && !d[k].locked)` | ✗ postcondition `ensures v == -1 ==> forall k :: 0 <= k < \|d\| ==> !(d[k].Bike? && !d[k].locked)` · ✗ invariant maintained `invariant v >= 0 ==> forall k :: 0 <= k < i && d[k].Bike? && !d[k].locked ==> d[v].km <= d[k].km` · ✗ invariant maintained `invariant v >= 0 ==> forall k :: 0 <= k < v && d[k].Bike? && !d[k].locked ==> d[v].km < d[k].km` |
| off W1 `invariant v >= 0 ==> forall k :: 0 <= k < i && d[k].Bike? && !d[k].locked ==> d[v].km <= d[k].km` | ✗ postcondition `ensures v >= 0 ==> forall k :: 0 <= k < \|d\| && d[k].Bike? && !d[k].locked ==> d[v].km <= d[k].km` · ✗ invariant maintained `invariant v >= 0 ==> forall k :: 0 <= k < v && d[k].Bike? && !d[k].locked ==> d[v].km < d[k].km` |
| off W1 `invariant v >= 0 ==> forall k :: 0 <= k < v && d[k].Bike? && !d[k].locked ==> d[v].km < d[k].km` | ✗ postcondition `ensures v >= 0 ==> forall k :: 0 <= k < v && d[k].Bike? && !d[k].locked ==> d[v].km < d[k].km` |

## Part 2 · `Fetch`

Statement: pin page `pid` and return the frame it is in. A **hit** (`pid in p.pt`) adds a pin to
that frame and stamps it (`lastUse := p.clock`); a **miss** takes `Victim`'s frame. If that is
`-1`, nothing changes and the result is `None`. Otherwise the frame is emptied (a dirty page is
written back, `WriteBack`, and its pid leaves `pt`) and `pid` is loaded there clean, with one pin
and `lastUse == p.clock`. Every successful fetch advances `clock` by one. The `ensures` pin the new
frames and disk exactly, case by case; `pt` is pinned by `Inv(p')`, which says it must point at
exactly the frames that hold pages.

No new entry: this is code. The milestones `Evict` and `Load` are functions whose `ensures` are
the facts `Fetch` needs (Inv kept, View unchanged, the new frames and disk); `Fetch`'s miss is
then `Load(Evict(p, v), v, pid)`. Once each body builds the right `Pool`, **no `ensures` of
`Evict`, `Load` or `Fetch` needs a step**: `Inv(p')`, `View(p') == View(p)`, the `IsVictim`
clause (from `Victim`'s `ensures`) and "every other frame was used before" (from `Inv`'s
`lastUse < clock`) all verify by themselves, at any number of frames. What fails when the code is
wrong is listed in the SKELETON's checkpoints: each names the `Inv` conjunct that breaks.

## Part 3 · `FlushAll`

Statement: write every dirty frame back and mark it clean (`Clean`), leaving `pt`, `clock` and the
frames' other fields as they were. `Inv` and `View` must survive, and after the flush a crash
loses nothing: `View(Crash(p')) == View(p)`. The loop runs over the frames and threads a `Pool`
value `p'`; its disk changes on the way, and no invariant needs to say how.

### A loop that rewrites cells

**R5 · a loop that rewrites a sequence cell by cell** (`t := t[j := G(t[j])]`) changes the **goal
list**: two invariants split `t` at `j`. Before `j`: cells already rewritten, `G(s[k])`. From `j`
on: cells not touched yet, still `s[k]`. The second one tells pass `j` that `t[j]` is `s[j]` (the
probe), so `G(t[j])` is `G(s[j])`; without it the first one is not maintained. In the exercise the
cells are `p'.frames` and `G` is `Clean`. Placeholders: `s t: seq<int>`, `G(x) = x - x % 2`.

| Experiment | Verifier |
|---|---|
| off R5 `invariant forall k :: j <= k < \|s\| ==> t[k] == s[k]` | ✗ invariant maintained `invariant forall k :: 0 <= k < j ==> t[k] == s[k] - s[k] % 2` |
| probe `assert t[j] == s[j];` | ✓ known |

### The view as an invariant

**R6 · a ghost view as a loop invariant**, `invariant Seen(c) == Seen(b)`, changes the **goal
list**. The loop changes `c.pages`, and no invariant says what the pages are now: after the loop
the probe `c.pages == b.pages` fails. It does not need to. The `ensures` is about what a reader
sees, so the invariant says that is unchanged, and each pass keeps it. It needs the data invariant
`Tidy(c)` beside it: the step function `SaveNote` requires `Tidy`, and `Seen` requires one note
slot per page. In the exercise the view is `View`, the data invariant is `Inv`, the step is
`FlushFrame`, and the field that changes is `p'.disk`. Placeholders: `Notebook(pages, notes)`,
`Sticky = Bare | Note(text, unsaved)`, `which: seq<nat>` of page numbers.

| Experiment | Verifier |
|---|---|
| off R6 `invariant Tidy(c)` | ✗ postcondition `ensures Tidy(c) && Seen(c) == Seen(b)` · ✗ precondition `invariant Seen(c) == Seen(b)` · ✗ precondition `c := SaveNote(c, which[m]);` |
| off R6 `invariant Seen(c) == Seen(b)` | ✗ postcondition `ensures Tidy(c) && Seen(c) == Seen(b)` |
| probe `assert c.pages == b.pages;` | ✗ unknown |

### Worked combination

**W2 · R5 + R6:** save every note. Each pass saves note `j`. Invariants: `Tidy` and the view
(R6), the number of pages, the saved prefix and the untouched rest (R5). `FlushAll` is W2 with
`Inv`, `View` and `FlushFrame`, plus one more invariant: `pt` and `clock` are `p`'s. Then **the
last `ensures` needs no step**: every frame is clean, so `Inv`'s clean conjunct makes `View(p')`
equal `p'.disk`, which is `View(Crash(p'))`.

| Experiment | Verifier |
|---|---|
| off W2 `invariant Tidy(c)` | ✗ precondition `invariant Seen(c) == Seen(b)` · ✗ index `invariant forall k :: 0 <= k < j ==> c.notes[k]` · ✗ index `invariant forall k :: j <= k < \|b.notes\| ==> c.notes[k] == b.notes[k]` · ✗ precondition `c := SaveNote(c, j);` |
| off W2 `invariant Seen(c) == Seen(b)` | ✗ postcondition `ensures Tidy(c) && Seen(c) == Seen(b)` |
| off W2 `invariant forall k :: 0 <= k < j ==> c.notes[k] == (if b.notes[k].Note? then b.notes[k].(unsaved := false) else Bare)` | ✗ postcondition `ensures forall k :: 0 <= k < \|b.notes\| ==>` |
| off W2 `invariant forall k :: j <= k < \|b.notes\| ==> c.notes[k] == b.notes[k]` | ✗ invariant maintained `invariant forall k :: 0 <= k < j ==> c.notes[k]` |

## Traps

- **Ties go to the earlier frame.** Updating on `fs[i].lastUse <= fs[v].lastUse` moves `v` to the
  later of two equal frames: "this invariant could not be proved to be maintained by the loop" on
  the strict invariant (R2). Use `<`.
- **A Free frame beats every Holds frame.** Return it at once (R4). Without the early return the
  invariant "every frame before `i` Holds" is not maintained; without that invariant the error is
  at `return i;` (`NoFreeBefore(fs, v)`) and the end of the method, plus "destructor 'pins' can
  only be applied…" in the pinned invariant, which reads `fs[k].pins` and needs `fs[k].Holds?`.
- **`AllPinned` is ghost.** `if AllPinned(p.frames) { return p, None; }` is rejected before
  verification with three errors: "return statement is not allowed in this context (because it
  is guarded by a specification-only expression)", and "assignment to non-ghost variable is not
  allowed in this context, because the statement is in a ghost context" at `p` and at `None`
  (the return assigns the out-parameters). `Victim` already answers: test `v == -1`.
- **Eviction touches three things.** The disk (write back only a dirty page: `WriteBack`), the
  frame (Free) and the page table (`pt - {pid}`). A stale `pt` entry breaks `Inv`'s conjunct
  `forall q :: q in p.pt ==> …` (it names a Free frame); a skipped write-back breaks `View` (the
  newest data of the page is lost).
- **Load updates `pt` and the clock, and so does a hit's clock.** `pt[pid := v]` is what `Inv`'s
  conjunct "a frame that Holds is the one `pt` names" (`p.pt[p.frames[i].pid] == i`) needs;
  `clock + 1` (on a hit too) keeps every `lastUse < clock`.
- **`Load` needs a Free frame.** Calling it on Victim's frame without `Evict` first gives "function
  precondition could not be proved".
- **`p'.disk` changes in `FlushAll`.** Do not try to describe it: carry `Inv(p')` and
  `View(p') == View(p)` as invariants (R6). Without "frames from `j` on are `p`'s" the cleaned
  prefix is not maintained (R5).
- **An `ensures` that fails is assumed afterwards.** A broken `Evict` reports at `Evict`, and
  `Fetch`, which uses its `ensures`, may then verify. Fix the first error first.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a
  probe can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with
  what it knows. Look for the missing fact, usually an invariant.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| least value so far | `invariant forall k :: 0 <= k < i ==> a[b] <= a[k]` | R1 |
| first of the least (tie-break) | strict test `a[i] < a[b]`, `invariant forall k :: 0 <= k < b ==> a[b] < a[k]` | R2 |
| "none found yet" | `b := -1;`, `invariant -1 <= b < i`, `invariant b == -1 ==> forall k :: 0 <= k < i ==> !Ok(k)` | R3 |
| filter in the update | `if Ok(i) && (b == -1 \|\| a[i] < a[b]) { b := i; }` | R3 |
| stop at the first hit | `if hit(i) { return i; }` with `invariant forall k :: 0 <= k < i ==> !hit(k)` | R4 |
| rewrite cells one by one | `invariant forall k :: 0 <= k < j ==> t[k] == G(s[k])` and `forall k :: j <= k < \|s\| ==> t[k] == s[k]` | R5 |
| a loop that changes a field you do not want to describe | `invariant Ok(c)` and `invariant View(c) == View(c0)` | R6 |
| change two fields of a frame | `f.(pins := f.pins + 1, lastUse := p.clock)` | |
| drop a key / add a key | `pt - {k}` / `pt[k := v]` | |
| several results | `return p, None;` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
