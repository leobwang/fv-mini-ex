# H089 · Buffer pool refines a page map: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there (R4 also has
the lemma `r4_moves`, R6 two methods of `impl Cafe`). Toggle its step, save, and watch the same
errors appear. Generic annotations are in [`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `for` loops with invariants, structs,
`Vec` and its view `v@`, `v.set`, `spec fn`, `proof fn`, `forall`, `match` on an `Option`. M165's
buffer pool and its struct update `Frame { dirty: false, ..f }`. Methods on `&mut self`, with
`old(self)` and `final(self)` in their contracts (H023).
**New here:** writing the invariant `wf` yourself; a ghost `Map` field that the methods must keep
equal to what the pool really holds (refinement); an `exists` (`resident`) inside an invariant;
which side of a `Vec::set` a fact fires on, and a lemma whose `ensures` is a `forall` that moves a
witness across; composing `&mut self` helpers.

**The buffer pool (frozen in the exercise).** `disk: Vec<u64>` holds 8 pages of one `u64` each, so
page `p` is `disk[p]`. `frames: Vec<Frame>` holds 4 frames, `Frame { valid, pid, data, dirty, pin }`:
M165's frame plus a pin count. A valid frame holds page `pid`'s contents in `data`. `dirty` means
`data` was changed in memory and not yet written back. `pin` counts the callers using the frame:
`fetch` adds one, `unpin` takes one away, and a pinned frame (`pin > 0`) is never evicted, that is,
never reused for another page. `resident(fs, p)` says some valid frame of `fs` holds page `p` (an
`exists`). `same_residence(a, b)` says `a` and `b` agree on `valid`, `pid` and `pin`.
`written_back(disk, fr)` is `disk` with frame `fr`'s page set to `fr.data` if `fr` is valid and dirty,
and `disk` itself otherwise.

The ghost field `logical: Ghost<Map<u32, u64>>` (spec-only, never compiled) is the page map a
caller sees: page `p` has contents `logical[p]`. The pool **refines** this map: `new` starts it as
`disk`, `read` must return `logical[pid]`, `write` must change it by `insert(pid, v)`, and `fetch`
and `unpin` must leave it alone, while the bytes really live in frames and on disk. `wf` is the
invariant that ties the two together, and writing it is your first job.

```
 frames: [ valid pid=5 data=9 dirty pin=1 ] [ invalid pin=0 ] [ valid pid=2 data=4 clean pin=0 ] [ invalid ]
 disk:   p0 p1 p2=4 p3 p4 p5=7 p6 p7
 logical: p5 -> 9 (frame 0's data), p2 -> 4 (frame 2, = disk), every other p -> disk[p]
 fetch(6): miss; victim = frame 1 (unpinned); load disk[6] into it with pin 1
 a later miss may evict frame 2 (clean: no write-back), never frame 0 (pinned);
 evicting frame 0 after unpin would first write 9 back to disk[5]
```

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H089` checks that.
To try a checkpoint on the exercise itself, work on a copy and run `tools/check-file <copy>`.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied at `final(self).wf()`, ✘ on one conjunct | the method's last state breaks that conjunct of your `wf` | the step that restores it (a lemma call, R4), or a stronger `wf` |
| postcondition not satisfied at an `exists` (`resident(…)`, `seated(…)`) | no term in view is a witness | mention the entry that is one (R1), or carry it across a `set` (R3, R4) |
| precondition not satisfied at `self.frames[i]`, a `set`, a lemma call | an index is not known to be below the length, or the lemma's `requires` is not known | the length in `wf`, restated in a loop invariant (R5) |
| precondition not satisfied at a method call (`self.load(f, pid)`) | the earlier calls' `ensures` do not give this call's `requires` | a stronger `ensures` on the earlier helper (R6), or the missing call |
| assertion failed | the asserted fact is not known there | the step that would supply it |
| `(mut_ref_future(old(self)))` / `(mut_ref_current(old(self)))` in the tree | `final(self)` / `old(self)` | nothing |
| `logical.dom().to_iset().contains(p)` in the tree | `logical@.dom().contains(p)` | nothing |
| NOTE: Verus failed to prove an assertion even though all of its sub-assertions succeeded | every conjunct is ✔ but the whole failed: usually a witness that only appears in the expanded check | treat it as the conjunct with an `exists` failing (R3, R4) |
| note: automatically chose triggers … low confidence | information about a `forall`, not an error | nothing |

In the trees Verus writes `v.len()` as `spec_vec_len(v)` and `v[k]` as `v.view().index(k)`.

---

## Part 1 · `wf`

Statement: write the body of `spec fn wf(&self) -> bool` (stub: `false`). Every method requires it
and gives it back, so it must be **true** after `new`, **strong** enough for `read` to return
`logical[pid]` and for a miss to load the right page, and **kept** by every method. On the stub,
`false` makes every other method's `requires` false, so only `new` reports errors.

The roles of its conjuncts are in the SKELETON. Most are M165's shape, a `forall` over the frames
triggered on `self.frames[k]`. The new one is about pages that **no** frame holds: it mentions
`!resident(self.frames@, p)`, and `resident` is an `exists`. That conjunct is the one every store
into `self.frames` breaks (Part 3).

### A page held by some frame

**R1 · an `exists` as a goal** changes the **goal**: `seated(ts, g)` (in the exercise
`resident(fs, p)`) is proved only from a term in view that has the property. The verifier does not
search for a witness. After `ts.set(k, x)` no term `ts[k]` exists yet, and any assert that mentions
it supplies the witness. In the exercise the residence lemma's part (2), `b[f].valid ==>
resident(b, b[f].pid)`, does this once for every method. Placeholders: the guide's
`Table { taken, guest, bill }`, `seated(ts, g)`.

| Experiment | Verifier |
|---|---|
| off R1 `assert(ts[k as int].taken);` | ✗ postcondition `seated(final(ts)@, g)` |

An `exists` in the **context** is the other way round: the verifier picks a witness for it by
itself. So `!resident(…)` in the antecedent of `wf`'s last conjunct costs nothing to *use*; it costs
a witness to *re-prove* after a change (Part 3).

## Part 2 · `new`

Statement: from a `disk` of 8 pages, build a pool with 4 invalid frames of pin 0 whose `logical`
has domain exactly `p < 8` and `logical[p] == disk[p]`, and which satisfies `wf`. The disk is kept as
it was given.

### A ghost map

**R2 · a `Ghost<Map<K, V>>` field** changes the **context**. Build the map in a `let ghost` with
`Map::empty()` and `.insert(k, v)` calls: each insert adds `k` to the domain with value `v`, and the
solver then proves a domain stated with `forall` (`dom().contains(g) <==> g < 3`) by itself. Update
the field with `c.tab = Ghost(c.tab@.insert(g, v));`: afterwards `c.tab@[g] == v`, every other key
keeps its value, and the domain gains `g`. Placeholders: the guide's `Cafe { tables, tab }`, guests
`g: u8`.

| Experiment | Verifier |
|---|---|
| probe `assert(m.dom().contains(1u8));` | ✓ known |
| off R2 `proof { m = m.insert(2, 0); }` | ✗ postcondition `forall\|g: u8\| c.tab@.dom().contains(g) <==> g < 3` · ✗ postcondition `forall\|g: u8\| g < 3 ==> c.tab@[g] == 0` · ✘ `c.tab.index(g) == 0` |
| off R2 `c.tab = Ghost(c.tab@.insert(g, v));` | ✗ postcondition `final(c).tab@[g] == v` · ✘ `tab.index(old(g)) == old(v)` |

In the exercise the map has 8 keys, `Map::<u32, u64>::empty().insert(0, disk[0])…insert(7, disk[7])`,
and `disk[p]` with a literal `p` needs no cast in ghost code. `vec![Frame { … }; 4]` builds the
frames in one line (`Frame` is `Copy`).

## Part 3 · `fetch` and its milestones

Statement: pin page `pid`. On a hit (a valid frame holds `pid`) add one to that frame's pin. On a
miss pick an unpinned frame, evict it (write it back if dirty) and load `disk[pid]` into it, clean,
with pin 1. Return `None` only if every frame is pinned and `pid` is not resident. `logical` is
unchanged, every frame other than the one returned is unchanged, and every pinned frame, the returned
one included, keeps its `valid` and `pid` (it is never evicted). The disk changes only on a miss whose
victim is valid and dirty, and then only at the victim's page (`written_back`). On a hit the frame
keeps its `dirty`; on a miss the loaded frame is clean. The milestones `lookup`,
`victim`, `evict` and `load` are these four pieces.

### After a store into the frames

**R3 · which side of `ts.set(k, x)` a fact fires on** changes the **context**. After the set,
Verus learns `ts[j] == old(ts)[j]` for `j != k` only when a term `ts[j]` (a **new** entry) appears.
A witness of `seated(old(ts)@, g)` is an **old** entry `old(ts)[j]`, so it never reaches `ts`. An
assert of the same fact with the old entry as its `#[trigger]` carries the witness across.
Placeholders: `ts: &mut Vec<Table>`, a table `k` that does not seat `g`.

| Experiment | Verifier |
|---|---|
| probe `assert(seated(ts@, g));` | ✗ assertion `assert(seated(ts@, g));` |
| off R3 `assert(forall\|j: int\| 0 <= j < ts.len() && j != k ==> #[trigger] old(ts)[j] == ts[j]);` | ✗ postcondition `seated(final(ts)@, g)` |

The probe sits after the `set` and before the step: there `g` is still not known to be seated.

**R4 · a lemma whose `ensures` is a `forall`** changes the **context** for every key at once. Its
`requires` (the two sequences agree off index `k`) is proved at the call from `set`'s facts. Inside
the lemma that `forall` fires on either side, so R3's witness moves both ways, and the body is
empty. Call it in `proof { }` right after the change, with `old(ts)@` for the sequence before and
`ts@` for the one after. `k as int`: the lemma's index is an `int`, the exec `k` a `usize`.
Placeholders: the lemma `r4_moves(a, b, k)` on 3 tables.

| Experiment | Verifier |
|---|---|
| off R4 `proof { r4_moves(old(ts)@, ts@, k as int); }` | ✗ postcondition `==> (seated(old(ts)@, g) <==> seated(final(ts)@, g))` · ✘ `seated((mut_ref_future(old(ts))).view(), g)` |

The exercise's residence lemma is `r4_moves` for 4 frames and `resident`. It is called after every
`self.frames.set(f, …)`: in `evict`, `load`, `fetch`'s hit path, `write` and `unpin`.

### Search loops: `lookup` and `victim`

**R5 · a search loop with an early `return Some(i)`** changes the **goal list**: the `return`
proves the `ensures` right there, and the `None` after the loop proves it from the invariant at
`i = 3`. So the invariant says "no table before `i` matches", and restates the length, because a
loop does not see the function's `requires` (loop isolation). Placeholders: `ts: &Vec<Table>` with
3 tables, looking for a free one.

| Experiment | Verifier |
|---|---|
| off R5 `ts.len() == 3,` | ✗ precondition `if !ts[i].taken {` |
| off R5 `forall\|k: int\| 0 <= k < i ==> ts[k].taken,` | ✗ postcondition `r is None ==> forall\|k: int\| 0 <= k < 3 ==> ts[k].taken` · ✘ `old(ts).view().index(k).taken` |

In the exercise restate `self.wf()` (it carries the length), and for `lookup` the invariant is
`forall|k: int| 0 <= k < i ==> !(self.frames[k].valid && self.frames[k].pid == pid)`, which at
`i = 4` is `!resident(self.frames@, pid)`.

### Chaining `evict` and `load`

**R6 · a call `self.m(…)` on `&mut self`** changes the **context**: afterwards the caller knows
about `self` only what `m`'s `ensures` say about `final(self)`. A chain of calls works only if each
`ensures` keeps what the later code needs, including "every other entry is unchanged".
Placeholders: `r6_clear(k)` frees table `k`; `r6_clear_two` calls it twice.

| Experiment | Verifier |
|---|---|
| off R6 `forall\|j: int\| 0 <= j < 3 && j != k ==> final(self).tables[j] == old(self).tables[j],` | ✗ postcondition `!final(self).tables[k as int].taken` · ✘ `!(mut_ref_future(old(self))).tables.view().index(old(k)).taken` |
| probe `assert(self.tables.len() == 3);` | ✓ known |

In `fetch`, `evict`'s `ensures` must give `load`'s `requires`: frame `f` invalid, its pin still 0
(the victim's), and `pid` still not resident, which needs "every other frame unchanged".

### Worked combination

ok() in the guide's Part W is the cafe's invariant, with the same shape as `wf`: 3 tables; a taken
table seats a guest below 6; two taken tables seat different guests; a taken table's bill is its
guest's tab; a guest below 6 who is not seated owes nothing (the `!seated` conjunct, like `wf`'s
last).

**W1 · R2 + R4:** the guest at table `k` pays and leaves. `ok`'s last conjunct then asks that
guest's tab to be 0, so the invariant **forces** the payment, just as `wf`'s last conjunct forces
`evict`'s write-back. The lemma call handles every other guest.

| Experiment | Verifier |
|---|---|
| off W1 `self.tab = Ghost(self.tab@.insert(t.guest, 0));` | ✗ postcondition `final(self).ok()` · ✘ `tab.index(g) == 0` |
| off W1 `proof { r4_moves(old(self).tables@, self.tables@, k as int); }` | ✗ postcondition `final(self).ok()` · ✘ `tab.index(g) == 0` |

## Part 4 · `write`

Statement: on a valid frame with `pin > 0`, set the frame's data to `v` and mark it dirty; the page
map becomes `logical.insert(pid, v)`, every frame keeps its `valid`, `pid` and `pin`
(`same_residence`), and `disk` is unchanged: the new data reaches disk only through `evict`'s
write-back.

### Worked combination

**W2 · R2 + R4:** set table `k`'s bill and the guest's tab together. The tab update is R2. The
lemma call is R4: table `k` still seats the same guest, so its part 2 keeps that guest seated. The
"different guests" conjunct of `ok` keeps every **other** table's bill equal to its tab; without it
both W1 and W2 fail, since a second table might seat the same guest.

| Experiment | Verifier |
|---|---|
| off W2 `&&& forall\|i: int, j: int\| 0 <= i < 3 && 0 <= j < 3 && i != j && (#[trigger] self.tables[i]).taken && (#[trigger] self.tables[j]).taken ==> self.tables[i].guest != self.tables[j].guest` | ✗ postcondition `final(self).ok()` · ✘ `.tables.view().index(k).bill` |
| off W2 `self.tab = Ghost(self.tab@.insert(t.guest, amt));` | ✗ postcondition `final(self).ok()` · ✗ postcondition `final(self).tab@ == old(self).tab@.insert(old(self).tables[k as int].guest, amt)` · ✘ `.tables.view().index(k).bill` |
| off W2 `proof { r4_moves(old(self).tables@, self.tables@, k as int); }` | ✗ postcondition `final(self).ok()` · ✘ `tab.index(g) == 0` |

`write` is W2 on the pool: store `Frame { data: v, dirty: true, ..fr }`, then
`self.logical = Ghost(self.logical@.insert(fr.pid, v));`, then the residence lemma call.

## Part 5 · `read`

Statement: return the data of a valid frame; it must be `logical[pid]`. One line: the conjunct of
`wf` that says a valid frame shows its page's logical contents gives it.

## Part 6 · `unpin`

Statement: take one off a frame's pin (`pin > 0` is required, so `pin - 1` cannot underflow); the
frame keeps its page and its `dirty`, and every other frame, `logical` and the disk are unchanged. Store
the frame with `pin: fr.pin - 1`, then the residence lemma call (R4): the store changed `self.frames`, so `wf`'s
last conjunct needs it even though no page moved.

## Traps

- **`Vec::set` facts fire on the new entries only** (R3). The witness of `resident(old, p)` is an
  old frame, so after any `self.frames.set(f, …)` the conjunct about pages no frame holds fails,
  even in `unpin`, where no page moves. One lemma call (R4) after the set fixes it.
- **The stub's `false` hides everything.** With `wf` false only `new` fails; the other methods
  verify vacuously until `wf` is real. Write `wf` first, then check `new`.
- **Distinct residence is needed by `write`**: without it, writing one frame leaves another frame
  of the same page with stale data (✘ on the "valid frame shows `logical[pid]`" conjunct).
- **A clean frame may be dropped, a dirty one must be written back.** Deleting `evict`'s write-back
  breaks `wf`'s last conjunct at `evict`, and so does a `wf` without "a valid clean frame matches
  the disk".
- **Write back in `evict` only.** `wf` alone would also hold if a hit or an `unpin` wrote the page to
  disk early: `read` cannot see it. The contracts exclude it (`final(self).disk@ == …`), because the
  point of write-back is that the disk waits until the eviction. They speak about the disk at each
  return; they do not count the writes.
- **Casts.** `self.disk.set(fr.pid as usize, fr.data)` and `self.disk[pid as usize]` index with a
  `usize`; the lemma call takes `f as int`. In spec code `self.frames[f as int]` needs the cast, and
  `self.logical@[fr.pid]` takes the `u32` as it is.
- **No conjunct about `logical`'s domain is needed.** Only `new`'s `ensures` mentions the domain,
  and `write` inserts at a page that is already in it.
- **`fetch`'s pins.** Its `requires` keeps every pin below `0xFFFF_FFFF`, so `fr.pin + 1` cannot
  overflow; `victim` returns a frame with pin 0, so the loaded frame's pin 1 is "old pin + 1", and
  the clause "a pinned frame keeps its `valid` and `pid`" says nothing about frame `f`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| prove an `exists` after a `set` | mention the witness: `assert(ts[k as int].taken);` (`k` is `usize`, so `as int`) | R1 |
| a ghost map with keys 0..n | `let ghost m = Map::<u32, u64>::empty().insert(0, a).insert(1, b)…;` then `Ghost(m)` | R2 |
| update a ghost map field | `self.logical = Ghost(self.logical@.insert(k, v));` | R2 |
| a domain "exactly p < 8" | `forall\|p: u32\| m.dom().contains(p) <==> p < 8` (no step after the inserts) | R2 |
| carry a witness from old entries to new | `assert(forall\|j: int\| 0 <= j < v.len() && j != k ==> #[trigger] old(v)[j] == v[j]);` | R3 |
| the same, for every key, after every store | a `proof fn` with `requires forall … a[j] == b[j]` and `ensures forall\|p\| … (resident(a, p) <==> resident(b, p))`; call `proof { lemma(old(self).frames@, self.frames@, f as int); }` | R4 |
| find a frame, or say none exists | `for i in 0..4 invariant self.wf(), forall\|k: int\| 0 <= k < i ==> !… { if … { return Some(i); } } None` | R5 |
| chain two `&mut self` helpers | each helper's `ensures` gives the next one's `requires`, including "every other frame unchanged" | R6 |
| a struct field changed in a `Vec` | `let fr = self.frames[f]; self.frames.set(f, Frame { pin: fr.pin + 1, ..fr });` | M165 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
