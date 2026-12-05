# M165 · Flush dirty frames, then a crash loses nothing: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `for` loops with invariants, structs,
`Vec` and its view `v@`, `v.set`, `spec fn`, `proof fn`, `forall`. M037's `drop_last` unfolding
(R3 here is a refresher).
**New here:** a recursive overlay spec over a list of structs, writing back a struct with one field
changed (`Edit { saved: true, ..e }`), a ghost snapshot of a `&mut` argument, keeping a
well-formedness predicate as a loop invariant (its "different keys" clause does the frame
reasoning), and an induction lemma called from exec code.

**The buffer pool (frozen in the exercise).** `disk: Vec<u64>` holds 8 pages, one `u64` each, so
page `pid` is `disk[pid]`. `frames: Vec<Frame>` holds 4 frames, `Frame { valid, pid, data, dirty }`.
A valid frame holds page `pid`'s contents in `data`. `dirty` means `data` was changed in memory and
not yet written back. `wf(frames, disk)` says: 4 frames, 8 pages, every valid `pid < 8`, no two
valid frames hold the same `pid`, and a valid frame that is not dirty has `data == disk[pid]`.
`logical(frames, disk)` is what a reader sees: `disk` with each valid frame's `data` laid over page
`pid`, frame 0 first (it peels off the last frame, like M037's `sum`). `same_page(a, b)` compares
`valid`, `pid` and `data` and ignores `dirty`. A crash loses memory: `crash(frames, disk)` keeps
`disk` and drops the frames, and `recover(d)` restarts with no frames, `logical(empty, d)`, which
is `d`. So `recover(crash(final frames, final disk)) == logical(old frames, old disk)` says: a
crash right after the flush loses nothing a reader could see before it.

```
 frames:  [ valid pid=5 data=9 dirty ] [ invalid ] [ valid pid=2 data=4 clean ] [ invalid ]
 disk:    p0 p1 p2=4 p3 p4 p5=7 p6 p7          logical: disk with p5 := 9 (and p2 := 4, no change)
 after flush_all:   disk p5 = 9, frame 0 clean; a crash now keeps p5 = 9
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

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M165` checks that.
To try a checkpoint on the exercise itself, work on a copy and run `tools/check-file <copy>`.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what is known at the end does not imply that clause | the invariant, assert or lemma call that supplies it (R4, R3, W2) |
| invariant not satisfied at end of loop body | one pass of the body does not keep the invariant | an unfolding step in the body (R3), or a stronger invariant (R4) |
| precondition not satisfied (at `v[i]` or `v.set(i, x)`, pointing into vstd: `std_specs/vec.rs` or `pervasive.rs`) | the index is not known to be below the length | a length or bound in the invariant: `wf` carries both in the exercise (R2, W1) |
| precondition not satisfied (at a lemma call) | the lemma's `requires` is not known there | the invariant that gives it after the loop |
| assertion failed | the asserted fact is not known there | the step that would supply it |
| note: recommendation not met (at a `subrange` or `s[k]`) | not an error by itself: the bounds are not known to be in range, often because a ghost value's length is forgotten in the loop | restate the length in the invariant (R4) |
| `(mut_ref_future(old(es)))` in the ✔/✘ tree | `final(es)`; `mut_ref_current(old(es))` is `old(es)` | nothing |
| note: automatically chose triggers … low confidence | information about a `forall`, not an error | nothing |

In the trees Verus writes `v.len()` as `spec_vec_len(v)` and `v[k]` as `v.view().index(k)`.

---

## Part 1 · `flush_all`

Statement: given a well-formed pool, write every dirty frame back and mark it clean, so that
afterwards the pool is still well-formed, every frame holds the same page (`same_page`), no valid
frame is dirty, a reader sees the same database (`logical` unchanged), and a crash loses nothing:
`recover(crash(final(frames)@, final(disk)@)) == logical(old(frames)@, old(disk)@)`.

### Writing back one frame

**R1 · `let e = es[i];` then `es.set(i, Edit { saved: true, ..e })`** changes the **context**.
Reading a `Copy` struct out of a `Vec` gives its value, `e == es@[i]`. The literal
`Edit { saved: true, ..e }` is `e` with one field replaced and every other field taken from `e`.
After `set`, `es@` is the old `es@` with entry `i` replaced: the same length, every other entry
unchanged. In the exercise, `Frame { dirty: false, ..f }` clears the dirty bit and keeps the page.
Placeholders: the guide's `Edit { live, cell, val, saved }`, `i < es.len()`.

| Experiment | Verifier |
|---|---|
| off R1 `es.set(i, Edit { saved: true, ..e });` | ✗ postcondition `final(es)[i as int].saved,` · ✘ `(mut_ref_future(old(es))).view().index(old(i)).saved` |
| probe `assert(es[i as int].val == e.val);` | ✓ known |

Only the `saved` clause fails: without the `set`, `es` is unchanged, so the other clauses still hold.

**R2 · a "different keys" `forall` in the context** changes the **context**: it is what tells the
verifier that writing one key leaves the others alone. Saving edit `i` writes `sheet[cell_i]`.
Another live saved edit `j` still matches the sheet only if `cell_j != cell_i`, and that is
`distinct`'s instance at `(i, j)`. The verifier fires it by itself, because `es[i]` and `es[j]` both
appear. In the exercise this clause is inside the frozen `wf`, so keeping `wf(frames@, disk@)` in the
loop invariant carries it: a write-back to `disk[pid_i]` cannot disturb another clean frame.
Placeholders: the guide's `ok` (3 edits, 16 cells, live saved edits match the sheet) and `distinct`.

| Experiment | Verifier |
|---|---|
| off R2 `distinct(old(es)@),` | ✗ postcondition `ok(final(es)@, final(sheet)@),` · ✘ `ok((mut_ref_future(old(es))).view(), (mut_ref_future(old(sheet))).view())` |

### Unfolding the overlay

**R3 · `assert(s.subrange(0, i + 1).drop_last() =~= s.subrange(0, i));`** changes the
**context**. The overlay `shown` (in the exercise, `logical`) peels off the last edit, so unfolding
`shown(s.subrange(0, i + 1), d)` one step needs "the longer prefix without its last element is the
shorter prefix". `=~=` makes the verifier compare the two sequences element by element; afterwards
the unfolding is the overlay of the first `i` edits with edit `i` laid on top. The same kind of
assert, `s.subrange(0, n) =~= s`, turns the whole prefix into `s` after the loop. Placeholders:
`s: Seq<Edit>`, `d: Seq<u32>`, `0 <= i < s.len()` with `s[i].live`.

| Experiment | Verifier |
|---|---|
| off R3 `assert(s.subrange(0, i + 1).drop_last() =~= s.subrange(0, i));` | ✗ postcondition `shown(s.subrange(0, i + 1), d) == shown(s.subrange(0, i), d).update(s[i].cell as int, s[i].val),` |

### Naming the start

**R4 · `let ghost e0 = es@;`** changes the **context**: `e0` is a ghost value, which exists only
for the proof (the compiled code never reads it). It names `es` as it was at that point, so an
invariant can compare the changing `es` with its start, `es[k].cell == e0[k].cell`. Loop isolation
covers `e0` too: inside the loop only the invariants are known, so even `e0.len() == 3` is unknown
there (the probe) and must be restated if the body needs it. After the loop, `e0 == old(es)@` is
known again, which connects the invariant to an `ensures` written with `old(es)`. Placeholders:
`es: &mut Vec<Edit>` with 3 entries.

| Experiment | Verifier |
|---|---|
| off R4 `forall\|k: int\| 0 <= k < 3 ==> es[k].cell == e0[k].cell,` | ✗ postcondition `forall\|k: int\| 0 <= k < 3 ==> final(es)[k].saved && final(es)[k].cell == old(es)[k].cell,` · ✘ `(mut_ref_future(old(es))).view().index(k).cell == (mut_ref_current(old(es))).view().index(k).cell` |
| probe `assert(e0.len() == 3);` | ✗ unknown |

In the exercise the same probe on `f0` fails, and without `f0.len() == 4` in the invariant the
unfolding assert (R3) on `f0.subrange(0, i + 1)` fails too.

### Induction

**R5 · a recursive call in a `proof fn`** changes the **context**: it is induction. To prove a
property `P(s)` of a recursive spec fn for every `s`, call the lemma on `s.drop_last()`. Its
`ensures`, `P(s.drop_last())`, becomes known, and the one-level unfolding of `shown(s, d)` finishes
`P(s)`. `decreases s.len()` makes the call legal. Here `P` is "laying edits over `d` keeps its
length"; in the exercise it is "laying frames that already match `d` over `d` gives `d`".
Placeholders: `s: Seq<Edit>`, `d: Seq<u32>`.

| Experiment | Verifier |
|---|---|
| off R5 `r5_len(s.drop_last(), d);` | ✗ postcondition `shown(s, d).len() == d.len(),` |

### Worked combinations

**W1 · R3 + R4:** write every live edit into the sheet, in list order; afterwards the sheet is what
the user saw. `s0` names the starting sheet (R4). The invariant says the sheet is `s0` with the
first `i` edits laid over it, `sheet@ == shown(es@.subrange(0, i as int), s0)`; only the bare `i`
needs `as int`. The body unfolds the overlay one edit (R3), and after the loop `es@.subrange(0, 3)`
becomes `es@` (R3). The sheet's length must be restated: `sheet@ == shown(…)` does not give it
without an induction (R5's lemma).

| Experiment | Verifier |
|---|---|
| off W1 `sheet.len() == 16,` | ✗ precondition `sheet.set(e.cell as usize, e.val);` |
| off W1 `sheet@ == shown(es@.subrange(0, i as int), s0),` | ✗ postcondition `final(sheet)@ == shown(es@, old(sheet)@),` |
| off W1 `assert(es@.subrange(0, i + 1).drop_last() =~= es@.subrange(0, i as int));` | ✗ invariant maintained `sheet@ == shown(es@.subrange(0, i as int), s0),` |
| off W1 `assert(es@.subrange(0, 3) =~= es@);` | ✗ postcondition `final(sheet)@ == shown(es@, old(sheet)@),` |

**W2 · R5 in exec code:** a proof fn is called inside `proof { }`, and its `ensures` is known for
the rest of the function. Before the call the fact is unknown (the probe).

| Experiment | Verifier |
|---|---|
| probe `assert(shown(es@, sheet@).len() == sheet.len());` | ✗ unknown |
| off W2 `proof { r5_len(es@, sheet@); }` | ✗ postcondition `n == shown(es@, sheet@).len(),` |

The exercise is W1 on frames and disk, with three changes: only dirty frames are written and then
stored clean (R1); `wf` rides along in the invariant (R2), which also explains why a skipped clean
frame keeps the disk invariant (its data already equals `disk[pid]`); and the end calls your
induction lemma (R5, W2) to show `logical(final frames, final disk) == final disk`.

## Traps

- **Ghost lengths are forgotten in the loop** (R4). Restate `f0.len() == 4`, or the unfolding assert
  fails and "recommendation not met" notes appear at `f0.subrange(…)` and `f0[k]`.
- **`logical` does not unfold by itself** on `f0.subrange(0, i + 1)` (R3). Without the step, the disk
  invariant is "not satisfied at end of loop body", even though it is true.
- **Keep `wf(frames@, disk@)` in the invariant**, not just the facts you think you need: it carries
  the lengths for `frames[i]` and `disk.set`, `pid < 8`, and the distinct-pid clause that keeps the
  other clean frames matching the disk (R2).
- **A clean frame needs no write.** `wf` already says `disk[pid] == data` for it, so the disk
  invariant holds with no step. Writing back every valid frame also verifies; skipping a dirty one
  fails the crash clause.
- **`logical(final frames, final disk) == final disk` is an induction** (R5): by default the
  verifier unfolds `logical` one level only, which covers one frame. Write the lemma and call it
  (W2); it is the intended route, and it holds for a pool of any size.
- **Casts.** `disk.set` takes a `usize`: write `f.pid as usize` (a bare `f.pid` is rejected before
  verification, E0308 "mismatched types"). In `f0.subrange(0, i as int)` only the bare `i` needs
  `as int`; `i + 1` in spec code is already an `int`.
- **`frames[i].dirty = false;`** also verifies in place of R1's `set`; both leave the other fields
  and frames unchanged. Either form is fine; R1 shows the `set` form with a struct update.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| store a struct back with one field changed | `let f = frames[i]; frames.set(i, Frame { dirty: false, ..f });` | R1 |
| write a frame's data to its page | `disk.set(f.pid as usize, f.data);` (the `usize` cast is required) | R1 |
| "a write to one key leaves the others alone" | keep the predicate with the distinct-keys `forall` (`wf`) in the invariant | R2 |
| unfold a last-element overlay one step | `assert(s.subrange(0, i + 1).drop_last() =~= s.subrange(0, i as int));` (only the bare `i` needs `as int`) | R3 |
| the whole prefix is the sequence | `assert(s.subrange(0, n) =~= s);` after the loop | R3 |
| compare with the start of a `&mut` argument | `let ghost f0 = frames@;` before the loop, then `same_page(frames[k], f0[k])` | R4 |
| a ghost value's length inside the loop | restate it: `invariant f0.len() == 4,` | R4 |
| a fact about every list by induction | `proof fn l(s: …) ensures P(s) decreases s.len() { if s.len() > 0 { l(s.drop_last()); } }` | R5 |
| "disk is d0 with the first i frames laid over it" | `invariant disk@ == logical(f0.subrange(0, i as int), d0)` | W1 |
| use a lemma in an exec fn | `proof { l(frames@, disk@); }` | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
