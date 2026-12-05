# M166 · Redo replay with the pageLSN test: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `for` loops with invariants, `u8`/`u32`/
`u64`/`usize`, `Vec` and its view `v@`, `v.set`, `spec fn`, `proof fn`, `forall`. M037's
`drop_last` unfolding (R6 here is a refresher).
**New here:** reading and writing tuples in a `Vec` (`let (a, b, c) = v[i];`, `v.set(k, (a, b))`),
a write guarded by a test that reads the current state (the spec's `if … { update } else { s }`),
and `old(v)` inside a loop invariant to relate a `&mut` argument to its starting value.

**Redo recovery (frozen in the exercise).** A page is a pair `(pageLSN, value)`. An LSN (log sequence
number) numbers an update; a page's pageLSN is the LSN of the last update written into it. A log
record `(lsn, pid, value)` says "update `lsn` set page `pid` to `value`". After a crash, recovery
replays the log against the pages on disk. Some pages were flushed after some updates, so they
already hold them: if page `pid`'s pageLSN is `>= lsn`, redo **skips** the record; otherwise it
writes `(lsn, value)` into the page. This is the ARIES pageLSN test, the reason replaying a record
twice is harmless. This exercise does not prove that: here you prove only that `redo` follows
`redo_spec`, and H090 and H091 prove idempotence later. `redo_spec(s, log)` replays `log` from the pages `s` in order (it peels off
the LAST record, like M037's `sum`), applying a record only when `pid < s.len()` and
`lsn > s[pid].0`. The exercise has 8 pages, numbered `0..7` by their page id `pid` (`pages[pid]` is
page `pid`), and every `pid` in the log is `< 8`.

```
 pages:  p0 = (3, 10)   p1 = (0, 0)   …     log: (2, 0, 7)  (3, 0, 10)  (4, 1, 5)  (5, 0, 9)
 (2, 0, 7):   2 > 3? no  -> skip   (page 0 already holds update 3, which came after update 2)
 (3, 0, 10):  3 > 3? no  -> skip   (page 0 holds exactly this update)
 (4, 1, 5):   4 > 0? yes -> p1 = (4, 5)
 (5, 0, 9):   5 > 3? yes -> p0 = (5, 9)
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

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M166` checks that.
To try a checkpoint on the exercise itself, work on a copy and run `tools/check-file <copy>`.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what is known at the end does not imply that clause | the invariant or `assert` that supplies it (W1) |
| invariant not satisfied at end of loop body | one pass of the body does not keep the invariant | an unfolding step in the body (R6), or the right guard on the write (R2, W2) |
| precondition not satisfied (at `v[i]` or `v.set(i, x)`, pointing into `std_specs/vec.rs` or `pervasive.rs`) | the index is not known to be below the length | the length (R3) or the restated bound on the index (R4) in the invariant |
| possible arithmetic underflow/overflow | an exec `+` may leave its type's range | a guard or invariant that bounds the value (R2, R5) |
| assertion failed | the asserted fact is not known there | the step that would supply it |
| `(mut_ref_future(old(pages)))` in the ✔/✘ tree | `final(pages)`; `mut_ref_current(old(pages))` is `old(pages)` | nothing |
| `… =~= …` followed by `datatype is opaque here` | a failed `==` between sequences; the tree cannot split it further | the missing `=~=` step or invariant |
| error[E0277] "cannot be indexed by `u32`" (before verification) | a `Vec` index must be a `usize` | `pages[pid as usize]` |
| error[E0308] mismatched types (before verification) | e.g. `log@.subrange(0, i)` with `i: usize` | `log@.subrange(0, i as int)` |

In the trees Verus writes `v.len()` as `spec_vec_len(v)` and `v[k]` as `v.view().index(k)`.

---

## Part 1 · `redo`

Statement: given 8 pages and a log whose every `pid` is `< 8`, replay the log into `pages` in place,
so that `final(pages)@ == redo_spec(old(pages)@, log@)`.

### Tuples

**R1 · `let (k, x) = v[i];` and `w.set(j, (x, true))`** change the **context**. Destructuring names
the fields of entry `i`, so `k == v[i].0` and `x == v[i].1` are known. `set` with a tuple literal
writes the whole pair: afterwards `w@ == old(w)@.update(j, (x, true))`, every other entry unchanged.
Spec code reads a field with `.0`, `.1`, … and writes a pair as `(a, b)`. Placeholders:
`w: Vec<(u32, bool)>`, `v: &Vec<(u8, u32)>` (slot, amount).

| Experiment | Verifier |
|---|---|
| probe `assert(k == v[i as int].0 && x == v[i as int].1);` | ✓ known |
| off R1 `w.set(k as usize, (x, true));` | ✗ postcondition `final(w)@ == old(w)@.update(v[i as int].0 as int, (v[i as int].1, true))` |

### A guarded write

**R2 · an early `return` when the guard fails** changes the **context** of the lines below it: there
the guard is known to hold. It is how exec code follows a spec of the shape
`if guard { s.update(..) } else { s }`: skip, or write. Without it the write always happens, which
the `else` branch rules out. In a loop body the same thing is an `if` with no `else` around the
write. Placeholders: saturating hit counters `t: Vec<u32>`, `bump(t, k)` = add 1 to `t[k]` unless it
is already 100.

| Experiment | Verifier |
|---|---|
| off R2 `if t[k] >= 100 { return; }` | ✗ overflow `t.set(k, c + 1);` · ✗ postcondition `final(t)@ == bump(old(t)@, k as int)` · ✘ `c + 1 < 4294967296` |
| probe `assert(t[k as int] < 100);` | ✓ known |

### The loop's invariants

**R3 · the length of a `&mut` Vec changed by `set`** changes the **context**: inside and after the
loop only the invariant describes the Vec, even its length. `t.len() == 4` brings it back, so
`t.set(i, …)` is in bounds. Placeholders: `t: Vec<u32>` of length 4.

| Experiment | Verifier |
|---|---|
| off R3 `t.len() == 4,` | ✗ precondition `t.set(i, 0);` · ✗ invariant maintained `forall\|k: int\| 0 <= k < i ==> t[k] == 0` · ✗ postcondition `final(t).len() == 4` |

**R4 · loop isolation for a `forall` in `requires`** changes the **context**: the function's
`requires` are not known inside the loop, including a `forall` about an input the loop only reads.
Restate it in the invariant (copy the `#[trigger]` too). Placeholders: accesses `a: &Vec<u8>`, every
`a[j] < 4`.

| Experiment | Verifier |
|---|---|
| off R4 `forall\|j: int\| 0 <= j < a.len() ==> #[trigger] a[j] < 4,` | ✗ precondition `t.set(k as usize, 0);` |

**R5 · `old(t)` in a loop invariant** changes the **goal list**: it means `t` at the start of the
**function**, not of the loop, so an invariant can relate the current `t` to the original. In the
exercise that is `pages@ == redo_spec(old(pages)@, …)`; `redo_spec(pages@, …)` would replay from the
current pages, which is wrong. (`let ghost p0 = pages@;` before the loop and `p0` in the invariant
also verifies.) Placeholders: `t: Vec<u32>`, add 1 to each of 4 entries.

| Experiment | Verifier |
|---|---|
| off R5 `forall\|k: int\| i <= k < 4 ==> t[k] == old(t)[k],` | ✗ overflow `t.set(i, c + 1);` · ✗ invariant maintained `forall\|k: int\| 0 <= k < i ==> t[k] == old(t)[k] + 1` · ✘ `c + 1 < 4294967296` |
| probe `assert(t[i as int] == old(t)[i as int]);` | ✓ known |

### Unfolding the spec function

**R6 · `assert(a.subrange(0, k + 1).drop_last() =~= a.subrange(0, k));`** changes the **context**.
`resets` (in the guide) and `redo_spec` (in the exercise) peel off the last record. Unfolding
`resets(t, a.subrange(0, k + 1))` needs "the longer prefix without its last element is the shorter
prefix", which the verifier does not see by itself; `=~=` makes it compare element by element.
Placeholders: `resets(t, a)` replays the resets `a: Seq<u8>` (slot numbers) from `t`, each one
`zero(t, k)` = set `t[k]` to 0.

| Experiment | Verifier |
|---|---|
| off R6 `assert(a.subrange(0, k + 1).drop_last() =~= a.subrange(0, k));` | ✗ postcondition `resets(t, a.subrange(0, k + 1)) == zero(resets(t, a.subrange(0, k)), a[k] as int)` |

### Worked combinations

**W1 · R3 + R4 + R5 + R6:** replay a list of resets into the counters in place. Every reset is
written; there is no test. Invariant: the length, the restated slot bound, and
`t@ == resets(old(t)@, a@.subrange(0, i as int))`. Body: unfold `resets` one step, then the write.
After the loop the replayed prefix is `a@.subrange(0, a.len())`, and one more `=~=` makes that `a@`.

| Experiment | Verifier |
|---|---|
| off W1 `t@ == resets(old(t)@, a@.subrange(0, i as int)),` | ✗ postcondition `final(t)@ == resets(old(t)@, a@)` |
| off W1 `assert(a@.subrange(0, i + 1).drop_last() =~= a@.subrange(0, i as int));` | ✗ invariant maintained `t@ == resets(old(t)@, a@.subrange(0, i as int))` |
| probe `assert(t@ == resets(old(t)@, a@));` | ✗ assertion `assert(t@ == resets(old(t)@, a@));` |
| off W1 `assert(a@.subrange(0, a.len() as int) =~= a@);` | ✗ postcondition `final(t)@ == resets(old(t)@, a@)` |

**W2 · R1 + R2:** one submission into a table of best scores `b: Vec<(u32, u32)>`, where
`b[k] = (score, round)`. `best(b, sc, k, r)` replaces `b[k]` by `(sc, r)` only when `sc` beats the
stored score `b[k].0` (an equal score does not). The test reads the current entry's first field,
and the early `return` skips the write when the test fails; the write stores a whole pair.

| Experiment | Verifier |
|---|---|
| off W2 `if sc <= b[k as usize].0 { return; }` | ✗ postcondition `final(b)@ == best(old(b)@, sc, k as int, r)` |
| probe `assert(sc > b[k as int].0);` | ✓ known |
| off W2 `b.set(k as usize, (sc, r));` | ✗ postcondition `final(b)@ == best(old(b)@, sc, k as int, r)` |

The exercise puts W2's step inside W1's loop, on pages and log records. Each record is read as a
triple (R1). The test is the pageLSN test, comparing the record's `lsn` with the page's `.0`. In a
loop an early `return` would end the whole function, so the test becomes an `if` with no `else`
around the write (R2).

## Traps

- **The pageLSN test is strict.** Write only when `lsn > pages[pid].0`. With `>=`, or with no test,
  the redo invariant is "not satisfied at end of loop body": `redo_spec` skips a record whose LSN is
  not above the page's pageLSN (an equal LSN means the page already holds that update).
- **`pages`' length is forgotten in the loop** (R3), and so is "every pid < 8" (R4). Without either,
  `pages[pid as usize]` and `pages.set(…)` give "precondition not satisfied".
- **`redo_spec` does not unfold by itself** on `log@.subrange(0, i + 1)` (R6). Without the step the
  redo invariant fails at the end of the body even though it is true.
- **`old(pages)`, not `pages`, in the invariant** (R5): `redo_spec(pages@, …)` describes replaying
  from the current pages and fails both the invariant and the postcondition.
- **Casts.** `pages[pid as usize]` and `pages.set(pid as usize, …)` need the `usize` cast (a bare
  `pid: u32` is rustc E0277 before verification). In `log@.subrange(0, i as int)` the bare `i`
  needs `as int` (E0308 otherwise); `i + 1` in spec code is already an `int`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| read a log record's fields | `let (lsn, pid, val) = log[i];` | R1 |
| write a page as a pair | `pages.set(pid as usize, (lsn, val));` (the `usize` cast is required) | R1 |
| read a page's pageLSN | `pages[pid as usize].0` | R1 |
| follow `if test { s.update(..) } else { s }` | `if test { v.set(..); }` in a loop, or `if !test { return; }` before the write | R2, W2 |
| the length of a Vec the loop `set`s | `invariant pages.len() == 8,` | R3 |
| a `requires` forall inside the loop | restate it: `forall\|j: int\| 0 <= j < log.len() ==> #[trigger] log[j].1 < 8,` | R4 |
| relate a `&mut` argument to its start | `old(pages)@` in the invariant (or `let ghost p0 = pages@;`) | R5 |
| unfold a last-element spec fn one step | `assert(log@.subrange(0, i + 1).drop_last() =~= log@.subrange(0, i as int));` (only the bare `i` needs `as int`) | R6 |
| "the first i records replayed" | `invariant pages@ == redo_spec(old(pages)@, log@.subrange(0, i as int))` | W1 |
| the whole prefix is the sequence | `assert(log@.subrange(0, log.len() as int) =~= log@);` after the loop | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
