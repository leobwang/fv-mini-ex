# M259 · IOMMU: DMA reaches only mapped pages: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `for` loops with invariants, `u8`/`u64`,
`Vec` and its view `v@`, `spec fn`, `Option` and `match`. From M250: the overflow-safe range check
(R1: test `len > LIMIT || lo > LIMIT - len`, never `lo + len > LIMIT`) and loop isolation (R3:
restate in the invariant whatever the loop needs from before it). **New here:** exec `/` and `%`
by a constant, a bound test before a table index, a `forall` in `requires` that bounds the entry
just read, a ghost counter (`&mut Ghost<nat>`) that bounds how many lookups the code makes, a
witness for a `!forall` goal, a per-block loop whose invariant is stated per element, and the last
block of a range.

**The model** (frozen in the spec):

| Name | Meaning |
|---|---|
| IOVA | the address a device puts on the bus for DMA; the IOMMU translates it to a physical address |
| `PAGE`, `NPAGES` | 4096 bytes per page; the table has 16 entries, so only IOVAs below `NPAGES * PAGE` = 65536 can be mapped |
| `table[p]` | `Some((frame, perms))`: IOVA page `p` is mapped to physical frame `frame` with permission bits `perms`; `None`: unmapped |
| `IOMMU_READ`, `IOMMU_WRITE` | the bit values 1 and 2 in `perms` (Linux's values): the device may read memory, the device may write memory |
| `well_formed(table)` | 16 entries, every mapped frame `< NFRAMES` = 32 (so `frame * PAGE + offset` fits easily in `u64`) |
| `perm_ok(perms, write)` | `perms & IOMMU_WRITE == IOMMU_WRITE` for a write, `perms & IOMMU_READ == IOMMU_READ` for a read |
| `translate_spec(table, a, write)` | `Some(frame * PAGE + a % PAGE)` when `0 <= a`, byte `a`'s page `a / PAGE` is below `NPAGES`, mapped, and `perm_ok`; `None` (a DMA fault) otherwise |
| `dma_ok(table, iova, len, write)` | `len > 0` and every byte of `[iova, iova + len)` translates: the IOMMU lets the whole request through |
| `calls: &mut Ghost<nat>` | a ghost count of table lookups: `translate` adds exactly 1, `dma_ok` at most `NPAGES`. `dma_ok` reads the table only through `translate` and never writes `calls` itself |

The spec of `dma_ok` is per byte, over `int`. The code checks one page per pass, so at most 16
lookups whatever `len` is, and the counter clause `final(calls)@ <= old(calls)@ + NPAGES` makes the
verifier check that: one `translate` per byte fails it. `iova`, `len` and `write` come from the
device and are arbitrary.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M259` checks that.
To try a step of the exercise, edit a copy of `problem.rs` and run `tools/check-file <copy>`
(it prints every error in full; plain `./check` prints the last 25 lines and only the message and
location of each earlier error).

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| precondition not satisfied, pointing into `std_specs/vec.rs` | a `v[i]` read where `i < v.len()` is not known | a bound test before the read (R1) |
| note: recommendation not met: value may be out of range of the target type | printed beside that error for `page as usize`: the cast of an unbounded `u64` | the same bound test |
| possible arithmetic underflow/overflow (tree `p * PAGE() < 18446744073709551616 ✘`, `0 <= clip(u64, iova + len) - 1 ✘`) | an exec `*`, `+` or `-` may leave the type's range | a bound from `requires` (R2), a restated bound (M250 R3), or a test first (R6) |
| postcondition not satisfied on `final(calls)@ == old(calls)@ + 1`, tree `(mut_ref_future(old(calls))) == clip(nat, (mut_ref_current(old(calls))) + 1) ✘` | an exit that did not tick the counter | tick before the first return (R3) |
| postcondition not satisfied on `final(calls)@ <= old(calls)@ + NPAGES` | the loop has no counting invariant, or it makes more lookups than pages (one per byte, or a page past the range) | count passes in the invariant (R3), one `translate` per page (R5, R6) |
| postcondition not satisfied, `at this exit` under a `return false` | the `!forall` that `false` must prove has no witness in the context | assert that one byte of the range fails (R4) |
| postcondition not satisfied, at the final `true` | the invariant does not cover every byte of the range | the per-byte invariant (R5) and the right last page (R6) |
| assertion failed | the asserted fact is not known there: for a witness, it does not lie on the page that failed | pick a byte on that page (R4) |
| invariant not satisfied before loop | the invariant is false at the start | the test before the loop that makes it true |
| `x.0 =~= pa` in a tree, for an `Option` `x` | the payload of `x`: the address the spec computes, compared with yours | compute it the spec's way (`frame * PAGE + iova % PAGE`) |

In the trees Verus writes `v.len()` as `spec_vec_len(v)` (or `tmp%.view().len()` for an argument),
`v[k]` as `v.view().index(k)`, a named constant as `PAGE()`, a tuple field as `.0`, every
parameter as `old(…)`, and for a `&mut` parameter `old(c)` and `final(c)` as
`mut_ref_current(old(c))` and `mut_ref_future(old(c))`.

---

## Part 1 · `translate`

Statement: `translate(table, iova, write, calls)` returns `Some(pa)` with `pa` the address
`translate_spec` gives, or `None` exactly when `translate_spec` is `None`, and adds exactly 1 to
`calls`. It needs `well_formed(table@)`.

### Page number and offset

**R1 · exec `m / HOUR` and `m % HOUR`** change the **context**: by a constant, the verifier knows
`m == HOUR * (m / HOUR) + m % HOUR` and `0 <= m % HOUR < HOUR`, and neither operation can overflow.
Nothing bounds the block number `m / HOUR`, though, so it can index a table only after a test:
`if h >= NHOURS { return None; }`. Placeholders: `hours: &Vec<Option<(u32, u8)>>` with 24 entries,
the minute `m: u32` (the exercise: `table`, `iova: u64`, `PAGE`, `NPAGES`).

| Experiment | Verifier |
|---|---|
| probe `assert(m == HOUR * h + m % HOUR);` | ✓ known |
| probe `assert(h < NHOURS);` | ✗ unknown |
| off R1 `if h >= NHOURS { return None; }` | ✗ precondition `hours[h as usize]` · ✗ postcondition `m / HOUR >= NHOURS ==> r is None,` |

### The frame bound

**R2 · a `forall` in `requires` about table entries** changes the **context** at the entry read:
the read mentions `hours@[h]`, the forall's trigger, so the bound on that entry's room is known and
`room * HOUR + k` cannot overflow. In the exercise this `forall` is `well_formed`'s second line,
and it fires on `table[page as usize]`. Placeholders: rooms `< 100`, `k < HOUR`.

| Experiment | Verifier |
|---|---|
| off R2 `forall\|i: int\| 0 <= i < NHOURS && (#[trigger] hours@[i]) is Some ==> (hours@[i]->0).0 < 100,` | ✗ overflow `Some(room * HOUR + k)` · ✗ overflow `Some(room * HOUR + k)` · ✘ `room * HOUR() < 4294967296` |
| probe `assert(room < 100);` | ✓ known |

The two overflow errors are the `*` and the `+`.

### Counting lookups

**R3 · a ghost counter `ticks: &mut Ghost<nat>`** changes the **goal list**: an `ensures` about
`final(ticks)@` is a goal at every exit, so the tick `*ticks = Ghost(ticks@ + 1);` must run before
each `return`. In a loop that ticks once per pass, `ticks@` is forgotten like every variable the
body changes, so an invariant counts the passes: `ticks@ == old(ticks)@ + h`. `old(ticks)@` is the
value at the function's start, not at the loop's. The counter is ghost: it costs nothing at run
time, and exec code cannot read it. In the exercise the tick is `translate`'s first line, and
`dma_ok` gets it from `translate`'s `ensures` at each call; its invariant counts one lookup per
page checked. Placeholders: `ticks` (the exercise: `calls`), 24 passes `h` (the exercise: pages
`p` from `iova / PAGE`).

| Experiment | Verifier |
|---|---|
| off R3 `ticks@ == old(ticks)@ + h,` | ✗ postcondition `final(ticks)@ == old(ticks)@ + NHOURS,` · ✘ `(mut_ref_future(old(ticks))) == (mut_ref_current(old(ticks))) + NHOURS()` |
| probe `assert(ticks@ == old(ticks)@);` | ✗ unknown |
| off R3 `*ticks = Ghost(ticks@ + 1);` | ✗ invariant maintained `ticks@ == old(ticks)@ + h,` |

The probe fails because the context is the invariant, which gives `old(ticks)@ + h`, and `h` is 0
only on the first pass.

### Worked combination

**W1 · R3 + R1 + R2:** the room code of minute `m`, `room * HOUR + m % HOUR`, when `m`'s hour is
booked and its room is `OPEN`. Each call ticks once, the early `None` included (R3); bound the hour
before the read (R1); the `requires` bounds the room at the entry read (R2). The `OPEN` test is
written in `open_at`'s own form, `flags & OPEN == OPEN`.

| Experiment | Verifier |
|---|---|
| off W1 `*ticks = Ghost(ticks@ + 1);` | ✗ postcondition `final(ticks)@ == old(ticks)@ + 1,` · ✗ postcondition `final(ticks)@ == old(ticks)@ + 1,` · ✘ `(mut_ref_future(old(ticks))) == clip(nat, (mut_ref_current(old(ticks))) + 1)` |
| off W1 `if h >= NHOURS { return None; }` | ✗ precondition `match hours[h as usize] {` · ✗ overflow `Some((room, flags)) => if flags & OPEN == OPEN { Some(room * HOUR + m % HOUR) } else { None },` |

The two postcondition errors are the two exits: the early `return None` and the end of the body.
Without the hour test, `well_formed`-style bounds cover only entries below `NHOURS`, so the room
bound is lost too: the overflow comes back.

## Part 2 · `dma_ok`

Statement: return `true` exactly when `len > 0` and every byte `a` with `iova <= a < iova + len`
(over `int`) has `translate_spec(table@, a, write)` Some, with at most `NPAGES` lookups. The ensures
is an `<==>`, so each `return false` must show that some byte fails, and `return true` that all
pass; the counter clause is a goal at every exit too.

### Rejecting: name the failing byte

**R4 · `return false` against `r <==> forall|m| s <= m < s + d ==> P(m)`** changes the **goal**: it
becomes "some `m` in the range has `!P(m)`", and the verifier does not search for that `m`
(ANNOTATION_EFFECTS: a goal `!forall` needs a witness term in the context). Name one that is in the
range: `assert(!P(w));`. Here the closed hour `h` overlaps the range, and the first minute of the
range in hour `h` is the larger of `s` and `h * HOUR`: `h * HOUR` alone may lie below `s` (when `h`
is the range's first hour), and `s` alone may lie in an earlier hour. Placeholders: `[s, s + d)`
with `d > 0`, a closed hour `h` that the range touches.

| Experiment | Verifier |
|---|---|
| probe `assert(s <= h * HOUR);` | ✗ unknown |
| probe `assert(!open_at(hours@, s as int));` | ✗ unknown |
| off R4 `assert(!open_at(hours@, w));` | ✗ postcondition `r <==> forall\|m: int\| s <= m < s + d ==> #[trigger] open_at(hours@, m),` · ✘ `open_at(old(hours).view(), m)` · ✘ `r` |

The exercise needs this twice. At the range reject, the byte is the larger of `iova` and
`NPAGES * PAGE`, the first address past the table. In the loop, at the page `p` that failed, it is
the larger of `iova` and `p * PAGE`. Write it as `let ghost w: int = if … { … } else { … };` (an
`int` exists only in ghost code).

### One block per pass, one invariant per element

**R5 · a loop over blocks with an invariant over elements** changes the **goal list**: the
invariant is "every minute from the start up to hour `h`'s start is open", stated with a `forall`
over minutes `m`, not over hours. One pass checks hour `h`, and the verifier extends the forall over
all of `h`'s 60 minutes by itself, because it knows `m / HOUR == h` for
`h * HOUR <= m < h * HOUR + HOUR`. After the loop the invariant at the last hour is the `ensures`.
Use the ensures' trigger (`#[trigger] open_at(hours@, m)`) in the invariant. Placeholders: hours
`h0..h1`, the getter `hour_open(hours, h)` whose ensures mentions `open_at(hours@, h * HOUR)`.

| Experiment | Verifier |
|---|---|
| off R5 `forall\|m: int\| h0 * HOUR <= m < h * HOUR ==> #[trigger] open_at(hours@, m),` | ✗ postcondition `r <==> forall\|m: int\| h0 * HOUR <= m < h1 * HOUR ==> #[trigger] open_at(hours@, m),` · ✘ `open_at(old(hours).view(), m)` |
| probe `assert(!open_at(hours@, h * HOUR));` | ✓ known |

Here the `return false` needs no R4 step: the range starts at an hour boundary, so `h * HOUR` is in
it, and the getter's ensures already put `open_at(hours@, h * HOUR)` in the context. In the
exercise the range starts at `iova`, anywhere inside its first page, so `p * PAGE` is not always in
it: that is why `dma_ok` needs R4's larger-of-two byte.

### The pages a range touches

**R6 · the last block of `[s, s + d)` is `(s + d - 1) / HOUR`**, the block of its last element.
`(s + d) / HOUR` is one block too far when `s + d` is a block boundary, and a loop up to it checks a
page the range does not touch, so a correct `true` can come out `false`. The last block exists
only for `d > 0`, and exec `s + d - 1` underflows at `s + d == 0`, so test `d == 0` first (in the
exercise, `len == 0` returns `false` by the policy anyway). Placeholders: `s d: u32` with
`s + d <= NHOURS * HOUR`.

| Experiment | Verifier |
|---|---|
| off R6 `if d == 0 { return 0; }` | ✗ overflow `(s + d - 1) / HOUR` · ✘ `0 <= clip(u32, s + d) - 1` |
| probe `return (s + d) / HOUR;` | ✗ postcondition `d > 0 ==> r * HOUR < s + d,` · ✘ `r * HOUR() < old(s) + old(d)` |

`dma_ok` combines R3, R4, R5 and R6 with M250's range check: reject `len == 0` (R6) and a range past the
table (M250 R1, with R4's byte), then loop `p` over `iova / PAGE ..= last` (R6) with R5's per-byte
invariant, R3's counting invariant and the restated facts, calling
`translate(table, p * PAGE, write, calls)` and returning `false` with R4's byte at the first
`None`.

## Traps

- **The last page is `(iova + len - 1) / PAGE`** (R6). With `(iova + len) / PAGE` the loop checks one
  page too many when `iova + len` is page-aligned; Verus reports the `return false` in the loop,
  on both the counter clause and the `r <==>` clause.
- **`iova + len` can overflow `u64`.** The device picks both. Reject first with
  `len > end || iova > end - len` (M250 R1), `end = NPAGES * PAGE`; after that `iova + len - 1` and
  `p * PAGE` are safe, as long as the bound is restated in the invariant.
- **A `return false` needs a byte, and the byte must be in the range** (R4). `p * PAGE` lies below
  `iova` on the first page; `iova` lies on an earlier page for every later `p`. Take the larger.
- **Loop isolation forgets `last`'s definition and `well_formed`** (M250 R3). Without them, `p` has
  no bound (overflow on `p * PAGE`) and the `translate` call's `requires` fails.
- **The page number of an arbitrary `iova` is up to 2^52.** Test `page >= NPAGES` before
  `table[page as usize]` (R1); the frame bound from `well_formed` holds only for entries below
  `NPAGES` (R2).
- **Linux's test `perms & need != 0` is not `perms & need == need` to the ordinary solver**, which
  does not know `&`: write `perm_ok`'s own form, or the match clause fails.
- **Tick before the first `return`** (R3). A tick after `if page >= NPAGES { return None; }`
  misses that exit, and `final(calls)@ == old(calls)@ + 1` fails there.
- **`(frame << 12) | (iova & 0xfff)`** is the hardware's way to build the address, but outside
  `by (bit_vector)` the solver does not know `<<` or `|`: compute `frame * PAGE + iova % PAGE`.
- **A per-byte loop (one `translate` per byte, over `iova..iova + len`) fails** the counter clause
  `final(calls)@ <= old(calls)@ + NPAGES`: it makes up to 65536 lookups where the IOMMU makes one
  per page. No invariant can save it; the per-page loop is the exercise.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| page number and offset | `let page = iova / PAGE;` and `iova % PAGE` (by a constant: no overflow, exact facts known) | R1 |
| index a table by an untrusted page number | `if page >= NPAGES { return None; }` before `table[page as usize]` | R1 |
| a bound on the entry just read | nothing: a `requires` forall triggered by `table[p]` fires on the read | R2 |
| count each call in a ghost counter | `*calls = Ghost(calls@ + 1);` before the first `return` | R3 |
| count a loop's calls | `invariant calls@ == old(calls)@ + (p - p0)` | R3 |
| a bit test the spec states as `x & b == b` | write that form; `x & b != 0` is unrelated to it without `by (bit_vector)` | |
| `return false` against `r <==> forall…` | `let ghost w: int = …;` then `assert(!P(w));` with `w` in the range | R4 |
| the byte of a range on page `p` | `if lo > p * PAGE { lo as int } else { p * PAGE }` | R4 |
| check per block, specify per element | `invariant forall\|a: int\| lo <= a < p * PAGE ==> #[trigger] P(a)` | R5 |
| the last page of `[lo, lo + n)`, `n > 0` | `(lo + n - 1) / PAGE`, after `if n == 0 { return …; }` | R6 |
| `lo + n <= LIMIT` without overflow | `if n > LIMIT \|\| lo > LIMIT - n { return …; }` | M250 R1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
