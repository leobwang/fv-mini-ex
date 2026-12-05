# M158 · Insert a record into a slotted page: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `for` loops with invariants,
`u8`/`u16`/`usize`, `Vec` and its view `v@`, `v.set`, `spec fn`, `forall`; `&mut` parameters with
`old(p)` (the value when the function is called) and `final(p)` (the value when it returns), as in
E116; the slotted page and the le16 decode from M157.
**New here:** encoding a `u16` into two bytes, a frame clause on a writer (E116's, now used by a
caller), writing a range of a `Vec` in place, `old(v)` inside a loop invariant, and `assert forall …
implies … by { … }` to prove the `forall` of a well-formedness predicate after a change.

**The page (frozen in the exercise).** A page `p` is `PAGE = 128` bytes. `le16(p, k)` is
`p[k] + 256 * p[k + 1]`, a little-endian `u16` (low byte first). The header holds
`nslots = le16(p, 0)` and `free_end = le16(p, 2)`. Slot `i` is 4 bytes at `HDR + 4 * i`, with
`HDR = 4`: `slot_off(p, i) = le16(p, HDR + 4 * i)` and `slot_len(p, i) = le16(p, HDR + 4 * i + 2)`.
Record `i` is the bytes `p[off .. off + len)`. `wf(p)` says: the page has `PAGE` bytes, the slot
directory ends at or below `free_end`, `free_end <= PAGE`, and every slot's record lies in
`[free_end, PAGE)`. Insert puts the new record just below `free_end` and its slot just after the
directory, so the free gap shrinks from both ends:

```
before:  | nslots | free_end | slot 0 … slot n-1 |          free           | old records |
after:   | n + 1  | start    | slot 0 … slot n-1 | slot n |  free  | rec  | old records |
                                                 HDR+4n  HDR+4n+4  start  fe            PAGE
```

The precondition `rec.len() + 4 <= free_end - (HDR + 4 * nslots)` is exactly the room for both.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M158` checks that.
To try a checkpoint on the exercise itself, work on a copy and run `tools/check-file <copy>`.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| precondition not satisfied (at `v.set(k, …)` or `v[k]`, with a "failed precondition" note pointing into vstd: `pervasive.rs` for `v.set`, `std_specs/vec.rs` for `v[k]`) | `k < v.len()` is not known there | a bound restated in the loop invariant (R3) |
| precondition not satisfied (at a call to your own fn) | the callee's `requires` is not known at the call | the fact that gives it, e.g. `p.len() == PAGE` restated in the loop (R3) |
| possible arithmetic underflow/overflow | an exec `+ - *` may leave its type's range | the bound that rules it out (R3) |
| postcondition not satisfied | what is known at the end does not imply that `ensures` clause | a frame clause (R2), a loop invariant (R3, R4), or an `assert forall` (R5) |
| assertion failed (at an `assert forall … by`) | the block does not prove the body for an arbitrary index | the step inside the block that fires the old `forall` (R5, W1) |
| invariant not satisfied at end of loop body | one pass of the body does not keep the invariant | a missing restated bound (R3) |
| `s =~= t` with `✘` in the tree | a failed `==` between sequences, compared element by element | the invariant that states the bytes (R3) |
| note: recommendation not met (at a `subrange` or an index such as `old(p)[k]`) | not an error by itself: an index or bound not known to be in range at that spot | nothing, or the real error's fix |
| note: automatically chose triggers … low confidence | information about a `forall`, not an error | nothing |

In the trees Verus writes `v.len()` as `spec_vec_len(v)`, `v[k]` as `v.view().index(k)`,
`final(p)` as `mut_ref_future(old(p))` and `old(p)` as `mut_ref_current(old(p))`. Inside a loop or
after a call, the current `p` is `mut_ref_current(p)`.

---

## Part 1 · `insert`

Statement: given a well-formed page `p` and a record `rec` with `1 <= rec.len()` that fits together
with one more slot, insert it and return its slot number `s == nslots(old(p)@)`. The new page is
`wf`, has `nslots + 1` slots, has `free_end(final(p)@) == free_end(old(p)@) - rec.len()` (the insert
uses exactly `rec.len() + 4` bytes of the free gap, so the next insert still finds the rest), slot
`s` has length `rec.len()` and its bytes are `rec@`, and every old slot `i < nslots(old(p)@)` keeps
its `slot_off`, its `slot_len` and its record bytes.

### Writing a field

**R1 · `(x % 256) as u8`** changes the **context**: `x % 256` is below 256, so the cast keeps its
value and the byte written is known. A bare `x as u8` has an unknown value whenever `x` might be
256 or more (Verus adds the note "value may be out of range of the target type"), so nothing about
the byte is known. The high byte is `(x / 256) as u8`. The guide's field is big-endian (high byte at
`k`); the exercise's is little-endian (low byte at `off`, high byte at `off + 1`). Placeholders:
`p: &mut Vec<u8>`, `k: usize` with `k + 1 < old(p).len()`, `x: u16`.

| Experiment | Verifier |
|---|---|
| probe `p.set(k + 1, x as u8);` | ✗ postcondition `be16(final(p)@, k as int) == x,` |

**R2 · a frame clause** in a writer's `ensures`,
`forall|i: int| 0 <= i < old(p).len() && i != k && i != k + 1 ==> final(p)[i] == old(p)[i]`, changes
the **context** at each call. After a call the caller knows only what the callee's `ensures` say:
without the frame clause every byte of `p` is unknown afterwards, so a second write loses the first
field. In the exercise, insert writes four fields (slot `n`'s off and len, `free_end`, `nslots`) one
after another, and the frame clause also keeps the copied record and the old slots. Write the casts
at the call: `write_u16(p, d, start as u16)` is exact, since `start <= PAGE` is known. Placeholders:
the guide's writer `r1_put_be16`, a page of 8 bytes.

| Experiment | Verifier |
|---|---|
| off R2 `forall\|i: int\| 0 <= i < old(p).len() && i != k && i != k + 1 ==> final(p)[i] == old(p)[i],` | ✗ postcondition `be16(final(p)@, 0) == 300,` |

The step sits in `r1_put_be16`'s `ensures`; the failure shows in its caller `r2_two_fields`.

### The copy loop

**R3 · writing a range in place** with `v.set(a + j, w[j])` changes the **goal list**: the loop
keeps "the bytes written so far are right", `forall|k: int| 0 <= k < j ==> v[a + k] == w[k]`. A set
changes one byte, so the earlier `k` keep theirs. The loop forgets the `requires` and every fact
from before it (loop isolation, M157 R4), so restate the bound `a + n <= v.len()` that keeps
`v[a + j]` in range and `a + j` from overflowing. At `j = n` the `forall` gives the subrange `==` in
the `ensures` with no further step: an `==` between sequences written in an `ensures` is proved
element by element. Casts: `a + k` with `k: int` is already an `int`; only a bare `usize` bound
needs `as int`, as in `final(v)@.subrange(a as int, a + w.len())`. Placeholders: `v: &mut Vec<u8>`,
`a: usize`, `w: &Vec<u8>` with `a + w.len() <= old(v).len()`.

| Experiment | Verifier |
|---|---|
| off R3 `a + n <= v.len(),` | ✗ overflow `v.set(a + j, w[j]);` · ✗ precondition `v.set(a + j, w[j]);` |
| off R3 `forall\|k: int\| 0 <= k < j ==> v[a + k] == w[k],` | ✗ postcondition `final(v)@.subrange(a as int, a + w.len()) == w@,` |
| probe `assert(v[a + j] == w[j as int]);` | ✓ known |

In the exercise the range is `[start, start + len)` with `start = fe - len`, and the restated facts
are `p.len() == PAGE`, `rec.len() == len` and `start + len == fe <= PAGE`.

**R4 · `old(v)` in a loop invariant** changes the **goal list**. `old(v)` names `v` as it was when
the function was called, so the loop can carry a frame invariant: every byte outside the part
written so far still has its old value,
`forall|k: int| 0 <= k < v.len() && !(a <= k < a + j) ==> v[k] == old(v)[k]`. Without it, after the
loop the verifier knows nothing about the bytes the loop did not write: a loop forgets what it
changed except what its invariant says. In the exercise this is what keeps the header, the slot
directory and the old records. Placeholders: as in R3.

| Experiment | Verifier |
|---|---|
| off R4 `forall\|k: int\| 0 <= k < v.len() && !(a <= k < a + j) ==> v[k] == old(v)[k],` | ✗ postcondition `forall\|k: int\| 0 <= k < a ==> final(v)[k] == old(v)[k],` |

### Proving the new page well formed

**R5 · `assert forall|k: int| P(k) implies Q(k) by { … }`** changes the **goal**: prove `Q(k)` for
an arbitrary `k` with `P(k)` known, which is how a `forall` inside a predicate such as
`fine(final(b)@)` (or `wf(final(p)@)`) gets proved. Inside the block the old predicate's `forall` is
still used only at terms that match its trigger, and the goal mentions `ptr(b@, k)`, the **new**
bucket. One assert that mentions `ptr(old(b)@, k)` fires the old `forall` at `k`; then
`ptr(b@, k) == ptr(old(b)@, k)` (byte `2 + k` was not written) finishes it. Mark the trigger on the
`assert forall`'s body the same way as in the predicate (`#[trigger] ptr(b@, k)`). Placeholders: the
guide's bucket `b` (32 bytes: `b[0]` pointers from byte 2, data from `low = b[1]` up to 32), a new
`low` value `x`.

| Experiment | Verifier |
|---|---|
| probe `assert(fine(b@));` | ✗ unknown |
| off R5 `assert(old(b)[1] <= ptr(old(b)@, k));` | ✗ assertion `assert forall\|k: int\| 0 <= k < b[0] implies b[1] <= #[trigger] ptr(b@, k) < 32 by {` |

In the exercise the trigger is `slot_off`, and the assert to write is
`assert(free_end(old(p)@) <= slot_off(old(p)@, i));`.

### Worked combination

**W1 · R5 with a case split:** append pointer `x` to the bucket. The new `forall` has one more
index than the old one. For `k < cnt` it comes from the old `forall` (fire it as in R5); for
`k == cnt` it is the new pointer `x`, known from the set. An `if k < c { … }` inside the `by` block
separates them, because the old `forall` says nothing at `k == cnt`.

| Experiment | Verifier |
|---|---|
| probe `assert(old(b)[1] <= ptr(old(b)@, k));` | ✗ unknown |
| off W1 `assert(old(b)[1] <= ptr(old(b)@, k));` | ✗ assertion `assert forall\|k: int\| 0 <= k < b[0] implies b[1] <= #[trigger] ptr(b@, k) < 32 by {` |

The probe is the same assert outside the `if`: at `k == cnt` it is false. The exercise is W1 with
slot `n` as the new index, after R3 and R4 have copied the record and kept the rest of the page.

## Traps

- **The frame clause of your writer is what keeps the page.** If `write_u16` lacks it (R2), every
  call wipes what insert knows: `wf(final(p)@)` fails.
- **Loops forget.** Restate `p.len() == PAGE`, `rec.len() == len` and `start + len == fe <= PAGE` in
  the copy loop (R3), and keep the frame invariant with `old(p)` (R4): without it the old records and
  the header are unknown after the loop.
- **The new page's `wf` forall needs an `assert forall`** whose `by` block splits on `i < n`. Only an
  assert that mentions `slot_off(old(p)@, i)` fires the old `wf` (R5); at `i == n` the old `wf` says
  nothing (W1).
- **Narrow with `% 256` and `/ 256`** (R1): `x as u8` has an unknown value. Inside the exercise,
  `start as u16`, `len as u16` and `(n + 1) as u16` are exact: the verifier knows each is below
  `PAGE`.
- **Little-endian:** the low byte goes at `off`, the high byte at `off + 1`. The guide's `be16` is
  big-endian on purpose.
- **`note: recommendation not met` at `old(p)[k]`** appears next to any real error in insert: the
  loop forgets `wf(old(p)@)`, so `old(p).len()` is unknown there. It is a note, not an error.
- **`free_end` drops by exactly `rec.len()`.** The ensures checks it, so setting `free_end` to the
  end of the new directory (`d + 4`), as a record placed right after the directory would need,
  fails `free_end(final(p)@) == free_end(old(p)@) - rec.len()` even though that page is still `wf`:
  it would have no room left for the next insert.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| the two bytes of a `u16` x | `(x % 256) as u8` (low), `(x / 256) as u8` (high); never `x as u8` | R1 |
| a writer whose caller keeps the rest of the page | `ensures forall\|i: int\| 0 <= i < old(p).len() && i != off && i != off + 1 ==> final(p)[i] == old(p)[i]` | R2 |
| a `usize` value into a `u16` field | `write_u16(p, d, start as u16)`: exact when `start <= PAGE` is known | R2 |
| write `w` into `v[a .. a + n)` | `for j in 0..n invariant a + n <= v.len(), forall\|k: int\| 0 <= k < j ==> v[a + k] == w[k], … { v.set(a + j, w[j]); }` (`a + k` is already `int`) | R3 |
| "the bytes not written are unchanged" | `invariant forall\|k: int\| 0 <= k < v.len() && !(a <= k < a + j) ==> v[k] == old(v)[k]` | R4 |
| prove a `forall` inside a predicate after a change | `assert forall\|k: int\| P(k) implies Q(k) by { assert(…old trigger term at k…); }` | R5 |
| an index that is new, next to old ones | `by { if k < c { assert(…old trigger term at k…); } }` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
