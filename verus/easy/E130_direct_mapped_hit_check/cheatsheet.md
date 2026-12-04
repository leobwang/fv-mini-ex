# E130 · Direct-mapped hit check: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `u32`/`u64`, `/` and `%` on integers,
`Vec` and its view `v@`, `spec fn`. E044 (*Narrowing casts*): a narrowing cast `e as T` is exact
only when `e` is known to fit in `T`, so reduce first. **New here:** reading a `Vec` at an index
computed from an address, `u64` to `usize` as a narrowing cast, and the vocabulary of a
direct-mapped cache that the later cache problems reuse.

**The cache in this problem.** A *line* is 64 consecutive bytes; byte address `a` lies in line
`a / 64`, at *offset* `a % 64` inside it. A *direct-mapped* cache with 64 *sets* keeps each line in
exactly one set, `set_of(a) = (a / 64) % 64`. Many lines share a set, so the set also stores the
*tag*, the address bits above offset and set: `tag_of(a) = a / 4096` (`4096 = 64 * 64`, which is
also `(a / 64) / 64`). `valid[s]` says whether set `s` holds a line at all. A *hit* is: the set is
valid and its stored tag is `tag_of(a)`. In bits: offset is bits 5..0, set is bits 11..6, tag is
bits 63..12.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E130` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| precondition not satisfied, at a read `v[i]` (the second pointer is into `std_specs/vec.rs`) | the index is not known to be below `v.len()` | a `requires` on the length (R1), and an index known small: reduce before the cast (R2) |
| postcondition not satisfied (`failed this postcondition` under the `ensures` clause) | the value returned is not known to be the spec's; here usually the cast's value is unknown | reduce first, then cast (R2) |
| note: recommendation not met: value may be out of range of the target type | a narrowing cast whose value may not fit; a note, not an error, shown next to a real failure | the same: the failure above it comes from the cast's unknown value |
| note: recommendation not met (pointing at `v[…]` in an `ensures`) | a spec-code index that is not known to be in range; a note, printed beside a real error | fix the real error; the note goes away with it |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the trees Verus writes the parameter `t` as `old(t)` (its value as passed in) and `v[k]` as
`v.view().index(k)`.

---

## Part 1 · `is_hit`

Statement: given the 64 stored tags and valid bits of a direct-mapped cache (64 sets, 64-byte
lines) and a byte address `a`, return whether `a` hits: `valid[set_of(a)]` and
`tags[set_of(a)] == tag_of(a)`.

### Reading a Vec

**R1 · reading `v[i]`** adds a **goal**: `i < v.len()`, reported as "precondition not satisfied"
at the read. The verifier proves it from what the context says about the length (a `requires`)
and about `i`. Afterwards the value read is `v@[i]`, so the ensures `r == v[i as int]` holds.
Placeholders: `v: &Vec<u32>` with 24 entries, `i: usize`.

| Experiment | Verifier |
|---|---|
| off R1 `v.len() == 24,` | ✗ precondition `v[i]` |
| probe `assert(i < v.len());` | ✓ known |

### The index from a u64

**R2 · reduce first, then cast to `usize`** changes the **context**. `e as usize` from a `u64` is
a narrowing cast: `usize` may be 32 bits, so the verifier knows `e as usize == e` only when `e` is
known to be small (E044). After `h = h % 24` the context has `h < 24`, so `h as usize` is exactly
`h`: a valid index, and equal to the spec formula `hour_of(t)`, whose body the verifier knows
because `hour_of` is a plain spec fn. Cast first and reduce afterwards, and the index is in range
but of an unknown value. Placeholders: `t: u64` seconds, `h: u64` its hour, `v: &Vec<u32>` with
24 entries.

| Experiment | Verifier |
|---|---|
| probe `assert(t as usize == t);` | ✗ unknown |
| probe `assert((t as usize) % 24 == t % 24);` | ✗ unknown |
| off R2 `h = h % 24;` | ✗ postcondition `r == v[hour_of(t)],` · ✗ precondition `v[h as usize]` |
| probe `assert(h as usize == hour_of(t));` | ✓ known |

### Worked combinations

**W1 · R2 + R1:** two tables of 24 entries read at one slot. `booked[h]` says whether hour `h` of
the day has a booking and `day[h]` says for which day; "booked right now" is the slot of
`hour_of(t)` being booked for `day_of(t)`. The slot is computed once, reduced before the cast
(R2), and both reads are in bounds by the two length `requires` (R1).

| Experiment | Verifier |
|---|---|
| off W1 `day.len() == 24,` | ✗ precondition `day[h]` |
| probe `let h = (t / 3600) as usize % 24;` | ✗ postcondition `r == (booked[hour_of(t)] && day[hour_of(t)] == day_of(t)),` · ✘ `old(booked).view().index(hour_of(old(t)))` |

The probe casts before reducing: both reads are in bounds (any `usize` `% 24` is below 24), but
the verifier no longer knows which slot was read. The exercise is W1 with 64 sets for 24 hours,
valid bits for bookings, and the tag for the day.

## Traps

- **`u64` to `usize` is narrowing** (R2's first probe), even on a 64-bit machine: Verus checks the
  code for both 32-bit and 64-bit `usize`. Reduce the `u64` first; then the cast is exact.
- **Cast first, reduce afterwards verifies the reads but not the result.** `(a / 64) as usize % 64`
  is below 64, so no precondition fails; only the postcondition does, because the cast's value is
  unknown (R2's second probe).
- **The tag is a `u64` compare.** `tags[s] == a / 4096` compares two `u64`s; no cast is needed.
  `(a / 64) / 64` works too: the verifier knows it equals `a / 4096`.
- **Shifts and masks** (`(a >> 6) & 63`, `a >> 12`), as hardware writes them, have no arithmetic
  meaning for the verifier outside `by (bit_vector)` (E113). With them you also need
  `assert(((a >> 6) & 63) == (a / 64) % 64 && a >> 12 == a / 4096) by (bit_vector);` before the
  index is known to be in range (the parentheses matter: `&` binds more loosely than `==`). `/`
  and `%` by a literal need nothing.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a read `v[i]` that verifies | `requires v.len() == N` and `i < N` known at the read | R1 |
| a `usize` index from a `u64` | reduce, then cast: `((x / 64) % 64) as usize` | R2 |
| set index of byte address `a` (64-byte lines, 64 sets) | `(a / 64) % 64` | Part 1 |
| tag of `a` (bits above offset and set) | `a / 4096` | Part 1 |
| two tables read at one computed slot | compute the slot once, then `t1[s] && t2[s] == …` | W1 |
| try a SKELETON checkpoint | edit a copy of `problem.rs`, then `tools/check-file <copy>` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
