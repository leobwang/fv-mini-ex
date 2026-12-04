# M145 · Translate a virtual address: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** (or **Wn**) here is function **rn_…** (or
**wn_…**) there. Toggle its step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `assert`, `spec fn`, `u64`, `Vec` and its
view `v@`, `Option` and `match`, spec arithmetic on `int`/`nat`, and `assert(F) by (bit_vector);`
(E029). Two more pieces of syntax appear in the signature: `o is None` is true when the `Option`
`o` is `None`; the parameter `Ghost(lvl): Ghost<Map<nat, nat>>` is a ghost argument (E040): `lvl`
exists only for the proof, so `requires` and asserts may use it but exec code never reads it, and
`translate` never needs to mention it. **New here:** bridging a shift-and-mask to the spec's `/` and `%` with `bit_vector`, a
`bit_vector` bound on a masked field for an overflow goal, exact `u64 as usize` casts for `Vec`
reads, `ensures match r { … }` with early returns, and the AND of permissions over the levels of a
page-table walk.

**The paging model** (the frozen text at the top of the spec; every page-table problem of this
topic uses the same text). It is the x86-64 subset '4KP+2MP': 4 levels of tables of 512 entries,
4 KiB pages, and 2 MiB pages at L2 only. Excluded: 1 GiB pages, 5-level paging, caching and
accessed/dirty bits (and PAT), protection keys.

| Symbol | Meaning |
|---|---|
| `mem: Seq<u64>` | physical memory as 8-byte words; frame `f` (a 4 KiB physical page) is the 512 words `f*512 .. f*512+511` |
| `ent(mem, f, i)` | entry `i` of the table in frame `f`: `mem[f*512 + i]` |
| `pte_present(e)` (P, bit 0), `pte_rw(e)` (RW, bit 1), `pte_us(e)` (US, bit 2), `pte_ps(e)` (PS, bit 7), `pte_nx(e)` (NX, bit 63) | the entry's present, writable, user-accessible, 2 MiB-page and no-execute bits |
| `pte_frame(e)` | the frame the entry names: its address field, bits 12..51, shifted down by 12 (`< 2^40`). For a 2 MiB entry, `wf` makes bits 12..20 zero, so this is a multiple of 512 and `pte_frame(e) * 4096` is x86's page base, bits 21..51 (on x86 bit 12 of such an entry is PAT and bits 13..20 are reserved) |
| `l4i(va)`, `l3i(va)`, `l2i(va)`, `l1i(va)` | the table indices of a virtual address: `(va / 2^39) % 512`, `(va / 2^30) % 512`, `(va / 2^21) % 512`, `(va / 2^12) % 512` (L4 = PML4, L3 = PDPT, L2 = PD, L1 = PT) |
| `cr3` | the frame of the top (L4) table |
| `Perm { w, u, x }`, `Tr { pa, perm }` | a permission (write, user, execute) and a translation (physical address, permission) |
| `walk(mem, cr3, va)` | the MMU's walk: read L4, L3, L2; stop at L2 when its PS is set (2 MiB page: `pa = frame*4096 + va % 2^21`), else read L1 (`pa = frame*4096 + va % 4096`). `None` at the first non-present entry. `perm` is the AND of RW, of US and of !NX over every entry read |
| `lvl: Map<nat, nat>` | ghost: each page-table frame and its level (1..4) |
| `wf(mem, cr3, lvl)` | `mem.len() <= 2^49` (2^40 frames); `cr3` is a level-4 table; every table lies inside `mem`; every present entry of a level-`l` table (`l >= 2`) that is not a 2 MiB leaf names a level-`l-1` table; every 2 MiB leaf has address bits 12..20 zero (mask `0x1F_F000`), so its page starts on a 2 MiB boundary |

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M145` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied, at a `return None` or at the final `Some(…)` | the facts at that return do not give its arm of the `match r` | the bridge (R1) or exact read (R3) that ties the exec value to the spec's |
| possible arithmetic underflow/overflow on `f * 512 + i` (tree: `clip(u64, f * 512) + i < 18446744073709551616 ✘`) | nothing bounds the index `i` (an unbridged `>>`/`&`) or the frame `f` (an inexact read before it) | R1 for `i`; R3 for the read that produced `f` |
| possible arithmetic underflow/overflow on `frame * 4096` (tree: `f * 4096 < 18446744073709551616 ✘`) | the leaf's frame is a masked value with no known bound | a `bit_vector` bound, frame `< 2^40` (R2) |
| precondition not satisfied, on `mem[… as usize]` | the index is not known to be below the length | R1 for the index; the bound comes from `wf` |
| note: recommendation not met: value may be out of range of the target type (on `… as usize`) | not an error by itself: the cast's value is unknown, and the errors appear later | `assert(k < mem.len());` before the read (R3) |
| assertion failed | the asserted fact is not known there | the step that would supply it |
| bitvector assertion not satisfied | the formula is false at 64 bits, or needs a fact the bit-vector solver cannot see | check the constants; add `requires` (E114) |

In the trees Verus writes a parameter `mem` as `old(mem)`, `mem@` as `mem.view()`, and a `u64`
result of `*` as `clip(u64, …)`.

---

## Part 1 · `translate`

Statement: walk the four levels in exec code with shifts and masks, and return
`Some((pa, w, u, x))` exactly when `walk(mem@, cr3, va)` is `Some(Tr { pa, perm: Perm { w, u, x } })`,
and `None` exactly when it is `None`. `wf` guarantees that every table the walk reads lies inside
`mem`.

### From bits to numbers

**R1 · `assert(<shift-and-mask> == <divide-and-mod>) by (bit_vector);`** changes the **context**.
Exec `>>` and `&` mean nothing to the ordinary solver, so it does not know that
`(a >> 12) & 0xf`, bits 12..15 of `a`, is the number `(a / 4096) % 16` the spec talks about. Not
even the bound `< 16` is known. The bit-vector solver proves the equation on `u64`; afterwards it is
an ordinary fact about numbers, and the `u64` expression `(a / 0x1000u64) % 16u64` is the same
number as the spec's `(a / 4096) % 16` on `nat`. The same kind of assert bridges an offset:
`a & 0xff == a % 256`. Placeholders: `a: u64`.

| Experiment | Verifier |
|---|---|
| probe `assert((a >> 12u64) & 0xfu64 < 16);` | ✗ unknown |
| off R1 `assert((a >> 12u64) & 0xfu64 == (a / 0x1000u64) % 16u64) by (bit_vector);` | ✗ postcondition `k == (a / 4096) % 16` |

In the exercise there are six: four indices (shift by 39, 30, 21, 12, mask `0x1ff`) and two offsets
(`va & 0x1f_ffff` for a 2 MiB page, `va & 0xfff` for a 4 KiB page).

**R2 · a `bit_vector` bound on a masked field** changes the **context**, and with it the overflow
**goal**: `(e & 0xff_ff00) >> 8` keeps 16 bits, so it is below `2^16`, and `f * 256` fits in a
`u64`. The ordinary solver cannot see that bound (R1). Placeholders: `e: u64`, the frame
`f = (e & 0xff_ff00) >> 8`.

| Experiment | Verifier |
|---|---|
| probe `assert(f <= 0xffff_ffff);` | ✗ unknown |
| off R2 `assert(((e & 0xff_ff00u64) >> 8u64) < 0x1_0000u64) by (bit_vector);` | ✗ overflow `f * 256` · ✘ `f * 256 < 18446744073709551616` |

In the exercise the leaf's frame keeps bits 12..51, so it is below `2^40` and `frame * 4096` is below
`2^52`. A **table** frame needs no such assert: `wf` puts it inside `mem`, so `(f + 1) * 512 <= 2^49`.

### Reading memory

**R3 · `v[k as usize]` with `k: u64`** changes the **context** only when `k` is known to fit a
`usize`; then the value read is `v@[k]`. Otherwise `k as usize` is some unknown `usize`: Verus only
adds the note "recommendation not met: value may be out of range", and the failures appear later.
Verus allows a 32-bit `usize`, so "fits" means `k < 2^32`, or `k` below some `usize` value. A bound on
`v@.len()`, the length of the sequence (a `nat`), does not count. `assert(k < v.len());` compares
with the `Vec`'s own length, a `usize`, and does. Once `v.len()` has appeared, later casts of values
below it are exact too, so the exercise needs this assert only before its first read. Placeholders:
`v: &Vec<u64>`, `k: u64` with `requires k < v@.len()`.

| Experiment | Verifier |
|---|---|
| probe `assert(k < 0x1_0000_0000);` | ✗ unknown |
| off R3 `assert(k < v.len());` | ✗ postcondition `e == v@[k as int]` |

### The result

**R4 · `ensures match r { Some(p) => A, None => B }` with an early `return None;`** changes the
**goal list**: each return proves only the arm of the value it returns, and knows the branch it came
from. Without the early return, an invalid entry reaches `Some(…)`, whose arm then fails.
Placeholders: an entry `e: u64`, `valid(e)` = bit 0 set, `frame16(e)` = bits 8..23.

| Experiment | Verifier |
|---|---|
| off R4 `return None;` | ✗ postcondition `Some(f) => valid(e) && f == frame16(e),` · ✘ `valid(old(e))` |

**R5 · the AND over the levels** changes the **goal**'s value side: a parent entry with RW = 0 takes
write access away from everything below it (this is how a kernel makes a whole region read-only
with one bit). The leaf's bit alone is wrong whenever a parent's bit is 0. Placeholders: `top`,
`leaf: u64`, `writable(e)` = bit 1 set.

| Experiment | Verifier |
|---|---|
| off R5 `w = w && top & 2 != 0;` | ✗ postcondition `w == (writable(top) && writable(leaf))` · ✘ `writable(old(top))` |

NX is the opposite polarity: execute is allowed when NX is 0, so `x` is the AND of `e & NX == 0`.

### Worked combination

**W1 · R1 + R3 + R4 + R2 + R5:** a toy two-level lookup on 16-entry tables (`look`, `tables_ok` in
the guide). Per level: index by shift and mask (R1), read with an exact cast (R3), `None` on an
invalid entry (R4). At the leaf: bound the frame (R2), bridge the offset (R1), AND the bits (R5).
`tables_ok`'s quantified fact about the second table fires by itself: its trigger
`slot(mem@, root, i)` appears when the verifier unfolds `look` in the `ensures`, so the second
table's bound needs no step (the probe). `wf` in the exercise works the same way.

| Experiment | Verifier |
|---|---|
| off W1 `assert((a >> 12u64) & 0xfu64 == (a / 0x1000u64) % 16u64) by (bit_vector);` | ✗ overflow `let k = root * 16 + i;` · ✗ assertion `assert(k < mem.len());` · ✘ `clip(u64, root * 16) + i < 18446744073709551616` |
| off W1 `assert(k < mem.len());` | ✗ postcondition `None => look(mem@, root as nat, a as nat) is None,` · ✗ overflow `let l = mem[(f * 16 + j) as usize];` · ✘ `look(old(mem).view(), old(root), old(a)) is None` |
| probe `assert((f + 1) * 16 <= mem.len());` | ✓ known |
| off W1 `assert((a >> 8u64) & 0xfu64 == (a / 0x100u64) % 16u64) by (bit_vector);` | ✗ overflow `let l = mem[(f * 16 + j) as usize];` · ✗ precondition `let l = mem[(f * 16 + j) as usize];` · ✘ `clip(u64, f * 16) + j < 18446744073709551616` |
| off W1 `assert(((l & 0xff_ff00u64) >> 8u64) < 0x1_0000u64) by (bit_vector);` | ✗ overflow `Some((g * 256 + (a & 0xff), t & 2 != 0 && l & 2 != 0))` · ✘ `g * 256 < 18446744073709551616` |
| off W1 `assert(a & 0xffu64 == a % 0x100u64) by (bit_vector);` | ✗ overflow `Some((g * 256 + (a & 0xff), t & 2 != 0 && l & 2 != 0))` · ✗ postcondition `Some(p) => look(mem@, root as nat, a as nat) == Some((p.0 as nat, p.1)),` · ✘ `clip(u64, g * 256) + (a & 255) < 18446744073709551616` |

Without the first read's exact cast, the verifier knows nothing about `t`, so the `None` at an
invalid root entry fails, and the second table's frame `f` is unbounded. Without the offset bridge,
`a & 0xff` is unbounded too, so the sum may overflow as well as fail the postcondition.

The exercise is W1 with four levels, a PS branch at L2, and three permission bits.

## Traps

- **`>>` and `&` mean nothing outside `bit_vector`** (R1). Every index and offset needs its bridge;
  without one, the index sum `f * 512 + i` may overflow and the read may be out of bounds.
- **The first read needs `assert(k4 < mem.len());`** (R3). `wf` bounds `mem@.len()` by `2^49`, more
  than a 32-bit `usize` can hold, so the cast is not known to be exact until `mem.len()` appears.
  The failure shows up far from the cause: at the first `return None`, and as an overflow at L3.
- **The leaf's frame is not a table**, so `wf` says nothing about it: bound it with `bit_vector`
  (R2), at both leaves.
- **Don't forget the 2 MiB branch.** At L2, PS = 1 means the entry is the page: `pa = frame * 4096 +
  va % 2^21`, and the walk does not read L1. PS is read only at L2.
- **Permissions are ANDed over every level read** (R5), and execute is `NX == 0`, not `NX == 1`.
- **Literals in a `bit_vector` assert need a type suffix** (`0x1ffu64`), or the solver may read them
  at the wrong width.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| an index by shift and mask, as the spec's number | `assert((va >> 39u64) & 0x1ffu64 == (va / 0x80_0000_0000u64) % 512u64) by (bit_vector);` | R1 |
| an offset, as the spec's number | `assert(va & 0xfffu64 == va % 0x1000u64) by (bit_vector);` | R1 |
| a bound on a masked frame (overflow of `f * 4096`) | `assert(((e & 0x000F_FFFF_FFFF_F000u64) >> 12u64) < 0x100_0000_0000u64) by (bit_vector);` | R2 |
| an exact `Vec` read with a `u64` index | `assert(k < mem.len()); let e = mem[k as usize];` | R3 |
| return `None` on a non-present entry | `if e & 1 == 0 { return None; }` | R4 |
| the effective permission | `w = w && e & 2 != 0;` at every level (and `x = x && e & NX == 0`) | R5 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
