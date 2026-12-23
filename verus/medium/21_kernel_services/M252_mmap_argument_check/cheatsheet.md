# M252 · mmap argument validation: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `if` with an early `return`, `u32`/`u64`,
`spec fn`, `Option` and `Result`, enums, `ensures match r { … }` (E143 R2), M250's overflow-safe range
check (`n > T || src > T - n`), and a bit-vector assert with `requires` (E144). **New here:** a
precedence spec fn that returns the first error as an `Option<Errno>`, exec tests in the same
order, bit operations on named constants, a bit-vector assert that links a mask to `/` and `*`
arithmetic, and the overflow guard for a round-up.

**The model** (frozen in the spec):

| Name | Meaning |
|---|---|
| `TASK_SIZE` | `0x7fff_ffff_f000`, the top of user space on x86-64 (`TASK_SIZE_MAX` = 2^47 − 4096) |
| `Errno` | the topic's error enum, Linux names with their numbers; here `EINVAL` (22, invalid argument) and `ENOMEM` (12, no memory) |
| `PROT_READ`, `PROT_WRITE`, `PROT_EXEC` | the access bits of `prot`: 1, 2, 4. Any other bit of `prot` is an error |
| `MAP_TYPE` | `0xf`: the low 4 bits of `flags` hold the map type |
| `MAP_SHARED`, `MAP_PRIVATE` | the two map types the model accepts, 1 and 2 (Linux also accepts `MAP_SHARED_VALIDATE` = 3) |
| `MAP_FIXED` | `0x10`: map exactly at `addr`, which must then be page-aligned and leave the whole range below `TASK_SIZE`. Without it `addr` is only a hint |
| `page_align(len)` | `len` rounded up to a multiple of 4096 (a page), over `int`: `((len + 4095) / 4096) * 4096` |
| `mmap_errno(addr, len, prot, flags)` | the first error in the frozen order, or `None` |
| result `Ok((a, alen))` | `a == addr`, `alen == page_align(len)`, and `alen & 4095 == 0`: whole pages in the mask form kernel code tests (`offset_in_page(alen) == 0`) |

Linux computes the round-up as `PAGE_ALIGN(len)`, `(len + 4095) & ~4095`, and returns `ENOMEM`
when it wraps to 0. The model rules out the wrap with a test first. The result is stated in two
forms, `/` and `*` arithmetic (`page_align`) and a mask (`alen & 4095 == 0`), and the ordinary
solver cannot get from one to the other. Whichever way exec code computes `alen`, one bit-vector
assert links the two (R3).

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M252` checks that.
To try a step of the exercise, edit a copy of `problem.rs` and run `tools/check-file <copy>`
(it prints every error in full; plain `./check` prints the last 25 lines and only the message and
location of each earlier error).

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied, on the whole `match r { … }`, `at this exit` at a `return Err(…)` | that return's error is not the first one `mmap_errno` gives: an earlier test is missing, in the wrong order, or written differently | test in the spec's order, with the spec's text (R1, R2) |
| the same, at `Ok(…)` or at the end of the function body | the verifier cannot show that no test fires, or that the result values are right | a missing test, or the bit-vector bridge for `alen` (R3) |
| `note: function body check: not all errors may have been reported` | Verus stopped after its first errors in this function; more exits may fail | fix the errors shown and rerun |
| tree `… .0 =~= e ✘` with `e is EINVAL ✘` (or another variant) | the payload of `Some(…)`: the spec's first error is another variant than the one returned | move the test that returns it later (R1) |
| bitvector assertion not satisfied | the bit-vector solver could not prove the fact from the assert's own `requires`; nothing else is visible to it | add `requires r == <exec expression>` (R3) |
| possible arithmetic underflow/overflow (tree `len + 4095 < 18446744073709551616 ✘`) | an exec `+` may pass `u64::MAX` | test the bound first (R4), or compare without adding (M250) |
| assertion failed | the asserted fact is not known there | the step that would supply it |
| error[E0599]: no method named `spec_bitand` found for struct `vstd::prelude::int` | `&` applied to an `int`: in spec code `len + 4095` is an `int` | name the exec sum (`let up = len + 4095;`) and mask `up` (R3) |

In the trees Verus writes a named constant as `TASK_SIZE()`, every parameter as `old(…)`, and
`GIFT | EXPRESS | COLD` as `GIFT() | EXPRESS() | COLD()`. (A `|` at the start of a line only draws
the tree.)

---

## Part 1 · `mmap_check`

Statement: return `Err(e)` where `e` is the first error `mmap_errno` gives, and otherwise
`Ok((addr, alen))` with `alen == page_align(len)` and `alen & 4095 == 0`; under `MAP_FIXED` the
range `[addr, addr + alen)` then lies below `TASK_SIZE`. All four arguments are arbitrary values
from user space: there is no `requires`.

### The first error

**R1 · a precedence spec fn `f(..) -> Option<E>`**, with `ensures match r { Err(e) => f(..) ==
Some(e), Ok(..) => f(..) is None && … }`, changes the **goal list**: each `return Err(e)` must show
that `e` is the **first** error, so every earlier test of `f` must already have passed on that path.
Exec code tests in the spec's order, one early return per branch. When two tests can hold at once,
their order matters. Placeholders: an order of `n` items with option bits `opts`; `refusal` gives
`Invalid` for a bad option bit and then `NoRoom` for `n > 1000`.

| Experiment | Verifier |
|---|---|
| probe `if n > 1000 { return Err(Refuse::NoRoom); }` | ✗ postcondition `Err(e) => refusal(n, opts) == Some(e),` · ✘ `e is Invalid` |
| off R1 `if opts & !(GIFT \| EXPRESS \| COLD) != 0 { return Err(Refuse::Invalid); }` | ✗ postcondition `Ok(m) => refusal(n, opts) is None && m == n,` · ✘ `refusal(old(n), old(opts)) is None` |

The probe puts the second test first: with bad options and `n > 1000` it returns `NoRoom`, while
the first refusal is `Invalid`. Without the step the postcondition fails at two exits: the
`NoRoom` return and `Ok(n)`.

### Bit operations on named constants

**R2 · `&`, `|` and `!` on machine integers** are unknown functions to the ordinary solver, even on
named constants whose values it knows: it does not know `GIFT | EXPRESS | COLD == 7`. So the same
text in exec code as in the spec matches term for term, and an equal but different form (`o <= 7`,
`o & !7`) does not. A bit-vector assert proves the link, and it does know the constants' values.
Placeholders: `o: u32`, option bits `GIFT` 1, `EXPRESS` 2, `COLD` 4.

| Experiment | Verifier |
|---|---|
| probe `assert(GIFT \| EXPRESS \| COLD == 7);` | ✗ unknown |
| probe `assert(GIFT \| EXPRESS \| COLD == 7) by (bit_vector);` | ✓ known |
| off R2 `assert((o & !(GIFT \| EXPRESS \| COLD) == 0) <==> o <= 7) by (bit_vector);` | ✗ postcondition `b == (o & !(GIFT \| EXPRESS \| COLD) == 0),` · ✘ `b` |

In the exercise, copying the spec's `prot` and map-type tests needs no step. The alignment test is
the same story: `addr & 4095 != 0` (Linux's `offset_in_page`) is a different term from the spec's
`addr % 4096 != 0`.

### The mask round-up

**R3 · `assert(r == up / 16 * 16 && r & 15 == 0) by (bit_vector) requires r == up & !15u32;`**
changes the **context**: after it, the mask result `r` is known in both forms: in `/` and `*`
terms, which the ordinary solver reasons about (`shelf_round` and `page_align` are written that
way), and as the mask test `r & 15 == 0` (whole shelves). The ordinary solver cannot get from one
form to the other. The bit-vector solver sees only the assert's own `requires`, so the `requires`
says what `r` is. Spec code computes `n + 15` in `int`, where `&` does not exist: name the exec sum
(`let up = n + 15;`) and mask that. Placeholders: `n: u32` with `n <= 0xFFFF_FFF0`, shelves of 16
slots, `shelf_round(n) = ((n + 15) / 16) * 16`, and the result stated as `r == shelf_round(n)` and
`r & 15 == 0`.

| Experiment | Verifier |
|---|---|
| probe `assert(r == up / 16 * 16);` | ✗ unknown |
| probe `assert(r & 15 == 0);` | ✗ unknown |
| probe `assert(r == up / 16 * 16 && r & 15 == 0) by (bit_vector);` | ✗ unknown |
| off R3 `assert(r == up / 16 * 16 && r & 15 == 0) by (bit_vector) requires r == up & !15u32;` | ✗ postcondition `r == shelf_round(n),` · ✗ postcondition `r & 15 == 0,` · ✘ `r == shelf_round(old(n))` · ✘ `r & 15 == 0` |

The third probe fails with "bitvector assertion not satisfied": without the `requires` it is a
claim about an arbitrary `r`. The bridge is needed in the other direction too: computed as
`up / 16 * 16`, `r == shelf_round(n)` holds with no step, but `r & 15 == 0` then needs
`assert(r & 15 == 0) by (bit_vector) requires r == up / 16 * 16;`. In the exercise, `alen` computed
as `up / 4096 * 4096` or `up - up % 4096` with no assert fails the postcondition at
`Ok((addr, alen))`, on `alen & 4095 == 0`.

### The overflow guard

**R4 · a round-up overflow guard** changes the **goal list**: exec `n + 15` on `u32` adds the goal
`n + 15 < 2^32`. `0xFFFF_FFF0` is the largest multiple of 16 in `u32`, so `shelf_round(n)` fits
exactly when `n <= 0xFFFF_FFF0`. Testing `n` against that literal makes `n + 15` safe and also
decides the spec's `int` test `shelf_round(n) > u32::MAX`: the verifier handles division by a
literal by itself, so no step links the two tests. In the exercise the literal is the largest
multiple of 4096 in `u64`, `0xFFFF_FFFF_FFFF_F000`. Placeholders: `n: u32`, the result
`Some(number of shelves)`.

| Experiment | Verifier |
|---|---|
| probe `if n > 0xFFFF_FFEF { return None; }` | ✗ postcondition `r is None <==> shelf_round(n) > u32::MAX,` · ✘ `shelf_round(old(n)) > 4294967295` |
| off R4 `if n > 0xFFFF_FFF0 { return None; }` | ✗ overflow `Some((n + 15) / 16)` · ✘ `n + 15 < 4294967296` |

The probe is a guard one too strict: `n = 0xFFFF_FFF0` rounds to itself, which fits, but the probe
returns `None`.

### Worked combination

**W1 · R1 + R2 + R4 + R3 + M250's range check:** reserve `shelf_round(n)` slots from slot `start`
in a warehouse of `CAP` = 50,000 slots. `reserve_refusal` gives `Invalid` for a bad option bit,
then `NoRoom` when `shelf_round(n)` does not fit in `u32`, then `NoRoom` when
`start + shelf_round(n) > CAP`. Tests in the spec's order with the spec's text, the guard, the
mask and its bridge, then the range check without computing `start + m`.

| Experiment | Verifier |
|---|---|
| off W1 `if n > 0xFFFF_FFF0 { return Err(Refuse::NoRoom); }` | ✗ overflow `let up = n + 15;` · ✘ `n + 15 < 4294967296` |
| off W1 `assert(m == up / 16 * 16 && m & 15 == 0) by (bit_vector) requires m == up & !15u32;` | ✗ postcondition `Ok(m) => reserve_refusal(start, n, opts) is None && m == shelf_round(n) && m & 15 == 0,` · ✘ `m == shelf_round(old(n))` · ✘ `m & 15 == 0` |
| probe `if start + m > CAP { return Err(Refuse::NoRoom); }` | ✗ overflow `if start + m > CAP { return Err(Refuse::NoRoom); }` · ✘ `start + m < 4294967296` |
| off W1 `if m > CAP \|\| start > CAP - m { return Err(Refuse::NoRoom); }` | ✗ postcondition `Ok(m) => reserve_refusal(start, n, opts) is None && m == shelf_round(n) && m & 15 == 0,` · ✘ `reserve_refusal(old(start), old(n), old(opts)) is None` |

Without the bridge the postcondition fails at two exits: `Ok(m)` and the range check's `NoRoom`
return, which also needs `m == shelf_round(n)` to show that `start + shelf_round(n) > CAP`.

The exercise is W1 with three more tests (`len == 0`, the map type, the `MAP_FIXED` alignment), the
range check only under `MAP_FIXED`, `u64` for `u32`, pages of 4096 for shelves of 16, and the pair
`(addr, alen)` as the result.

## Traps

- **Order is part of the spec** (R1). A test that returns `ENOMEM` before the map-type test fails
  whenever both apply: the first error is `EINVAL`.
- **`!7` is not `!(PROT_READ | PROT_WRITE | PROT_EXEC)` to the ordinary solver** (R2). Copy the
  spec's text, or bridge the two forms with a bit-vector assert. The same goes for `addr & 4095`
  versus `addr % 4096`.
- **The mask needs its bridge** (R3). Without the bit-vector assert, `alen == page_align(len)` is
  unknown, and so is the `MAP_FIXED` range test, which is stated over `page_align(len)`. An assert
  with only the `/` and `*` half leaves `alen & 4095 == 0` unknown.
- **Dividing instead of masking does not skip the bridge.** `alen = up / 4096 * 4096` gives
  `alen == page_align(len)` for free, but then `alen & 4095 == 0` needs the bit-vector assert.
- **`(len + 4095) & !4095u64` in a `requires` does not type-check**: `len + 4095` is an `int` in spec
  code. Mask a named exec value: `let up = len + 4095;`.
- **`len + 4095` overflows for the last 4095 values of `u64`** (R4). Return `ENOMEM` for
  `len > 0xFFFF_FFFF_FFFF_F000` first. One less (`0xFFFF_FFFF_FFFF_EFFF`) is too strict: the
  postcondition fails at that return.
- **`addr + alen` in exec code can wrap.** Test `alen > TASK_SIZE || addr > TASK_SIZE - alen`, as in
  M250.
- **Without `MAP_FIXED`, `addr` is not checked at all.** Its alignment and range tests sit under
  `flags & MAP_FIXED != 0`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| return the first error of a precedence spec fn | one `if test { return Err(e); }` per branch, in the spec's order | R1 |
| a bit test the spec states with named constants | copy the spec's text: `x & !(A \| B \| C) != 0` | R2 |
| relate two forms of a bit test | `assert((o & !(A \| B \| C) == 0) <==> o <= 7) by (bit_vector);` | R2 |
| a mask round-up in both forms | `let up = n + K - 1; let r = up & !(K - 1);` then `assert(r == up / K * K && r & (K - 1) == 0) by (bit_vector) requires r == up & !(K - 1);` (K a power of 2) | R3 |
| a round-up that cannot overflow | first return when `n >` the largest multiple of `K` in the type | R4 |
| `lo + len <= LIMIT` without overflow | `if len > LIMIT \|\| lo > LIMIT - len { return …; }` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
