# E114 · Build a page-table entry: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `let`, if-expressions, `u32`/`u64`,
`spec fn`, and E107's `assert(F) by (bit_vector) requires A;` (the bit-vector solver proves facts
about `&`, `|`, `>>` from `A` alone). **New here:** the topic's x86-64 page-table-entry layout
and its `pte_*` decoders, a bool turned into a flag word by an if-expression (and restated as one
for the bit-vector solver), and alignment and an upper bound as bit facts.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E114` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the end does not imply that clause | a `by (bit_vector)` assert that states it (W1) |
| assertion failed | a plain `assert` about `&`, `\|`, `>>` went to the ordinary solver, which does not know what they compute | add `by (bit_vector)` with the hypotheses it needs |
| bitvector assertion not satisfied | the bit-vector solver could not prove the fact from the assert's own `requires`: a hypothesis is missing, or the fact is false at that width | restate what each `let` word is (R1), and the alignment and bound (R2) |
| error[E0283]: type annotations needed, on `if b { 0x10 } else { 0 }` inside a bit-vector `requires` | the literals of an if-expression in spec code have no type to take | suffix them: `if b { 0x10u32 } else { 0u32 }` |

In the ✔/✘ tree `old(x)` is the parameter `x` as it was passed in.

---

## Part 1 · `make_pte`

Statement: an x86-64 page-table entry (PTE) is a `u64` word. The topic uses this subset of its
bits, bit 0 being the least significant:

| Bit(s) | Name | Meaning when 1 | Decoder |
|---|---|---|---|
| 0 | P | present: the entry maps something | `pte_present(e)` |
| 1 | RW | writable | `pte_rw(e)` |
| 2 | US | user mode may access the page | `pte_us(e)` |
| 7 | PS | a 2 MiB page (allowed only in a level-2 entry; 0 here) | `pte_ps(e)` |
| 63 | NX | no-execute: instruction fetches fault | `pte_nx(e)` |
| 12..51 | address | the physical address of the 4 KiB frame, in place | `pte_addr(e) == e & 0x000F_FFFF_FFFF_F000` |

Every other bit (3..11 and 52..62) is 0 in this topic's well-formed tables:
`e & 0x7FF0_0000_0000_0FF8 == 0`. Given `addr` with its low 12 bits 0 (4 KiB-aligned) and below
`2^52`, and the permissions `w` (writable), `u` (user) and `x` (executable), return the present
entry for `addr` with RW = `w`, US = `u`, NX = `!x`, PS = 0 and nothing else set. The seven
clauses pin down all 64 bits of `e`, so exactly one answer satisfies them. Later problems of the
topic reuse these decoders with the same names and masks.

### A bool as a flag bit

**R1 · `let f: u32 = if b { 0x10 } else { 0 };`** changes the **context** of the ordinary solver:
it knows `f` is `0x10` when `b` and `0` otherwise. It does not change what the bit-vector solver
sees, which is only the assert's own `requires`. The bit-vector solver does handle bools and
if-expressions, so restate `f` there as the same if-expression, with suffixed literals:
`f == if b { 0x10u32 } else { 0u32 }`. Placeholders: `b: bool`, `d = 1 | f`, a word with V (bit 0)
set and flag F (bit 4) equal to `b`.

| Experiment | Verifier |
|---|---|
| probe `assert(f == 0x10 \|\| f == 0);` | ✓ known |
| probe `assert(on(d, 4) == b);` | ✗ unknown |
| off R1 `f == if b { 0x10u32 } else { 0u32 },` | ✗ assertion `assert(on(d, 0) && on(d, 4) == b) by (bit_vector)` |

The second probe goes to the ordinary solver, which does not know what `|` and `>>` compute. The
step's failure is "bitvector assertion not satisfied": without the hypothesis, `f` is any `u32`.

An inverted flag, such as NX (set when the page is **not** executable), is the same if-expression
with the mask in the `else` branch: `if x { 0 } else { NX mask }`.

### Alignment and a bound are bit facts

**R2 · `a & 0xff == 0` and `a < 0x0100_0000` in a bit-vector `requires`** change the **goal**:
alignment says bits 0..7 of `a` are 0, the bound says bits 24..31 are 0. With both, `a | 1` keeps
`a` apart from the V bit and inside the field (bits 8..23), so `fld(d) == a` is provable. The
function's `requires` says both already, but the bit-vector solver does not see it: restate them.
Placeholders: `a: u32` with those `requires`, `d = a | 1`, `fld(d) == d & 0x00FF_FF00`.

| Experiment | Verifier |
|---|---|
| probe `assert(fld(d) == a);` | ✗ unknown |
| off R2 `a & 0xff == 0,` | ✗ assertion `assert(on(d, 0) && fld(d) == a) by (bit_vector)` |
| off R2 `a < 0x0100_0000,` | ✗ assertion `assert(on(d, 0) && fld(d) == a) by (bit_vector)` |

Without alignment, `a` may have bit 0 set already or bits in 1..7 that the field drops. Without the
bound, `a` may have bits above 23 that the field drops. Both errors are "bitvector assertion not
satisfied". In the exercise the alignment is 12 bits (`addr & 0xfff == 0`) and the bound is
`addr < 0x10_0000_0000_0000` (`2^52`), so `addr` fits the address field, bits 12..51.

### Worked combinations

**W1 · R1 + R2:** the whole descriptor `d = a | 1 | f | g`: V set, F equal to `b`, G (bit 31) set
exactly when `c` is false, the field holding `a`, and every other bit 0
(`d & 0x7F00_00EE == 0`). One bit-vector assert proves all five postconditions joined with `&&`.
It needs what `d`, `f` and `g` are (R1) and both facts about `a` (R2).

| Experiment | Verifier |
|---|---|
| off W1 `g == if c { 0u32 } else { 0x8000_0000u32 },` | ✗ assertion `assert(fld(d) == a && on(d, 0) && on(d, 4) == b && on(d, 31) == !c && d & 0x7F00_00EE == 0) by (bit_vector)` |
| off W1 `a < 0x0100_0000,` | ✗ assertion `assert(fld(d) == a && on(d, 0) && on(d, 4) == b && on(d, 31) == !c && d & 0x7F00_00EE == 0) by (bit_vector)` |

Without the bound, a high bit of `a` could land in bits 24..30, so the "every other bit 0" clause
is false as well as the field clause. The exercise is W1 on a `u64` with the PTE layout: three flag
words (RW, US, and the inverted NX) instead of two.

## Traps

- **The bit-vector solver sees only the assert's own `requires`** (R1, R2). Restate
  `e == addr | 1 | …`, each flag word, `addr & 0xfff == 0` and `addr < 0x10_0000_0000_0000`
  there, even though the `let`s and the function's `requires` already say them.
- **NX is inverted.** `pte_nx(e) == !x`: the NX bit is set when the page is *not* executable, so
  the flag word is `0` when `x` and the bit-63 mask otherwise.
- **Literals in an if-expression inside a bit-vector `requires` need a suffix**:
  `rw == if w { 2u64 } else { 0u64 }`. Without it: "type annotations needed".
- **The bound is needed for the "no other bit" clause too**, not only for `pte_addr(e) == addr`:
  a bit of `addr` at 52..62 would be a stray bit of `e`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a bool as one bit | `let rw: u64 = if w { 2 } else { 0 };` | R1 |
| an inverted flag | `let nx: u64 = if x { 0 } else { 0x8000_0000_0000_0000 };` | R1 |
| tell the bit-vector solver a flag word | `requires rw == if w { 2u64 } else { 0u64 }` | R1 |
| tell it an address is aligned and fits | `requires addr & 0xfff == 0, addr < 0x10_0000_0000_0000` | R2 |
| read a PTE field | `pte_addr(e)`, `pte_rw(e)`, … (the topic's decoders) | Part 1 |
| all postconditions in one go | `assert(A && B && …) by (bit_vector) requires …;` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
