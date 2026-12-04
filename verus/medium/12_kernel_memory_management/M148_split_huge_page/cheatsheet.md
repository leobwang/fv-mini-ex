# M148 · Split a 2 MiB page: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** (or **Wn**) here is function **rn_…** (or
**wn_…**) there. Toggle its step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `assert`, `spec fn`, structs, `u32`/`u64`,
`Vec` and its view `v@`, `for` loops with invariants and `Vec::push` (M037), and
`assert(F) by (bit_vector) requires A;` (E114). **New here:** clearing a bit and OR-ing a number into
an aligned field, proved with one `bit_vector` assert per word; which spec fns a `bit_vector` fact
may name (a `nat` result yes, a struct no); the "every entry pushed so far" invariant with a
conjunction per entry; and the facts a `bit_vector` `requires` needs inside a loop.

**The paging model** (the frozen text at the top of the spec; every page-table problem of this
topic uses the same text, and M145's cheatsheet explains all of it). This exercise uses only the
entry decoders and `l1i`. It is the x86-64 subset '4KP+2MP': 4 levels of tables of 512 entries,
4 KiB pages, and 2 MiB pages at L2 only.

| Symbol | Meaning |
|---|---|
| `pte_present(e)` (P, bit 0), `pte_rw(e)` (RW, bit 1), `pte_us(e)` (US, bit 2), `pte_ps(e)` (PS, bit 7), `pte_nx(e)` (NX, bit 63) | the entry's present, writable, user-accessible, 2 MiB-page and no-execute bits, each `e & bit != 0` |
| `pte_frame(e)` | the frame (4 KiB physical page number) the entry names: address bits 12..51 shifted down by 12, as a `nat` |
| `Perm { w, u, x }`, `pte_perm(e)` | a permission (write, user, execute) and the one an entry grants: `w = RW`, `u = US`, `x = !NX` |
| `l1i(va)` | the L1 (page-table) index of a virtual address: `(va / 2^12) % 512` |
| `walk`, `wf`, `ent`, `l4i`..`l2i`, `Tr`, `and_perm` | the rest of the shared model, not used here. The last `ensures` copies `walk`'s two leaf formulas: a 2 MiB leaf `e2` gives `pa = pte_frame(e2) * 4096 + va % 2^21`, a 4 KiB leaf `e1` gives `pa = pte_frame(e1) * 4096 + va % 4096` |
| `pte_clean(e)` | new in this problem, the same text in later ones: no bit outside P, RW, US, PS, NX and the address field is set, `e & 0x7FF0_0000_0000_0F78 == 0` (bits 3..6, 8..11 and 52..62 are 0) |

Splitting a 2 MiB page (Linux `split_huge_pmd`): the L2 entry `h` maps 2 MiB starting at frame
`pte_frame(h)`, a multiple of 512. The new L1 table has 512 entries; entry `i` maps the 4 KiB page
`pte_frame(h) + i` with the same permission. Replacing `h` by a pointer to that table then changes
no translation. This exercise builds the table; whole-view preservation is H081's job.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M148` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| bitvector assertion not satisfied | the fact is false at the fixed width, or needs a fact the bit-vector solver cannot see | add the missing `requires`: what the word is (R1), an alignment or a bound (R2), a bit of the source word (R1) |
| requires not satisfied, on a line of a `bit_vector` assert's `requires` | that fact is not known at the assert; inside a loop, the function's `requires` are not | restate it in the loop invariant (R5) |
| unsupported for bit-vector: expression conversion Ctor(…), pointing at a spec fn that builds a struct | a struct-valued spec fn (`pte_perm`, `flags`) inside a `bit_vector` fact; the run stops before the results line | state the struct's fields as bool facts instead (R3) |
| invariant not satisfied at end of loop body, on the every-entry invariant | the entry just pushed is not known to be right | the `bit_vector` assert about it before the push (W1), or the length invariant (R4) |
| postcondition not satisfied, with a ✘ on a struct's field (`flags(e).v == flags(old(d)).v ✘`) | the struct equality's fields are not known | the field facts (R3) |
| possible arithmetic underflow/overflow | an exec `+` may leave its type's range | a bound in the invariant (R5) |

In the trees Verus writes a parameter `d` as `old(d)`, `v.len()` as `spec_vec_len(v)` and `v[k]` as
`v.view().index(k)`.

---

## Part 1 · `split_huge`

Statement: given a present 2 MiB entry `h` (P = 1, PS = 1, address bits 12..20 zero, clean), return
512 entries `t` where `t[i]` is present, has PS = 0, is clean, names frame `pte_frame(h) + i` and
grants `pte_perm(h)`. The last `ensures` says what that means for an address: the 4 KiB translation
through `t[l1i(va)]` equals the 2 MiB translation through `h`.

### One entry, in bits

**R1 · clearing one bit, `d & !0x10`, with a `bit_vector` assert whose `requires` names the new
word** changes the **context**. The ordinary solver knows nothing about `&` and `!`, so not even
"bit 4 of `e` is 0" is known (the probe). The bit-vector solver sees only the assert's own
`requires`: not the `let`, not the function's `requires`. So the `requires` says what `e` is, and
every fact about `d` the result depends on (here, that V is set, so V stays set). A spec fn whose
result is a `nat`, such as `fld` (or `pte_frame` in the exercise), may appear in the fact.
Placeholders: a 32-bit word `d`, `on(d, k)` = bit `k` set, `fld(d)` = the number in bits 8..23.

| Experiment | Verifier |
|---|---|
| probe `assert(!on(e, 4));` | ✗ unknown |
| off R1 `e == d & !0x10u32,` | ✗ assertion `assert(on(e, 0) && !on(e, 4) && fld(e) == fld(d)) by (bit_vector)` |
| off R1 `on(d, 0),` | ✗ assertion `assert(on(e, 0) && !on(e, 4) && fld(e) == fld(d)) by (bit_vector)` |

**R2 · OR-ing a number into an aligned field, `base | (j << 8)`,** adds `j` to the field's number
only when those bits of `base` are 0 (alignment, `base & 0xf00 == 0`) and `j` fits below them
(`j < 16`). Without the alignment, the OR mixes `j` with `base`'s own bits 8..11. Without the
bound, `j`'s higher bits land on `base`'s bits 12..23, or above the field, or shift out of the
word. Either way the fact is false at 32 bits. Both go into the assert's `requires`; they change its **goal** from false to provable.
Placeholders: `base`, `j: u32`.

| Experiment | Verifier |
|---|---|
| off R2 `base & 0xf00u32 == 0,` | ✗ assertion `assert(fld(e) == fld(base) + j) by (bit_vector)` |
| off R2 `j < 16u32,` | ✗ assertion `assert(fld(e) == fld(base) + j) by (bit_vector)` |

In the exercise the field is the address field, `i << 12` with `i < 512` lands in bits 12..20, and
`h & 0x1F_F000 == 0` is the alignment: a 2 MiB entry's frame is a multiple of 512.

**R3 · a struct-valued spec fn in a `bit_vector` fact** is rejected: Verus stops with
"unsupported for bit-vector: expression conversion Ctor(…)" at the spec fn's definition, and
verifies nothing. State the struct's fields instead, one bool fact each, in the `bit_vector` assert.
That changes the **context**: the ordinary solver unfolds the struct-valued fn and proves the struct
equality from the field facts by itself. Placeholders: `flags(d) = Flags { v: on(d, 0), g: on(d, 31) }`.

| Experiment | Verifier |
|---|---|
| probe `assert(flags(e) == flags(d));` | ✗ unknown |
| off R3 `assert(on(e, 0) == on(d, 0) && on(e, 31) == on(d, 31)) by (bit_vector) requires e == d & !0x10u32;` | ✗ postcondition `flags(e) == flags(d),` · ✘ `flags(e).v == flags(old(d)).v` |

In the exercise the struct is `pte_perm(e) = Perm { w: pte_rw(e), u: pte_us(e), x: !pte_nx(e) }`:
assert `pte_rw(e) == pte_rw(h)`, `pte_us(e) == pte_us(h)` and `pte_nx(e) == pte_nx(h)`.

### The table

**R4 · "every entry pushed so far is right" with several facts per entry** changes the **goal
list**: the invariant `forall|k: int| 0 <= k < i ==> P(w[k], k)` next to `w.len() == i` (M037's
pattern). `P` may be several facts joined with `&&`, and `#[trigger]` on one `w[k]` names the term
that fires the forall. A `u64` counter is `for i in 0..n` with `n: u64`; in spec code `7 + 3 * i` is
already an `int`. Placeholders: `w: Vec<u64>`, the rule `w[k] == 7 + 3 * k`.

| Experiment | Verifier |
|---|---|
| off R4 `forall\|k: int\| 0 <= k < i ==> #[trigger] w[k] >= 7 && w[k] == 7 + 3 * k,` | ✗ postcondition `forall\|k: int\| 0 <= k < n ==> #[trigger] w[k] >= 7 && w[k] == 7 + 3 * k,` · ✘ `w.view().index(k) == 7 + 3 * k` |
| probe `assert(w[i as int] == 7 + 3 * i);` | ✓ known |

**R5 · restating a `requires` in the invariant** changes the **context** inside the loop, where the
function's `requires` are not known (loop isolation). In the guide the fact feeds an overflow check.
In the exercise it feeds the `requires` of the `bit_vector` assert, which are goals at the assert:
without the restated facts about `h`, they fail with "requires not satisfied" (Verus may list
only two of them).
Placeholders: `b: u64` with `requires b <= 1000`.

| Experiment | Verifier |
|---|---|
| off R5 `b <= 1000,` | ✗ overflow `w.push(b + 1);` · ✘ `b + 1 < 18446744073709551616` |

### Worked combination

**W1 · R1 + R2 + R3 on one word:** derive `e` from `d` by clearing F and adding `j` to the number.
One `bit_vector` assert proves every fact the `ensures` needs: F clear, the number `fld(d) + j`, and
`flags`' two fields. Its `requires`: what `e` is (R1), `d`'s alignment and `j`'s bound (R2).

| Experiment | Verifier |
|---|---|
| off W1 `e == (d & !0x10u32) \| (j << 8u32),` | ✗ assertion `assert(!on(e, 4) && fld(e) == fld(d) + j && on(e, 0) == on(d, 0) && on(e, 31) == on(d, 31)) by (bit_vector)` |
| off W1 `d & 0xf00u32 == 0,` | ✗ assertion `assert(!on(e, 4) && fld(e) == fld(d) + j && on(e, 0) == on(d, 0) && on(e, 31) == on(d, 31)) by (bit_vector)` |
| off W1 `j < 16u32,` | ✗ assertion `assert(!on(e, 4) && fld(e) == fld(d) + j && on(e, 0) == on(d, 0) && on(e, 31) == on(d, 31)) by (bit_vector)` |

The exercise puts a W1-style assert inside an R4 loop, one per entry, before the push. What W1 does
not show: inside the loop the facts about `h` in the assert's `requires` must come from the
invariant (R5), and the fact has more parts (present, not PS, clean, three permission bits).

## Traps

- **The bit-vector solver sees only its own `requires`** (R1): not the `let e = …`, not the
  function's `requires`, not the loop invariant. Say what `e` is there, and every fact about `h`
  the entry's bits depend on: P (kept from `h`), clean, and the alignment.
- **Without the alignment premise, OR-ing `i << 12` corrupts the address** (R2): the OR mixes `i`
  with the frame's own bits 12..20. That is why a 2 MiB entry's address bits 12..20 are zero (on x86
  bit 12 is PAT there, which the subset excludes).
- **`pte_perm` cannot go inside `bit_vector`** (R3): it returns a struct. `pte_frame` can, although
  it returns a `nat`.
- **Inside the loop the `requires` are gone** (R5). A `bit_vector` `requires` that names `h` is then
  "requires not satisfied", even though the function's `requires` says it.
- **The counter goes into the entry, so make it a `u64`** (`for i in 0..512u64`). A `usize` counter
  needs a cast in `i << 12`, and its width is not fixed for the bit-vector solver.
- **Literal suffixes in a `bit_vector` assert** (`0x80u64`, `512u64`): here a `u64` variable on the
  other side (`h`, `e`, `i`) fixes each literal's width, so the assert verifies without them too. A
  literal needs one only where no typed variable fixes its width, such as inside an if-expression
  (`i < (if b { 512 } else { 511 })` is "type annotations needed"). Writing them everywhere is the
  topic's habit and is never wrong.
- **The translation `ensures` needs no step.** `l1i(va) * 4096 + va % 4096 == va % 2^21` is
  arithmetic by a literal, which the solver knows; it follows from the per-entry frames.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a bit cleared, as a fact | `assert(!on(e, 4)) by (bit_vector) requires e == d & !0x10u32;` | R1 |
| the bits of a derived word | `assert(F) by (bit_vector) requires e == <its definition>, <facts about the source word>;` | R1 |
| a number OR-ed into an aligned field | `requires base & 0xf00u32 == 0, j < 16u32` gives `fld(base \| (j << 8)) == fld(base) + j` | R2 |
| a struct-valued spec fn, from bits | assert each field (`pte_rw(e) == pte_rw(h) && …`) by `bit_vector`; the struct equality follows | R3 |
| a table built by push | `invariant t.len() == i, forall\|k: int\| 0 <= k < i ==> (P(#[trigger] t[k], k))` | R4 |
| a `requires` fact inside the loop | restate it in the invariant | R5 |
| a bit cleared and a number added, in one word | `(d & !0x10) \| (j << 8)`, then one `bit_vector` assert with what it is, the alignment and the bound | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
