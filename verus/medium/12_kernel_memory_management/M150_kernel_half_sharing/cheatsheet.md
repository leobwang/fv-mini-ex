# M150 · Share the kernel half: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** (or **Wn**) here is function **rn_…** (or
**wn_…**) there. Toggle its step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `for` loops with invariants and loop
isolation (M037), `u64`, `Vec` and its view `v@`, `v.set(i, x)`, `spec fn`, `proof fn`,
`assert forall … implies … by { }`, `&mut` parameters with `old(v)`/`final(v)`, ghost parameters
`Ghost(lvl): Ghost<…>` (E040), and `assert(F) by (bit_vector);` (E029). The paging model and its
`walk` are M145's. **New here:** a loop that writes one block of a `Vec` and keeps two invariants
(the part written so far, over the word index; the untouched rest), restating values computed
before the loop, a `bit_vector` fact about a constant, and the frame argument: an `assert forall`
that mentions the old memory's trigger term so that a quantified fact about it (here `wf`) fires
for the new memory.

**The paging model** (the frozen text at the top of the spec; every page-table problem of this
topic uses the same text). It is the x86-64 subset '4KP+2MP': 4 levels of tables of 512 entries,
4 KiB pages, and 2 MiB pages at L2 only. Excluded: 1 GiB pages, 5-level paging, caching and
accessed/dirty bits (and PAT), protection keys.

| Symbol | Meaning |
|---|---|
| `mem: Seq<u64>` | physical memory as 8-byte words; frame `f` (a 4 KiB physical page) is the 512 words `f*512 .. f*512+511` |
| `ent(mem, f, i)` | entry `i` of the table in frame `f`: `mem[f*512 + i]` |
| `pte_present(e)` (P, bit 0), `pte_rw(e)` (RW, bit 1), `pte_us(e)` (US, bit 2), `pte_ps(e)` (PS, bit 7), `pte_nx(e)` (NX, bit 63) | the entry's present, writable, user-accessible, 2 MiB-page and no-execute bits |
| `pte_frame(e)` | the frame the entry names: its address field, bits 12..51, shifted down by 12 |
| `l4i(va)`, `l3i(va)`, `l2i(va)`, `l1i(va)` | the table indices of a virtual address: `(va / 2^39) % 512`, `(va / 2^30) % 512`, `(va / 2^21) % 512`, `(va / 2^12) % 512` (L4 = PML4, L3 = PDPT, L2 = PD, L1 = PT) |
| `Perm { w, u, x }`, `Tr { pa, perm }` | a permission (write, user, execute) and a translation (physical address, permission) |
| `walk(mem, cr3, va)` | the MMU's walk from the L4 table in frame `cr3`: read L4, L3, L2, and L1 unless the L2 entry is a 2 MiB page; `None` at the first non-present entry; `perm` is the AND over every entry read |
| `lvl: Map<nat, nat>` | ghost: each page-table frame and its level (1..4). `lvl.contains_key(f)`: `f` is a page table |
| `wf(mem, cr3, lvl)` | `mem.len() <= 2^49`; `cr3` is a level-4 table; every table lies inside `mem`; every present entry of a level-`l` table (`l >= 2`) that is not a 2 MiB leaf names a level-`l-1` table; every 2 MiB leaf has address bits 12..20 zero. Its facts about entries are `forall`s triggered by `ent(mem, f, i)` |

New in this problem:

| Symbol | Meaning |
|---|---|
| `kpml4` | the frame of the kernel's L4 table (Linux's `swapper_pg_dir` = `init_mm.pgd`, "kernel PML4") |
| PGD | "page global directory", Linux's name for the top-level table: the L4 table (PML4) here |
| `n` | a free frame inside `mem` that is not a page table (`!lvl.contains_key(n)`); it becomes the new process's L4 table |
| user half, kernel half | x86-64 splits the 2^64 addresses: the user half `va < 2^47` (L4 entries 0..255) and the kernel half `0xFFFF_8000_0000_0000 <= va < 2^64` (L4 entries 256..511). Addresses in between are not canonical and fault on x86, but the model does not encode that: `walk` reads L4 entry `l4i(va)` for any `va` (for `va = 2^47` that is entry 256, so `walk(final(mem)@, n, 2^47)` can be `Some`), and the spec says nothing about those addresses |
| `lvl.insert(n as nat, 4)` | `lvl` with `n` added as a level-4 table: `contains_key(f)` is `f == n` or `lvl.contains_key(f)`, and its value at `f != n` is `lvl[f]` (both known without a step) |

The exercise is a simplified `pgd_alloc`. Linux allocates a zeroed PGD and, in `pgd_ctor`, copies
the kernel entries from `swapper_pg_dir` with `clone_pgd_range(pgd + KERNEL_PGD_BOUNDARY, …)`,
where `KERNEL_PGD_BOUNDARY = pgd_index(PAGE_OFFSET)`: slot 273 at the default 4-level
`PAGE_OFFSET = 0xffff888000000000`, so slots 256..272 (guard hole, LDT remap) are not cloned. The
exercise copies all of 256..511. Every process then reaches the same kernel L3 tables,
so those tables have several parents. That is real x86 sharing, and the reason this problem does
not use the topic's `tree` predicate.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M150` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| precondition not satisfied, on `mem.set(…)` or a read `mem[…]` | the index is not known to be below the length: the loop forgot the length or a bound | the length invariant (R2); the bound restated (R3) |
| possible arithmetic underflow/overflow on `base + i` (tree: `base + i < 18446744073709551616 ✘`) | inside the loop, `base` is just some `u64` | restate `base == n * 512` (R3) |
| invariant not satisfied at end of loop body, on the written-part invariant | the word the body read (the kernel's word) is not known to be the original one | the untouched-part invariant (R2) |
| assertion failed, on the R5 `assert forall` | a case of it is not known: usually the loop's invariants are too weak to describe the new memory | the R1 and R2 invariants |
| postcondition not satisfied, on `wf(final(mem)@, n as nat, …)` or `wf(final(mem)@, kpml4 as nat, …)` (tree: `…contains(pte_frame(ent(…))) ✘`) | `wf`'s quantified facts did not fire for the new memory, or a zero entry is not known to be non-present (both `wf` clauses are about `lvl.insert(n as nat, 4)`, so both cover `n`'s zero entries) | the frame argument (R5); the bit fact (R4) |
| function body check: Resource limit (rlimit) exceeded | the solver ran out of steps, here a sign that it is searching without a fact it needs, not that the proof needs more time. In this exercise it shows up alone without the written-part invariant or without the R5 case for the new table, and beside a named error without the untouched part, without the R5 `assert forall`, or without `kbase == kpml4 * 512` | fix the named errors first, then add the missing fact; do not raise the limit |
| bitvector assertion not satisfied | the formula is false at 64 bits, or needs a fact the bit-vector solver cannot see | check the constants; add `requires` (E114) |

In the trees Verus writes `final(v)` as `mut_ref_future(old(v))`, `old(v)` as
`mut_ref_current(old(v))`, `v@` as `v.view()`, and `s[k]` as `s.index(k)`.

---

## Part 1 · `new_address_space`

Statement: write the 512 words of frame `n` and nothing else, entries 0..255 zero and entries
256..511 copies of `kpml4`'s. The ensures say so word by word, then state what that means:
`wf` holds for both L4 tables once `n` is in `lvl` as a level-4 table, the user half of the new
space maps nothing, its kernel half translates exactly as the kernel's does, and no walk from
`kpml4` changed.

### Writing a block

**R1 · the written part, over the word index** changes the **goal list**: a loop that writes the
words `b, b+1, …` with `v.set` keeps `forall|k: int| b <= k < b + i ==> v@[k] == F(k)`. Each pass
must keep it, and at `i = 16` (512 in the exercise) it gives the ensures. State it over the word
index `k`, not through `slot`/`ent`: its trigger is then `v@[k]`, a plain index, and every later
mention of a word in the block fires it. In the exercise `F(k)` is an `if`: 0 in the first half,
the kernel's original word `m0[kbase + (k - base)]` in the second. Placeholders: `v: &mut Vec<u64>`,
the block's first word `b`.

| Experiment | Verifier |
|---|---|
| off R1 `forall\|k: int\| b <= k < b + i ==> v@[k] == 7,` | ✗ postcondition `forall\|k: int\| b <= k < b + 16 ==> final(v)@[k] == 7` · ✘ `(mut_ref_future(old(v))).view().index(k) == 7` |

**R2 · the untouched rest, and the length** change the **goal list** the same way:
`forall|k: int| 0 <= k < old(v).len() && !(b <= k < b + i) ==> v@[k] == old(v)@[k]` says every
word the loop has not written still has its value at the start. That includes the words of the
block not yet reached, so a word read in the body is the original one (the probe): this is what
makes the exercise's copy read the kernel's original entry. The length is part of it: `set` keeps
it, but inside the loop only the invariant says so, and `set` needs it. Placeholders as in R1.

| Experiment | Verifier |
|---|---|
| off R2 `v.len() == old(v).len(),` | ✗ precondition `v.set((b + i) as usize, 7);` · ✗ postcondition `final(v).len() == old(v).len()` |
| off R2 `forall\|k: int\| 0 <= k < old(v).len() && !(b <= k < b + i) ==> v@[k] == old(v)@[k],` | ✗ postcondition `forall\|k: int\| 0 <= k < old(v).len() && !(b <= k < b + 16) ==> final(v)@[k] == old(v)@[k]` · ✘ `(mut_ref_future(old(v))).view().index(k) == (mut_ref_current(old(v))).view().index(k)` |
| probe `assert(v@[(b + i) as int] == old(v)@[(b + i) as int]);` | ✓ known |

**R3 · a value computed before the loop** is forgotten inside it, like the `requires` (loop
isolation, M037). `let b = t * 16;` before the loop leaves the body knowing only that `b` is some
`u64`. Restating `b == t * 16` in the invariant changes the **context** of the body: `b + i` is in
range, so neither the `+` nor the `set` fails. The exercise restates both bases and both frames'
ranges, `(n + 1) * 512 <= m0.len()` and `(kpml4 + 1) * 512 <= m0.len()`. Placeholders: frame `t`.

| Experiment | Verifier |
|---|---|
| off R3 `b == t * 16,` | ✗ overflow `v.set((b + i) as usize, 0);` · ✗ precondition `v.set((b + i) as usize, 0);` · ✘ `b + i < 18446744073709551616` |

### Facts about the new memory

**R4 · `assert(0u64 & 0x1u64 == 0u64) by (bit_vector);`** changes the **context**. `&` means nothing
to the ordinary solver, even between constants, so it does not know that the word 0 is not
valid (the probe). After the assert it does, and a lookup that reads a zero entry is `None`. In the
exercise the same assert makes `pte_present(0u64)` false: that gives the user-half `None` clause
and the zero entries' part of `wf`. Placeholders: `valid(e)` = bit 0 set, `look` = the toy lookup.

| Experiment | Verifier |
|---|---|
| probe `assert(!valid(0u64));` | ✗ unknown |
| off R4 `assert(0u64 & 0x1u64 == 0u64) by (bit_vector);` | ✗ postcondition `look(mem, root, a) is None` |

**R5 · the frame argument** changes the **context**. `m1` is `m0` with only frame `t`'s words
changed, and `t` is not a table. `linked(m0, tabs)` is a `forall` triggered by `slot(m0, f, i)`. The
goal `linked(m1, tabs)` mentions only `slot(m1, f, i)`, which unfolds to a word of `m1`, so nothing
ever mentions `slot(m0, f, i)` and the old fact never fires. The step

`assert forall|f: nat, i: nat| tabs.contains(f) && i < 16 implies #[trigger] slot(m1, f, i) == slot(m0, f, i) by {}`

proves, per table, that the entry did not change (the words differ from frame `t`'s, so the
untouched-words `requires` covers them). Its right side mentions `slot(m0, f, i)`, so the old fact
fires there, and the new one follows. Placeholders: `linked(mem, tabs)`: every table in the set
`tabs` lies inside `mem`, and every valid entry of one names a table in `tabs`.

| Experiment | Verifier |
|---|---|
| off R5 `assert forall\|f: nat, i: nat\| tabs.contains(f) && i < 16 implies #[trigger] slot(m1, f, i) == slot(m0, f, i) by {}` | ✗ postcondition `linked(m1, tabs)` · ✘ `old(tabs).to_iset().contains(frame16(slot(old(m1), f, i)))` |

In the exercise the set of tables grows: `wf` is about `lvl.insert(n as nat, 4)`, and `n` is a
table now. So the `assert forall` ranges over that map's keys and says what `ent(mem@, f, i)` is in
every case: for `f == n`, 0 or the kernel's entry; for `f != n`, the old entry. Without the `n`
case `wf`'s facts have nothing to fire on for the new table, and the verifier runs out of
resources.

### Worked combination

**W1 · R3 + R1 + R2 + R4:** a fresh toy table that maps nothing. Zero the 16 words of frame `t`
in a loop with the restated base (R3), the written part (R1) and the untouched rest (R2); then the
bit fact (R4) gives `look(…, t, a) is None` for every `a`.

| Experiment | Verifier |
|---|---|
| off W1 `b == t * 16,` | ✗ overflow `mem.set((b + i) as usize, 0);` · ✗ precondition `mem.set((b + i) as usize, 0);` · ✘ `b + i < 18446744073709551616` |
| off W1 `forall\|k: int\| b <= k < b + i ==> mem@[k] == 0,` | ✗ postcondition `forall\|a: nat\| look(final(mem)@, t as nat, a) is None` · ✘ `look((mut_ref_future(old(mem))).view(), old(t), a) is None` |
| off W1 `forall\|k: int\| 0 <= k < old(mem).len() && !(b <= k < b + i) ==> mem@[k] == old(mem)@[k],` | ✗ postcondition `forall\|k: int\| 0 <= k < old(mem).len() && !(t * 16 <= k < t * 16 + 16) ==> final(mem)@[k] == old(mem)@[k]` · ✘ `(mut_ref_future(old(mem))).view().index(k) == (mut_ref_current(old(mem))).view().index(k)` |
| off W1 `assert(0u64 & 0x1u64 == 0u64) by (bit_vector);` | ✗ postcondition `forall\|a: nat\| look(final(mem)@, t as nat, a) is None` · ✘ `look((mut_ref_future(old(mem))).view(), old(t), a) is None` |

The exercise is W1, with a snapshot `let ghost m0 = mem@;` where W1 writes `old(mem)`, plus two
things W1 does not show: the copy half (a read of the kernel's word, which R2 makes the
original, and an `if` in the R1 invariant), and the frame argument (R5) widened to the new
table. The three walk clauses then need no step: for `va >= 0xFFFF_8000_0000_0000`,
`l4i(va) >= 256` is known by itself, and the walks from `kpml4` read only frames of `lvl`, which
the loop did not touch. So nothing in the exercise reasons about walks or `l4i`; once the
word-level ensures and both `wf`s hold, the verifier closes the walk clauses itself.

## Traps

- **State the written-part invariant over the word index.** An invariant written through
  `ent(mem@, n as nat, j)` is triggered by `ent`, and after a `set` nothing mentions the old
  memory's `ent`: it is "not satisfied at end of loop body" although true. `mem@[k]` with
  `base <= k < base + i` has no such problem (R1).
- **Read before you write, and say where the value comes from.** The copy's value is the
  kernel's word in `m0` (`let ghost m0 = mem@;` before the loop), not in `mem@`; R2's untouched
  invariant is what makes the read word equal it.
- **Exact `u64 as usize` casts** (M145's R3). An index `k as usize` keeps its value only when `k` is
  known to fit a `usize`, and `wf` bounds `mem@.len()` (a `nat`, up to `2^49`), which a 32-bit
  `usize` cannot hold. Here the length invariant `mem@.len() == m0.len()` and `set`'s own
  `index < mem.len()` bring in the `Vec`'s length, so no extra assert is needed; in a function that
  only reads `mem`, write `assert(k < mem.len());` before the first read.
- **`&` on constants needs `bit_vector` too** (R4): `pte_present(0u64)` is not known to be false
  until the assert.
- **The frame argument ranges over the NEW level map** `lvl.insert(n as nat, 4)` (R5). `wf` of
  both tables is about that map, and the new table `n` is in it.
- **"Resource limit (rlimit) exceeded" here means a missing fact,** not a slow proof. If it comes
  alone, check the written-part invariant and the `f == n` case first; if it comes beside other
  errors, fix those first.
- **Literals in a `bit_vector` assert need a type suffix** (`0x1u64`, `0u64`).
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| the memory at the start, for invariants and asserts | `let ghost m0 = mem@;` | |
| the part of the block written so far | `invariant forall\|k: int\| base <= k < base + i ==> mem@[k] == …` | R1 |
| everything else untouched, and the length | `invariant mem@.len() == m0.len(), forall\|k: int\| 0 <= k < m0.len() && !(base <= k < base + i) ==> mem@[k] == m0[k]` | R2 |
| a value computed before the loop, inside it | `invariant base == n * 512, (n + 1) * 512 <= m0.len()` | R3 |
| the zero word is not present | `assert(0u64 & 0x1u64 == 0u64) by (bit_vector);` | R4 |
| make a quantified fact about the old memory fire for the new one | `assert forall\|f: nat, i: nat\| … implies #[trigger] ent(mem@, f, i) == … ent(m0, f, i) … by {}` | R5 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
