# H080 · Unmap and reclaim empty tables: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** (or **Wn**) here is function **rn_…** (or
**wn_…**) there. Toggle its step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` and `proof fn` with `requires`/`ensures`, `assert`, `spec fn`,
`while` loops with invariants, `u64`, `Vec` and its view `v@`, `Seq` with `s.update(i, x)`, `Map`,
`&mut self` with `old(self)`/`final(self)`, `Ghost` fields updated in `proof { }` blocks (E115),
`assert forall … implies … by { }`, `assert(F) by (bit_vector);` (E029), and the exec page-table
walk of M145 (index bridges, the exact `u64 as usize` read, the leaf frame bound). **New here:** a
word set to 0 is not present (a `bit_vector` fact), the frame fact after `Seq::update`, a
`bit_vector` assert with `requires` as a clean context, a per-page lemma inside an `assert forall`,
a scan loop with a witness for its `false` return, and moving a frame from a ghost map to a free
list. Five milestones split the proof; each is a hole you may fill, change or delete.

**The paging model** (the frozen text at the top of the spec; every page-table problem of this
topic uses the same text). It is the x86-64 subset '4KP+2MP': 4 levels of tables of 512 entries,
4 KiB pages, and 2 MiB pages at L2 only. Excluded: 1 GiB pages, 5-level paging, caching and
accessed/dirty bits (and PAT), protection keys.

| Symbol | Meaning |
|---|---|
| `mem: Seq<u64>` | physical memory as 8-byte words; frame `f` (a 4 KiB physical page) is the 512 words `f*512 .. f*512+511` |
| `ent(mem, f, i)` | entry `i` of the table in frame `f`: `mem[f*512 + i]` |
| `pte_present(e)` (P, bit 0), `pte_rw(e)` (RW, bit 1), `pte_us(e)` (US, bit 2), `pte_ps(e)` (PS, bit 7), `pte_nx(e)` (NX, bit 63) | the entry's present, writable, user-accessible, 2 MiB-page and no-execute bits |
| `pte_frame(e)` | the frame the entry names: its address field, bits 12..51, shifted down by 12 (`< 2^40`) |
| `l4i(va)`, `l3i(va)`, `l2i(va)`, `l1i(va)` | the table indices of a virtual address: `(va / 2^39) % 512`, `(va / 2^30) % 512`, `(va / 2^21) % 512`, `(va / 2^12) % 512` (L4 = PML4, L3 = PDPT, L2 = PD, L1 = PT) |
| `cr3` | the frame of the top (L4) table |
| `Perm { w, u, x }`, `Tr { pa, perm }` | a permission (write, user, execute) and a translation (physical address, permission) |
| `walk(mem, cr3, va)` | the MMU's walk: read L4, L3, L2; stop at L2 when its PS is set (2 MiB page), else read L1 (`pa = frame*4096 + va % 4096`). `None` at the first non-present entry |
| `lvl: Map<nat, nat>` | ghost: each page-table frame and its level (1..4) |
| `wf(mem, cr3, lvl)` | `mem.len() <= 2^49`; `cr3` is a level-4 table; every table lies inside `mem`; every present non-leaf entry of a level-`l` table names a level-`l-1` table; every 2 MiB leaf has address bits 12..20 zero. It says nothing about non-present entries |
| `tree(mem, lvl)` | two present non-leaf entries that name the same frame are the same entry: every table has at most one parent |
| `isolation(mem, lvl)` | no present L1 entry names a table frame, and no 2 MiB leaf covers one |
| `permissive_upper(mem, lvl)` | every present non-leaf entry has RW = 1, US = 1, NX = 0 |
| `view(mem, cr3)` | an `IMap<nat, Tr>`: each virtual page number `vpn < 2^35` whose `walk(mem, cr3, vpn * 4096)` is `Some`, mapped to that translation |
| `l2_entry(mem, cr3, va)` | the L2 entry `walk` reads for `va`; `pte_frame` of it is the L1 table `t` |
| `l2_slot(mem, cr3, va)` | the word index of that L2 entry: `l2_entry(mem, cr3, va) == mem[l2_slot(mem, cr3, va)]` |
| `zeroed(mem, f)`, `not_leaf_mapped(mem, lvl, g)` | every word of frame `f` is 0; no leaf (L1 entry, 2 MiB range) maps frame `g` |
| `free_ok(mem, lvl, free)` | `free` has no repeats, and each free frame lies inside `mem`, is zeroed, is not in `lvl`, and is not leaf-mapped |
| `PageTable::wf()` | `wf`, `tree`, `isolation`, `permissive_upper` and `free_ok` of its fields |

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H080` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied on `wf(mem1, …)` or `tree(mem1, …)`, ✘ on a clause about `ent(old(mem1), f, i)` | a fact about the old memory did not reach the new one | the frame fact (R2), and "0 is not present" (R1) for the cleared word |
| assertion failed on an `assert forall` about `walk(mem1, …)` or `pte_frame(ent(mem2, …))` | the cleared word is not known to be non-present | R1 inside (or before) it |
| function body check: Resource limit (rlimit) exceeded, on `unmap_4k` | a lemma call or a reclaim step is missing, and the solver tries to rebuild `wf` and `view` from their definitions; or the first read's `assert(k4 < self.mem.len());` is missing | compare each call with the lemma's `requires`/`ensures`; step 5a of the SKELETON; the `k4` assert |
| Resource limit (rlimit) exceeded, on `lemma_unmap_leaf_view` or a per-page lemma | the per-page argument is asked for every page at once (at the edge of the limit), or the same-page arithmetic is done among the quantifiers | a lemma for one address; R3 for the arithmetic |
| bitvector assertion not satisfied | the bit-vector solver lacks a fact: it sees only the assert's own `requires` | add the missing `requires` line (R3) |
| postcondition not satisfied on `b == zeroed(…)` with ✘ on `b` | the `false` return has no witness | assert the nonzero word in `ent`'s form (R4) |
| possible arithmetic underflow/overflow on `f * 512 + i` or `* 4096` | an index without its bridge, an inexact first read, or the leaf frame without its bound | as in M145 |

In the trees Verus writes a parameter `mem` as `old(mem)`, `self` at the return as
`mut_ref_future(old(self))`, and `old(self)` as `mut_ref_current(old(self))`.

---

## Part 1 · `unmap_4k` (with the milestones `table_is_zero`, `lemma_clear_entry`, `lemma_unmap_leaf_view`, `lemma_clear_parent_view`, `lemma_reclaim`)

Statement: for a 4 KiB-aligned `va < 2^47` that no 2 MiB page covers, return `None` and change
nothing when `view` has no page `va / 4096`. Otherwise set the leaf to 0 and return
`Some(view[vpn].pa)`, with `view` losing exactly `vpn`. If every other word of the L1 table `t` was
already 0, also clear `t`'s L2 entry, remove `t` from `lvl` and push it onto `free`. The `ensures`
pins the whole memory: `mem` is the old one with the leaf word set to 0 (and, on reclaim, the L2 slot
`l2_slot(mem, cr3, va)` too), so no other word changes and `mem.len()` stays. `wf()` holds at the
end, so the frames of `lvl` and `free` together are the same set as before. Only L1 tables are
reclaimed (no cascade to L2 or L3), and the model has no TLB: a real kernel flushes the TLB and the
paging-structure caches before it reuses `t` (H078).

### Writing a zero

**R1 · `assert(!valid(0u64)) by (bit_vector);`** changes the **context**: a word set to 0 is not
valid (in the exercise: not present). The solver knows the word is 0, but `valid` is `e & 1 != 0`,
and `&` means nothing to it, so it cannot evaluate `valid(0)`. The bit-vector solver can; afterwards
it is an ordinary fact, and every cleared word is known to be invalid. Placeholders: `mem: Seq<u64>`,
a word index `k`.

| Experiment | Verifier |
|---|---|
| probe `assert(mem.update(k, 0u64)[k] == 0);` | ✓ known |
| off R1 `assert(!valid(0u64)) by (bit_vector);` | ✗ postcondition `!valid(mem.update(k, 0u64)[k]),` |

**R2 · the frame fact** `assert forall|g: nat, j: nat| (g + 1) * 16 <= mem.len() && j < 16 && (g != f || j != i) implies #[trigger] slot(mem1, g, j) == slot(mem, g, j) by {}`
changes the **context** after `mem1 = mem.update(f * 16 + i, 0)`. The solver proves it from the
update, since the word indices differ. Afterwards every `slot(mem1, …)` a goal mentions turns into
`slot(mem, …)`, where the old facts (triggered on `slot`) apply. One named slot the solver works out
by itself (the probe); a `forall` in an invariant needs the fact for every slot, under the trigger.
The guard `(g + 1) * 16 <= mem.len()` keeps every index inside the sequence. Placeholders: the toy
table's `tables_ok`, a cleared slot `(f, i)` outside the root.

| Experiment | Verifier |
|---|---|
| probe `assert(slot(mem1, root, 3) == slot(mem, root, 3));` | ✓ known |
| off R2 `assert forall\|g: nat, j: nat\| (g + 1) * 16 <= mem.len() && j < 16 && (g != f \|\| j != i) implies #[trigger] slot(mem1, g, j) == slot(mem, g, j) by {}` | ✗ postcondition `tables_ok(mem.update((f * 16 + i) as int, 0u64), root),` · ✘ `clip(nat, clip(nat, frame16(slot(old(mem).update(clip(nat, clip(nat, old(f) * 16) + old(i)), 0), old(root), i)) + 1) * 16) <= old(mem).update(clip(nat, clip(nat, old(f) * 16) + old(i)), 0).len()` |

In the exercise the same two lines are all of `lemma_clear_entry`: with them, `wf`, `tree`,
`isolation`, `permissive_upper` and `free_ok` carry over, since a present entry of `mem1` is an
entry of `mem`, and a free frame (not a table) has no cleared word.

### Same page

**R3 · `assert(F) by (bit_vector) requires A, B;`** changes the **goal list**: each `requires` is a
goal where the assert stands, then the bit-vector solver proves `F` from those lines **alone**, not
from the fn's `requires` or the `let`s. That isolation is the point when the context is large. The
ordinary solver proves "same indices at every level, so same page" in a small lemma, but inside a
proof with `wf`'s and `tree`'s quantifiers it runs out of resources. Placeholders: 16-bit
addresses `a`, `b` with two 4-bit indices.

| Experiment | Verifier |
|---|---|
| probe `assert(a / 0x100u64 == b / 0x100u64) by (bit_vector);` | ✗ assertion `assert(a / 0x100u64 == b / 0x100u64) by (bit_vector);` |
| off R3 `(a / 0x1000u64) % 16u64 == (b / 0x1000u64) % 16u64,` | ✗ assertion `assert(a / 0x100u64 == b / 0x100u64) by (bit_vector)` |

The error for both is "bitvector assertion not satisfied". In the exercise the fact is about four
9-bit indices of `a, va < 2^47`, and it goes in the per-page lemma: write it inside
`if l1i(a as nat) == l1i(va as nat) && … { }`, so its `requires` hold.

### The scan

**R4 · a scan loop for `ensures b == (forall|i| …)`** changes the **goal list**. The invariant
"every word so far is 0" gives the `true` after the loop. The early `return false` must prove the
negation, an `exists`, and the solver does not search for a witness. Assert the nonzero word at `j`
in the `forall`'s own trigger form (`slot(mem@, f, j)`, not `mem@[f * 16 + j]`), and `j` is the
witness. Placeholders: a 16-word table `f`, `zero16`.

| Experiment | Verifier |
|---|---|
| off R4 `forall\|i: nat\| i < j ==> #[trigger] slot(mem@, f as nat, i) == 0,` | ✗ postcondition `b == zero16(mem@, f as nat),` · ✘ `zero16(old(mem).view(), old(f))` |
| probe `assert(!zero16(mem@, f as nat));` | ✗ unknown |
| off R4 `assert(slot(mem@, f as nat, j as nat) != 0);` | ✗ postcondition `b == zero16(mem@, f as nat),` · ✘ `b` |

### Moving a frame to the free list

**R5 · `proof { self.lent@ = self.lent@.remove(x as nat); }`** changes the **context**: afterwards
the ghost map is the old one without `x`, and every exec field keeps its value. With
`self.free.push(x)` it moves `x` from the ghost side to the free list, and `ok()` ("no free frame is
lent") holds again. Exec code never writes a ghost field. Placeholders: a `Pool` with `free`, `low`
and the ghost `lent`.

| Experiment | Verifier |
|---|---|
| probe `assert(self.ok());` | ✗ unknown |
| off R5 `proof { self.lent@ = self.lent@.remove(x as nat); }` | ✗ postcondition `final(self).ok(),` · ✗ postcondition `final(self).lent@ == old(self).lent@.remove(x as nat),` · ✘ `(mut_ref_future(old(self))).lent == (mut_ref_current(old(self))).lent.remove(old(x))` |

In the exercise the ghost map is `lvl` and the frame `t`: `proof { self.lvl@ = self.lvl@.remove(t as nat); }`.

### Worked combinations

**W1 · R1 + R2:** clear the leaf of a mapped page `a` in the toy table. The table stays `two_level`,
and `pages` loses exactly `a`'s page. R1 makes the cleared word invalid, R2 carries every other
slot over; with both, the solver does the case split per page itself (the uniqueness clause of
`two_level` rules out a second root entry that names the same leaf table).

| Experiment | Verifier |
|---|---|
| off W1 `assert(!valid(0u64)) by (bit_vector);` | ✗ postcondition `== pages(mem, root).remove((a / 256) as nat),` · ✘ `pages(old(mem).update(clip(nat, frame16(slot(old(mem), old(root), old(a) / 4096 % 16)) * 16) + old(a) / 256 % 16, 0), old(root)) =~= pages(old(mem), old(root)).remove(old(a) / 256)` |
| off W1 `assert forall\|g: nat, i: nat\| (g + 1) * 16 <= mem.len() && i < 16 && (g != f \|\| i != j) implies #[trigger] slot(mem1, g, i) == slot(mem, g, i) by {}` | ✗ postcondition `two_level(mem.update((frame16(slot(mem, root, ((a / 4096) % 16) as nat)) * 16 + (a / 256) % 16) as int, 0u64), root),` · ✘ `i == j` |
| probe `assert(look(mem1, root, a as nat) is None);` | ✓ known |
| probe `assert(pages(mem1, root).contains_key((a / 256) as nat));` | ✗ unknown |

An `IMap` equality in an `ensures` is proved key by key (`=~=` in the tree), so it needs no step of
its own once the per-page facts are known. The exercise's `lemma_unmap_leaf_view` is W1 at four
levels, where that is no longer safe: under `wf` and `tree` the per-page case split for all `2^35`
pages at once sits at the edge of the resource limit. Without the per-page call the lemma fails at
the strict `--rlimit 5` of `./check --solutions`, and at your 10 it passes or fails with the file's
layout (it passed in the shipped solution, failed in an earlier draft). Give it one page at a
time: an `assert forall` over `v` whose body calls a lemma for the address `(v * 4096) as u64`, and
do the same-page arithmetic in that lemma with R3. Its tree argument (an L1 read at
`(t, l1i(va))` forces the L2, L3 and L4 slots to be `va`'s) is automatic.

**W2 · R4 + R5:** take frame `x` back into the pool only if its table is all zero: the scan decides;
on `true`, push and the ghost remove; on `false`, nothing changes.

| Experiment | Verifier |
|---|---|
| off W2 `self.free.push(x);` | ✗ postcondition `b && final(self).free@ == old(self).free@.push(x) && final(self).lent@ == old(self).lent@.remove(x as nat)` · ✘ `(mut_ref_future(old(self))).free.view() =~= (mut_ref_current(old(self))).free.view().push(old(x))` |
| off W2 `proof { self.lent@ = self.lent@.remove(x as nat); }` | ✗ postcondition `final(self).ok(),` · ✘ `(mut_ref_future(old(self))).lent == (mut_ref_current(old(self))).lent.remove(old(x))` |

W2's `if` condition is the scan's own `ensures`, so neither branch needs a step. In the exercise it
is not: the condition reads the old memory, `mem0`, with the leaf still set, and the scan reads
`mem1`. The reclaim branch proves the condition with an `assert forall` over `i != l1i(va)`, from
the scan's fact and `lemma_clear_entry`'s frame fact; the other branch is automatic.

## Traps

- **A cleared word is not known to be non-present** (R1). Without `assert(!pte_present(0u64)) by
  (bit_vector);`, every invariant that talks about present entries fails after a write of 0, and
  some lemmas only report "rlimit exceeded". It is needed in every milestone that clears a word.
- **The frame fact needs its guard.** `(g + 1) * 512 <= mem.len()` keeps `g * 512 + j` inside
  `mem`; without it the update tells nothing about the index. The guard holds for every table by
  `wf`, and for every free frame by `free_ok`.
- **The ensures' reclaim condition reads the OLD memory** (`old(self).mem@`, with the leaf still
  set, and `i != l1i(va)`), while your scan reads the memory after the write. Bridge them in the
  reclaim branch (SKELETON step 5a).
- **`t` has no parent left only by `tree`.** After clearing `(f2, i2)`, `wf` with `lvl.remove(t)`
  needs "no present non-leaf entry names `t`", and that is tree's uniqueness plus R1 for the
  cleared slot: an `assert forall` in `lemma_reclaim`.
- **No PS test is needed at L2**: once `e4`, `e3`, `e2` are present, PS = 1 would make `walk` return
  `Some`, which the requires excludes. A test would be harmless but has nothing to return.
- **The first read needs `assert(k4 < self.mem.len());`** (M145's R3): `wf` bounds `mem@.len()`, a
  `nat`, by `2^49`, more than a 32-bit `usize` holds, so the `as usize` cast is not known to be exact
  until `mem.len()` (a `usize`) appears. What you see without it shifts with the file's layout
  (line positions, even the file name): "postcondition not satisfied" on the `match r` clause (at the
  first `return None`) with overflows on `f3 * 512 + i3` and `f2 * 512 + i2`, or only "Resource limit
  (rlimit) exceeded" on `unmap_4k`, alone or with the first overflow.
- **"Resource limit (rlimit) exceeded" on `unmap_4k` carries no ✘ tree.** It means a lemma call
  or a step of the reclaim (or the `k4` assert) is missing; it does not mean the method is too big.
  The solution passes at a smaller limit than yours.
- **Literals in a `bit_vector` assert need a type suffix** (`0x1000u64`, `512u64`).
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a word set to 0 is not present | `assert(!pte_present(0u64)) by (bit_vector);` | R1 |
| facts about the old memory after `mem.set(k, 0)` | `assert forall\|g: nat, j: nat\| (g + 1) * 512 <= mem.len() && j < 512 && (g != f \|\| j != i) implies #[trigger] ent(mem1, g, j) == ent(mem, g, j) by {}` | R2 |
| arithmetic in a clean context | `assert(F) by (bit_vector) requires A, B;` (suffix every literal) | R3 |
| a per-page fact for every page | `assert forall\|v: nat\| v < N implies #[trigger] f(v) == … by { lemma(…, (v * 4096) as u64); }` | W1 |
| the `false` return of a scan | `assert(ent(mem@, t as nat, j as nat) != 0); return false;` | R4 |
| move a frame from the ghost map to the free list | `self.free.push(t); proof { self.lvl@ = self.lvl@.remove(t as nat); }` | R5 |
| name a memory state for later proofs | `let ghost mem0 = self.mem@;` | |
| an `IMap` equality | nothing beyond the per-key facts: `ensures m1 == m0.remove(k)` is proved key by key | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
