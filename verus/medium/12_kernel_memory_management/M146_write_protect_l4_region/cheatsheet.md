# M146 · Write-protect 512 GiB with one bit: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** (or **Wn**) here is function **rn_…** (or
**wn_…**) there. Toggle its step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** M145 (the paging model, `bit_vector` bridges, exact `u64 as usize` reads, the AND of
permissions over the levels of a walk). Verus basics: `&mut Vec<u64>` parameters, where `old(mem)`
is the vector at the start and `final(mem)` at the return; `v.set(k, x)`, after which `v@` is
`old(v)@.update(k, x)`; and `assert forall|x| R(x) implies Q(x) by { }`. **New here:** clearing one
bit with `e & !m` and a `bit_vector` fact listing which fields stay the same, and the **frame step**
after a one-word write: an `assert forall` whose trigger is the new memory's accessor term, which
lets a quantified invariant about the old memory reach the new one.

**The paging model** is M145's frozen text (the same in every page-table problem of this topic): the
x86-64 subset '4KP+2MP', 4 levels of 512-entry tables, 4 KiB pages and 2 MiB pages at L2 only.

| Symbol | Meaning |
|---|---|
| `mem: Seq<u64>` | physical memory as 8-byte words; frame `f` (a 4 KiB physical page) is the 512 words `f*512 .. f*512+511` |
| `ent(mem, f, i)` | entry `i` of the table in frame `f`: `mem[f*512 + i]` |
| `pte_present(e)` (P, bit 0), `pte_rw(e)` (RW, bit 1), `pte_us(e)` (US, bit 2), `pte_ps(e)` (PS, bit 7), `pte_nx(e)` (NX, bit 63) | the entry's present, writable, user-accessible, 2 MiB-page and no-execute bits, each `e & m != 0` for its mask `m` |
| `pte_frame(e)` | the frame the entry names: its address field `e & 0x000F_FFFF_FFFF_F000` (bits 12..51) shifted down by 12 |
| `l4i(va)` | the L4 (PML4) index of a virtual address, `(va / 2^39) % 512`. One L4 entry covers `2^39` bytes = 512 GiB. The lower (user) half `va < 2^47` uses entries 0..255, which is why the exercise takes `i < 256` |
| `cr3` | the frame of the top (L4) table |
| `Perm { w, u, x }`, `Tr { pa, perm }` | a permission (write, user, execute) and a translation (physical address, permission) |
| `walk(mem, cr3, va)` | the MMU's walk (M145): `None` at the first non-present entry, else the translation, with `perm` the AND of RW, of US and of !NX over every entry read |
| `lvl: Map<nat, nat>` | ghost: each page-table frame and its level (1..4) |
| `wf(mem, cr3, lvl)` | `mem.len() <= 2^49`; `cr3` is a level-4 table; every table lies inside `mem`; every present entry of a level-`l` table (`l >= 2`) that is not a 2 MiB leaf names a level-`l-1` table; every 2 MiB leaf has address bits 12..20 zero |
| `ro(t)` | new in this problem: `t` made read-only. `Some(Tr { pa, perm })` becomes `Some` with the same `pa`, `u` and `x` and `w = false`; `None` stays `None` |
| CR0.WP | assumed 1, as Linux sets it. With WP = 1 a supervisor-mode (kernel) write also needs RW at every level; with WP = 0 the CPU ignores RW for kernel writes, and `perm.w` would bind user mode only |

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M146` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied on `wf(final(mem)@, …)` (or `tables_ok(final(mem)@, …)` in the guide), tree `… frame16(slot((mut_ref_future(old(mem))).view(), …)) … ✘` | the quantified invariant about the new memory could not reach the old one: no term links the new entries to the old entries | the frame step (R2), covering every entry the invariant quantifies over |
| postcondition not satisfied on a clause about one entry's bits (`valid(d) == valid(e)`, or the walk clause) | the solver does not know what `e & !m` does to the other bits | a `bit_vector` fact listing the fields (R1) |
| `NOTE: Verus failed to prove an assertion even though all of its sub-assertions succeeded` under a failed postcondition | every part shown in the tree was proved, but the solver could not combine them: a quantified fact it needed did not fire | a step that mentions the term the fact fires on (for `wf(old(mem)@, …)`: `ent(old(mem)@, f, j)`) |
| assertion failed, on an `assert forall` | the stated fact is not true (or not provable) for some value of the bound variables | a missing antecedent, such as the index bound `i < 16` (R2's probe) |
| possible arithmetic underflow/overflow on `f * 16 + j` | the index `j` is an unbridged shift-and-mask | M145's bridge |
| bitvector assertion not satisfied | the formula is false at 64 bits, or needs a fact the bit-vector solver cannot see | check the masks; add `requires` (E114) |

In the trees Verus writes `final(mem)` as `mut_ref_future(old(mem))`, `old(mem)` in the body as
`mut_ref_current(old(mem))`, a parameter `e` as `old(e)`, and `mem@` as `mem.view()`.

---

## Part 1 · `write_protect_l4`

Statement: for a user-half L4 entry `i < 256`, replace word `cr3*512 + i` by its old value with RW
cleared (`& !2`) and write nothing else. Then `wf` still holds, and for
every lower-half `va`, `walk` after the write is `ro(walk before)` when `l4i(va) == i` and the old
`walk` otherwise. The second part needs no proof step of its own: every lower table has level 3, 2
or 1, so it is never `cr3` and none of its entries changed, and at L4 the AND of RW (M145 R5) turns
`w` off for every translation below entry `i`. This is why one bit write-protects 512 GiB: a
parent entry restricts every descendant. The work is in keeping `wf` (R1, R2).

### One bit cleared, the rest kept

**R1 · `e & !2` with a `bit_vector` fact listing the fields** changes the **context**. `!2` is the
word with every bit set except bit 1, so `e & !2` clears RW and keeps the rest. The ordinary
solver does not know that (`&` means nothing outside `bit_vector`, M145 R1): not even that bit 0 is
unchanged. One `bit_vector` assert states it, field by field: `e & !2u64 & m == e & m` for each mask
`m` a spec function reads, and `e & !2u64 & 2u64 == 0u64` for the cleared bit. Afterwards every
spec function written as `x & m != 0` (or built from `x & m`) gives the same answer on the new word
as on `e`. List every field that the goal reads, not just the one you changed. Placeholders: an entry
`e: u64` of the toy table, `valid(e)` = bit 0, `writable(e)` = bit 1, `frame16(e)` = bits 8..23.

| Experiment | Verifier |
|---|---|
| probe `assert(e & !2u64 & 1u64 == e & 1u64);` | ✗ unknown |
| off R1 `assert(e & !2u64 & 1u64 == e & 1u64 && e & !2u64 & 2u64 == 0u64 && e & !2u64 & 0xff_ff00u64 == e & 0xff_ff00u64) by (bit_vector);` | ✗ postcondition `valid(d) == valid(e),` · ✗ postcondition `frame16(d) == frame16(e),` · ✗ postcondition `!writable(d),` · ✘ `frame16(d) == frame16(old(e))` · ✘ `!(writable(d))` |

In the exercise the fact must cover the fields that `walk` and `wf` read in an L4 entry. Read them
off the two spec functions (each `pte_…` decoder names its mask); H2 lists them.

### What the write did not touch

**R2 · the frame step after `mem.set(k, x)`:**
`assert forall|g: nat, i: nat| i < 16 && !(g == f && i == j) implies #[trigger] slot(mem@, g, i) == slot(old(mem)@, g, i) by {}`
changes the **context**. After the write the verifier knows `mem@ == old(mem)@.update(k, x)`, and
the written slot itself is known through the accessor (the first probe). But a quantified goal
such as `tables_ok(final(mem)@, root)` is about the terms `slot(new mem, g, i)`, while the
quantified fact `tables_ok(old(mem)@, root)` fires only on terms `slot(old mem, g, i)`, which
nothing mentions. The frame step links the two. Its trigger is the new term, so for every slot the
goal asks about, it adds "this slot still holds its old word", and that equation mentions the old
term, which fires the old fact. The bound `i < 16` is needed: without it `g*16 + i` can be the
written word `f*16 + j` with `g != f` (the second probe). The `by {}` is empty: the index
arithmetic is linear. Placeholders: a root table `root`, a table `f != root`, a slot `j < 16`, a
word `x`.

| Experiment | Verifier |
|---|---|
| probe `assert(slot(mem@, f as nat, j as nat) == x);` | ✓ known |
| probe `assert forall\|g: nat, i: nat\| !(g == f && i == j) implies #[trigger] slot(mem@, g, i) == slot(old(mem)@, g, i) by {}` | ✗ assertion `!(g == f && i == j) implies` |
| off R2 `assert forall\|g: nat, i: nat\| i < 16 && !(g == f && i == j) implies #[trigger] slot(mem@, g, i) == slot(old(mem)@, g, i) by {}` | ✗ postcondition `tables_ok(final(mem)@, root as nat),` · ✘ `frame16(slot((mut_ref_future(old(mem))).view(), old(root), i))` |

Here the written slot lies outside the table that `tables_ok` quantifies over (`f != root`), so
excluding it costs nothing. In the exercise the written entry is in table `cr3`, which `wf`
quantifies over. There the frame step should say what **every** entry is, the written one included,
and say it through the old entry at the same place, so that the equation mentions the term the old
fact fires on (Traps).

### Worked combination

**W1 · R1 + R2 (+ M145's index bridge and exact read):** unmap one toy page by clearing the valid
bit of its leaf entry and keeping the frame bits (Linux keeps swap information in a non-present
entry the same way). The bridge gives the leaf index `j`, the read and write go through
`k = f * 16 + j`, the bit fact says what the lookup needs (bit 0 is now 0), and R2's frame step
keeps `tables_ok`. The leaf table is not the root, so R2's form works as it stands, and the probe
shows that the root entry the lookup reads is unchanged.

| Experiment | Verifier |
|---|---|
| off W1 `assert((a >> 8u64) & 0xfu64 == (a / 0x100u64) % 16u64) by (bit_vector);` | ✗ overflow `let k = f * 16 + j;` · ✗ assertion `assert(k < mem.len());` · ✘ `clip(u64, f * 16) + j < 18446744073709551616` |
| off W1 `assert(l & !1u64 & 1u64 == 0u64) by (bit_vector);` | ✗ postcondition `look(final(mem)@, root as nat, a as nat) is None,` · ✘ `look((mut_ref_future(old(mem))).view(), old(root), old(a)) is None` |
| off W1 `assert forall\|g: nat, i: nat\| i < 16 && !(g == f && i == j) implies #[trigger] slot(mem@, g, i) == slot(old(mem)@, g, i) by {}` | ✗ postcondition `tables_ok(final(mem)@, root as nat),` · ✘ `tables_ok((mut_ref_future(old(mem))).view(), old(root))` |
| probe `assert(slot(mem@, root as nat, (a as nat / 4096) % 16) == slot(old(mem)@, root as nat, (a as nat / 4096) % 16));` | ✓ known |

W1's `assert(k < mem.len());` (M145 R3) is a plain line, not a step: W1 verifies without it. It is
kept because without it the other experiments' errors are no longer local. Without the exact read,
turning off the bit fact also fails the frame step, and turning off the frame step also fails the
lookup clause.

The exercise differs from W1 in two ways. It changes RW in the root (L4) table, which is inside the
range `wf` quantifies over, so the frame step needs an extra branch for the written entry. And it
changes a bit that the walk ANDs over the levels, so it covers a whole 512 GiB range of addresses,
not one page.

## Traps

- **List every field in the bit fact** (R1), not only the one you change. Leaving out a field that
  `wf` reads makes both `wf(final(mem)@, …)` and the walk clause fail; leaving out one that only the
  walk's permission reads (or the cleared bit itself) makes the walk clause fail. A field read only
  at a lower level may be dropped.
- **The frame step should cover the written entry, through the old entry** (R2). R2's form
  excludes it, which is fine in the guide because the write lies outside the quantified table. In
  the exercise, table `cr3` is inside `wf`'s range, and `wf(old(mem)@, …)` fires only on the term
  `ent(old(mem)@, f, j)`. If no line mentions `ent(old(mem)@, cr3, i)`, the proof of
  `wf(final(mem)@, …)` depends on the solver finding that term by luck. Measured on ten SMT random
  seeds (`--smt-option smt.random_seed=N`): with R2's form unchanged (the written entry excluded)
  it fails on all ten and on the default seed. With the written entry given in terms of the read
  word `e` instead of the old entry, it verifies on the default seed and five of the ten, and fails
  on the other five. Either failure is "postcondition not satisfied" on `wf(final(mem)@, …)`, with
  the note that all of its sub-assertions succeeded. The old-entry form verifies on all ten.
- **`j < 512` in the frame step.** Without the bound, `f*512 + j` can be the written word with
  `f != cr3`, and the `assert forall` itself fails.
- **The exact usize cast** (M145 R3). Before the first `mem[k as usize]`, `assert(k < mem.len());`
  makes the cast exact. `wf` bounds `mem@.len()` by `2^49`, more than a 32-bit `usize` holds. This
  exercise verifies without it (measured on ten seeds), but in W1 leaving it out spreads errors to
  unrelated steps, so keep it.
- **Literals in a `bit_vector` assert need the `u64` suffix**, on every literal (`!2u64`, `0x4u64`,
  `0u64`).
- **The walk clause needs no step.** Lower tables have levels 3, 2, 1 in `lvl`, never 4, so they are
  never `cr3`. That is why writing an L4 entry cannot change anything below it.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| clear bit 1 of a word | `e & !2` | R1 |
| the other fields of `e & !2` are those of `e` | `assert(e & !2u64 & m1 == e & m1 && e & !2u64 & 2u64 == 0u64 && …) by (bit_vector);` | R1 |
| write one word of a `Vec` | `mem.set(k as usize, w);` (afterwards `mem@ == old(mem)@.update(k, w)`) | R2 |
| a quantified invariant over table entries survives a one-word write outside its range | `assert forall\|g: nat, i: nat\| i < 16 && !(g == f && i == j) implies #[trigger] slot(mem@, g, i) == slot(old(mem)@, g, i) by {}` | R2 |
| … when the written entry is inside its range | the same `assert forall`, made to say what the written entry is now as well, through the old entry (Traps) | R2 |
| an exact read before the first `mem[k as usize]` | `assert(k < mem.len());` | M145 R3 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
