# H079 · Map a page, allocating tables: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** (or **Wn**) here is function **rn_…** (or
**wn_…**) there. Toggle its step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** M145 (the paging model, `bit_vector` index bridges, exact `u64 as usize` reads, the AND
of permissions over a walk), M146 (the frame step after a one-word write), E113/M148 (building an
entry with `|` and checking its fields with `bit_vector … requires`), E114 (an allocator with a
`Ghost` field and a `wf()` predicate). Verus basics: `&mut self` methods with `old(self)` and
`final(self)`, `Vec::set`/`pop`, `Result` and `match` in `ensures`, `proof fn`.
**New here:** a walk that allocates tables from a free list; the fact that the word 0 is not a
present entry; two-state lemmas (`let ghost pre = *self;`); naming old-memory and read terms so a
quantified fact fires; `?` on a `Result`; a `Ghost<Map>` level map that grows; and a spec with a
frame condition (only the walk's empty entries change) and a no-leak condition on the free list.

**The paging model** is M145's frozen text, followed by what this problem adds after `wf`: three
predicates (`tree`, `isolation`, `permissive_upper`, with `leaf_maps`), the `view`, and two
functions of one walk (`walk_reads`, `missing`).

| Symbol | Meaning |
|---|---|
| `mem: Seq<u64>` | physical memory as 8-byte words; frame `f` (a 4 KiB physical page) is the 512 words `f*512 .. f*512+511` |
| `ent(mem, f, i)` | entry `i` of the table in frame `f`: `mem[f*512 + i]` |
| `pte_present(e)` (P, bit 0), `pte_rw(e)` (RW, bit 1), `pte_us(e)` (US, bit 2), `pte_ps(e)` (PS, bit 7), `pte_nx(e)` (NX, bit 63) | the entry's present, writable, user-accessible, 2 MiB-page and no-execute bits, each `e & m != 0` for its mask `m` |
| `pte_frame(e)` | the frame the entry names: `(e & 0x000F_FFFF_FFFF_F000) >> 12` |
| `l4i(va)`, `l3i`, `l2i`, `l1i` | the table indices of a virtual address: `(va / 2^39) % 512`, `(va / 2^30) % 512`, `(va / 2^21) % 512`, `(va / 2^12) % 512` |
| `cr3` | the frame of the top (L4) table |
| `Perm { w, u, x }`, `Tr { pa, perm }` | a permission (write, user, execute) and a translation (physical address, permission) |
| `walk(mem, cr3, va)` | the MMU's walk: `None` at the first non-present entry; a present PS = 1 L2 entry is a 2 MiB page; `perm` is the AND over every entry read |
| `lvl: Map<nat, nat>` | ghost: each page-table frame and its level (1..4) |
| `wf(mem, cr3, lvl)` | `mem.len() <= 2^49`; `cr3` is a level-4 table; every table lies inside `mem`; every present non-leaf entry of a level-`l` table names a level-`l-1` table; every 2 MiB leaf has address bits 12..20 zero |
| `tree(mem, lvl)` | new: two present non-leaf entries never name the same frame (every table has at most one parent; by `wf`'s levels nothing names `cr3`) |
| `leaf_maps(e, l, g)` | new: entry `e` of a level-`l` table is a leaf that maps frame `g`: a present L1 entry with frame `g`, or a present PS = 1 L2 entry whose 512 frames include `g` |
| `isolation(mem, lvl)` | new: no leaf maps a page-table frame |
| `permissive_upper(mem, lvl)` | new: every present non-leaf entry has RW = 1, US = 1, NX = 0, so a translation's permission is its leaf's |
| `view(mem, cr3)` | new: an `IMap<nat, Tr>` from each virtual page number `vpn < 2^35` whose `walk(mem, cr3, vpn * 4096)` is `Some` to that translation |
| `walk_reads(mem, cr3, va, f, j)` | new: entry `j` of frame `f` is one that `va`'s walk reads: `(cr3, l4i(va))`, or, below a present link, the L3, L2 or L1 entry at `va`'s index (at most four entries) |
| `missing(mem, cr3, va)` | new: how many tables `va`'s walk lacks: 3, 2 or 1 if its first non-present entry is at L4, L3 or L2; else 0 (also for a 2 MiB page) |
| `PageTable { mem, cr3, free, lvl }`, `wf(&self)` | the table plus a free list. `wf()`: the model's `wf`, `tree`, `isolation` and `permissive_upper`, and every free frame is listed once, lies inside `mem`, is not a table, is all zero, and is mapped by no leaf (`leaf_maps`) |
| `reaches_l1(mem, cr3, va, t)` | a helper of the milestones (not frozen): `va`'s L4 and L3 entries are present and its L2 entry is a present non-2 MiB entry naming table `t` |

**What `map_4k` promises.** With `m = missing(old mem, cr3, va)`, exactly one result applies: `Ok`
(the page was unmapped and `m <= free.len()`; the view gains exactly the page, and exactly `m`
frames come off the end of `free`), `AlreadyMapped` (the page was mapped; nothing changes) or
`OutOfFrames` (`free.len() < m`; the view is unchanged and `free` ends empty). In every case only
entries that `va`'s walk reads and that were not present change (no data page, no kernel-half entry,
no other table), what is left of `free` is a prefix of it, every frame taken off it is now a table,
and every new table came off it. None of these clauses needs a step of its own: `next_table` and
`lemma_leaf` say which one slot they change, and the verifier chains that through `descend` and
`map_4k`.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H079` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied on `post.wf()` (or `tables_ok(…)` in the guide) | a quantified invariant about the new memory could not reach the old one | the frame step (R2) |
| function body check: Resource limit (rlimit) exceeded | the solver gave up. In this exercise it usually means a fact it searched for is missing: the frame step (R2), the naming of a word read (R6), an index bridge, the same-page lemma (Part 2) | add the missing fact; split the proof into a lemma (R5) |
| postcondition not satisfied on a `match r` clause at an `AlreadyMapped` return | `*final(self) == *old(self)` was not shown: the verifier could not rule out that a table was just created | R1's zero fact and R6's naming of the word read |
| postcondition not satisfied at a `?` line (`at this exit`) | the callee's `ensures` for its `Err` case does not give the caller's `Err` arm | strengthen the callee's `Err` clause (R7) |
| precondition not satisfied on `pte_present(e)` at a lemma call | the solver does not know the bits of the word built with `\|` | the `bit_vector` fact about the new word (E113) |
| precondition not satisfied on `post.lvl@ == pre.lvl@.insert(…)` | the ghost level map was not updated | `proof { self.lvl@ = self.lvl@.insert(n as nat, (l - 1) as nat); }` (R3) |
| assertion failed on an `assert forall` | its body could not prove the claim for an arbitrary value | a step inside the body (R4) |
| postcondition not satisfied on `descend`'s `match r` clause (with the L4 bridge missing also "Resource limit (rlimit) exceeded") | an index computed with `>>` and `&` was not bridged, so the walk the code follows is not the spec's; or R1's zero fact is missing at the top of `descend` | M145's index bridge; R1 |
| precondition not satisfied on `i < 512,` at a `next_table` call | the index passed was computed with `>>` and `&` and not bridged (measured without the L3 bridge) | M145's index bridge |
| possible arithmetic underflow/overflow on `let k = t * 512 + i1;` | the L1 index was not bridged, so its bound is unknown | M145's index bridge |

In the trees Verus writes `final(self)` as `mut_ref_future(old(self))`, `old(self)` in the body as
`mut_ref_current(old(self))`, a parameter `e` as `old(e)`, `x as nat` as `clip(nat, x)`, and
`mem@` as `mem.view()`.

---

## Part 1 · `next_table`

Statement: entry `i` of table `t` (level `l >= 2`; at `l == 2` not a 2 MiB entry) leads to the next
table. Read the entry (with `assert(k < self.mem.len());` first, M145 R3). If it is present, return
its frame and change nothing. If the free list is empty, return `Err(OutOfFrames)` and change
nothing. Otherwise pop a frame `n`, write the link `(n << 12) | 7` (P, RW, US), record `n`'s level,
and prove the state good with `lemma_install`. The `ensures` say what `descend` and `map_4k` need
later: only entry `(t, i)` changed, old levels kept, and either nothing changed or the entry was
not present and `n` is fresh (the last free frame, now off the list) and still all zero.

### The lemma it calls (given)

`lemma_install` is given with its proof. Its statement: entry `i` of table `t` (level 2 or more) is
not present. Write there a link `e` (present, RW, US, not NX, not PS) to the last free frame `n`,
pop `n` from the free list and give it level `lvl[t] - 1`. Then `wf()` holds again and the view is
unchanged. Its proof has two lines, the two facts the verifier lacks: what every entry of the new
memory is (R2), and that the new table's entries, the word 0, are not present (R1). With them, all
of `wf`, `tree`, `isolation`, `permissive_upper`, the free-list clauses and the view equation follow
by themselves: a walk that reads the new link meets an entry of `n`, which is 0, so it still gives
`None`. R1 and R2 come back in the milestones you prove.

### The word 0 is not present

**R1 · `assert(0u64 & 1u64 == 0u64) by (bit_vector);`** changes the **context**. A zeroed table
holds the word 0, and "present" is `e & 1 != 0`. Outside `bit_vector`, `&` is an uninterpreted
function even on two literals, so the verifier does not know that 0 is not present until a
`bit_vector` assert says so. Placeholders: the toy table's `valid(e)` = bit 0, a root table that is
all zero.

| Experiment | Verifier |
|---|---|
| probe `assert(!valid(0u64));` | ✗ unknown |
| off R1 `assert(0u64 & 1u64 == 0u64) by (bit_vector);` | ✗ postcondition `look(mem, root, a) is None,` |

The exercise has it three times: in the given `lemma_install` (a walk through the new link meets
0), and in `descend` and `map_4k`, which you write (a present entry was not read from a fresh
table).

### The frame step

**R2 · the frame step after a one-word write** changes the **context** (M146 R2): one
`assert forall|f, j| j < 16 implies #[trigger] slot(m2, f, j) == if f == root && j == i { x } else { slot(mem, f, j) } by {}`
gives every slot of the new memory its value, the written one through the `if`. Old quantified
facts fire only on `slot(mem, ..)` terms; the step puts one next to every new term. Placeholders:
the root table `root`, its slot `i`, a word `x` that is not valid.

| Experiment | Verifier |
|---|---|
| probe `assert(slot(m2, root, i) == x);` | ✓ known |
| off R2 `assert forall\|f: nat, j: nat\| j < 16 implies #[trigger] slot(m2, f, j) == if f == root && j == i { x } else { slot(mem, f, j) } by {}` | ✗ postcondition `tables_ok(mem.update((root * 16 + i) as int, x), root),` |

### Worked combination

**W1 · R2 + R1:** link a zeroed table `g` into an invalid root slot `i` of the toy table. Then
`tables_ok` holds and no lookup changes: an address whose top index is `i` used to stop at the
invalid root entry, and now stops at `g`'s entry, which is 0. (No valid root entry names the root
itself, the toy version of `wf`'s levels, so the written slot is never read as a leaf.)

| Experiment | Verifier |
|---|---|
| off W1 `assert forall\|f: nat, j: nat\| j < 16 implies #[trigger] slot(m2, f, j) == if f == root && j == i { e } else { slot(mem, f, j) } by {}` | ✗ postcondition `tables_ok(mem.update((root * 16 + i) as int, e), root),` · ✗ postcondition `forall\|a: nat\| #[trigger] look(mem.update((root * 16 + i) as int, e), root, a) == look(mem, root, a),` |
| off W1 `assert(0u64 & 1u64 == 0u64) by (bit_vector);` | ✗ postcondition `forall\|a: nat\| #[trigger] look(mem.update((root * 16 + i) as int, e), root, a) == look(mem, root, a),` |

The given `lemma_install` is W1 on the real model, with `t` at any level from 2 to 4.

### Building the link

`(n << 12) | 7` sets P, RW and US and leaves NX and PS 0; the `bit_vector` fact that says so (E113)
has `requires link == (n << 12u64) | 7u64, n < 0x100_0000_0000u64` (`wf` puts every free frame
inside `mem`, so `n < 2^40`). Without it: "precondition not satisfied" at the `lemma_install` call,
on `pte_present(e),` (its tree marks every bit clause ✘), and "postcondition not satisfied" on the
`match r` clause.

### A `Ghost<Map>` that grows

**R3 · `proof { self.marks@ = self.marks@.insert(k as nat, c as nat); }`** changes the
**context**: a `Ghost<Map>` field gets a new value in a proof block of a `&mut self` method (E114
R2 with a `Map`). Exec code never reads it. Placeholders: a `Meter` with a count, a limit and ghost
marks.

| Experiment | Verifier |
|---|---|
| off R3 `proof { self.marks@ = self.marks@.insert(k as nat, c as nat); }` | ✗ postcondition `final(self).marks@ == old(self).marks@.insert(k as nat, old(self).count as nat),` |

In the exercise the new table's level goes in: `self.lvl@ = self.lvl@.insert(n as nat, (l - 1) as nat)`.
Without it, the call of `lemma_install` fails its `requires` on `post.lvl@`.

### Old facts after a write

**R4 · naming the old term after a write** changes the **context**. After `mem.set(..)`, the new
memory's `slot(mem@, n, j)` unfolds to an index into `mem@`, and the pool's fact "spare tables are
zero" fires only on terms `slot(old(mem)@, ..)`. Inside the `assert forall`, the line
`assert(slot(old(mem)@, n as nat, j) == 0);` mentions the old term: the fact fires, and the
write's update gives the new value (the probe shows the update alone is known). Placeholders: a
`Pool` whose spare tables are all zero in `mem`, a write to word 0.

| Experiment | Verifier |
|---|---|
| probe `assert(slot(mem@, n as nat, j) == slot(old(mem)@, n as nat, j));` | ✓ known |
| off R4 `assert(slot(old(mem)@, n as nat, j) == 0);` | ✗ assertion `assert forall\|j: nat\| j < 16 implies #[trigger] slot(mem@, n as nat, j) == 0 by {` |

In the exercise: `assert(ent(pre.mem@, n as nat, j) == 0);` inside the `assert forall` that gives
`next_table`'s "still all zero" clause.

### Two states

**R5 · `let ghost pre = *self;`, then `proof { Toy::lemma(pre, *self, ..); }`** changes the
**context**. The first line names the whole struct before a change. After the change, the call's
`requires` are goals about `pre` and the current `*self`, and its `ensures` become facts about
`*self`. The lemma is checked on its own, so the exec fn keeps a small context. Placeholders: a
`Toy` table whose `ok()` is `tables_ok`, a write of 0 into a root slot.

| Experiment | Verifier |
|---|---|
| probe `assert(self.ok());` | ✗ unknown |
| off R5 `proof { Toy::r5_clear_lemma(pre, *self, i as nat); }` | ✗ postcondition `final(self).ok(),` |

`next_table` calls `lemma_install(pre, *self, t as nat, i as nat, link)` after the write and the
level update; `map_4k` calls `lemma_leaf(pre, *self, va as nat, t as nat, leaf)` after the leaf
write. Without the `lemma_install` call, `next_table` fails `final(self).wf()` and runs out of
resources.

## Part 2 · `lemma_leaf`

Statement: va's walk reaches L1 table `t`, and slot `l1i(va)` of `t` is not present. Writing a
present leaf `e` there keeps `wf()` (when `e`'s frame is neither a table nor free) and changes the
view by exactly one entry: `view.insert(va / 4096, Tr { pa: pte_frame(e) * 4096, perm: pte_perm(e) })`.
Its last two `ensures` are for `map_4k`'s frame clause: `va`'s walk reads the same entries after the
write, and only slot `(t, l1i(va))` changed. The proof has two parts and no new entry:

- the frame step (R2), with `if f == t && j == l1i(va)`. Without it: "postcondition not
  satisfied" on `post.wf(),`.
- one `assert forall|vpn: nat| vpn < 0x8_0000_0000 && vpn != va / 4096 implies #[trigger] walk(post.mem@, cr3, vpn * 4096) == walk(pre.mem@, cr3, vpn * 4096) by { … }`.
  Another page's walk can see the write only if it reaches `t` and reads index `l1i(va)`. Then
  `tree`, applied by the verifier at L2, L3 and L4, makes all four of its indices `va`'s. The last
  step, "the same four indices give the same page", is a lemma of your own with `requires a, b <
  2^47` and equal `l4i..l1i`, `ensures a / 4096 == b / 4096`, called only in that case. Inside
  `lemma_leaf`, without the call, the proof runs out of resources ("Resource limit (rlimit)
  exceeded"). Prove the lemma with one `bit_vector` assert, `assert(a / 4096u64 == b / 4096u64) by (bit_vector) requires …;`,
  whose `requires` are `a, b < 0x8000_0000_0000u64` and the four index equalities written on
  `u64`, such as `(a / 0x1000u64) % 512u64 == (b / 0x1000u64) % 512u64` (u64 `/` and `%` are
  integer division, so these are the `l1i..l4i` facts). An empty body also passes at the learner's
  `--rlimit 10`, but runs out of resources at the strict 5.

The view equation and the two frame `ensures` then need no step: `==` between two `IMap`s written
in an `ensures` is proved entry by entry (measured: an extra
`assert(view(..) =~= view(..).insert(..))` changes nothing), and the frame step gives the rest.
The translation of `va` itself is `Some` with the leaf's permission alone, because
`permissive_upper` makes every upper entry contribute RW = US = 1 and NX = 0 to the AND.

## Part 3 · `descend`

Statement: walk down to `va`'s L1 table, calling `next_table` at L4, L3 and L2, and return it. A
present 2 MiB entry at L2 is `Err(AlreadyMapped)`, which promises that nothing changed. A frame `g`
that is neither a table nor free stays so (for `map_4k`'s `pa`). It also carries `map_4k`'s frame
and free-list clauses and the count: `Ok` takes exactly `missing(..)` frames, and `OutOfFrames`
means `free.len() < missing(..)` and leaves `free` empty. These follow from `next_table`'s
`ensures` with no step of their own; the steps are R1's zero fact at the top (without it:
"postcondition not satisfied" on the `match r` clause), the three index bridges, and the naming
below.

### Reading a word as an entry

**R6 · `assert(e == slot(v@, f as nat, 3));` after `let e = v[k];`** changes the **context**. The
read gives `e == v@[k]`, not `slot(v@, f, 3)`, even though `k == f * 16 + 3`. A fact triggered by
`slot(v@, f, j)`, such as "a fresh table is all zero", does not fire on `v@[k]`. Naming the word
as the spec accessor makes it fire. Placeholders: a ghost flag `fresh` with "fresh ==> table `f` is
all zero".

| Experiment | Verifier |
|---|---|
| probe `assert(fresh ==> e == 0);` | ✗ unknown |
| off R6 `assert(e == slot(v@, f as nat, 3));` | ✗ postcondition `b ==> !fresh,` |

### `?` on a Result

**R7 · `let a = self.f()?;`** changes the **goal list**: each `?` is a return point. When `f`
returns `Err`, the caller returns that `Err` at once, and its `ensures` must follow there from
`f`'s `ensures` about the `Err` case. So the callee's `Err` clause is what the caller stands on.
Placeholders: a `Pool` whose `take` fails only on an empty list, and `take_two`, which promises
`Err` only with fewer than 2 spares.

| Experiment | Verifier |
|---|---|
| off R7 `r is Err ==> old(self).free.len() == 0,` | ✗ postcondition `let a = self.r7_take()?;` · ✗ postcondition `let b = self.r7_take()?;` |

In the exercise `descend`'s `OutOfFrames` arm, `old(self).free.len() < missing(..)`, follows from
`next_table`'s `Err` clause (the entry is not present and `old(self).free.len() == 0`) and its
"fresh: the entry was not present, and exactly one frame is popped". A fresh table is all zero
(R1), so every level below a fresh table allocates too, and the frames used so far plus the
missing ones add up to `missing(..)` of the old memory.

### Worked combination

**W2 · R6 + R1:** "unchanged, or fresh and all zero". A valid word read at slot 5 of table `f`
rules out the fresh branch, so memory is unchanged.

| Experiment | Verifier |
|---|---|
| off W2 `assert(m1[k] == slot(m1, f, 5));` | ✗ postcondition `m1 == m0,` |
| off W2 `assert(0u64 & 1u64 == 0u64) by (bit_vector);` | ✗ postcondition `m1 == m0,` |

In `descend`, a present `e2` at L2 rules out a fresh L2 table, so the L3 call changed nothing; then
its entry `(n3, i3)` was present before, which rules out a fresh L3 table, so the L4 call changed
nothing either. The verifier does this chain by itself once `assert(e2 == ent(self.mem@, n2 as nat, i2 as nat));`
names the word and R1's zero fact is known. Without the naming assert, `descend` runs out of
resources ("Resource limit (rlimit) exceeded"): the verifier searches for the missing link. The
index bridges: without the L4 one, "postcondition not satisfied" on `match r` and "Resource limit
(rlimit) exceeded"; without the L3 one, "precondition not satisfied" on `i < 512,` at
`let n2 = self.next_table(n3, i3, Ghost(3))?;`; without the L2 one, only "Resource limit (rlimit)
exceeded".

## Part 4 · `map_4k`

Statement: the frozen spec. With the milestones, the body is short: `descend(va, Ghost(pa as nat / 4096))?`,
the L1 index bridge, the read, `AlreadyMapped` on a present entry (with R1's zero fact: a fresh L1
table is all zero, so `descend` changed nothing; without it, "postcondition not satisfied" on the
`match r` clause), the leaf `pa | 5 | wb | xb` with one `bit_vector` fact, the write (R5's
`let ghost pre`), and `lemma_leaf`. Without the L1 bridge: "possible arithmetic
underflow/overflow" on `let k = t * 512 + i1;` and "precondition not satisfied" at the read. Without the `lemma_leaf` call: "postcondition not
satisfied" on `final(self).wf(),` and "Resource limit (rlimit) exceeded". The frame, free-list and
count clauses need nothing more: `descend` gives them for the tables, and `lemma_leaf`'s last two
`ensures` add the leaf slot.

The leaf's `bit_vector` fact lists what `lemma_leaf` and the `Ok` arm need: P set, RW `== w`, US
set, NX `== !x`, and the frame `== pa / 0x1000`. It sees only its own `requires`, so `wb` and `xb`
are restated there, with `u64` suffixes on the literals inside the if-expressions
(`wb == if w { 2u64 } else { 0u64 }`). Without the fact: "precondition not satisfied" at the
`lemma_leaf` call, on `pte_present(e),`, and "postcondition not satisfied" on the `match r` clause.

## Traps

- **The word 0 is not "obviously" non-present** (R1). `0u64 & 1u64` is an uninterpreted term
  outside `bit_vector`. Every proof that a fresh table yields `None`, or that a present entry was
  not read from a fresh table, needs the one-line `bit_vector` fact.
- **The exact usize cast** (M145 R3). Before the first read in `next_table`,
  `assert(k < self.mem.len());` makes `k as usize` exact: `wf` bounds `mem@.len()` by `2^49`, more
  than a 32-bit `usize` holds. Without it `next_table`'s `match r` clause fails. In `descend` and
  `map_4k` the later reads need no assert: `next_table`'s `ensures` mention `self.mem.len()`, the
  `Vec`'s `usize` length.
- **`AlreadyMapped` promises no change at all.** Allocate only below a non-present entry, then
  prove that a present entry further down means nothing was allocated (Part 3). Returning
  `AlreadyMapped` after making a table fails the `match r` clause.
- **`OutOfFrames` is not a free pass.** Its arm says `free.len() < missing(..)`: fewer frames
  were free than the walk lacks tables. So an always-fail stub does not verify, nor a refusal
  "fewer than 3 free" up front (the tables may already exist). Check `self.free.len() == 0` in
  `next_table` before popping, and return before changing anything.
- **Write nothing else.** The frame clause allows changes only to entries that `va`'s walk reads
  and that were not present: no data page, no kernel-half entry, no other table, no present entry
  overwritten. The free-list clauses forbid dropping a frame or linking a frame that was not free.
- **Old facts fire on old terms** (R4, R6). After a write, a fact about `pre.mem@` needs an
  `ent(pre.mem@, ..)` term; after a read, a fact about `ent(mem, ..)` needs the word named as an
  `ent(..)`.
- **Split the proof** (R5). `lemma_install` and `lemma_leaf` are separate lemmas, and `descend`
  is separate from `map_4k`, because each piece alone stays under the strict `--rlimit 5`, while one
  big function does not. For the same reason the same-page fact is its own lemma (Part 2).
- **The view equation needs no `=~=`.** `==` between `IMap`s in an `ensures` is proved entry by
  entry; what it needs is the pointwise `assert forall` over `vpn`.
- **The leaf's permission is its own** only because of `permissive_upper`: every upper entry
  contributes RW = US = 1, NX = 0 to the AND. New links must keep it: `(n << 12) | 7` sets P, RW
  and US and leaves NX and PS 0.
- **Literals in a `bit_vector` assert need the `u64` suffix**, also inside an if-expression in its
  `requires` (otherwise "type annotations needed").
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| the word 0 is not present | `assert(0u64 & 1u64 == 0u64) by (bit_vector);` | R1 |
| every entry of the memory after one write | `assert forall\|f: nat, j: nat\| j < 512 implies #[trigger] ent(post.mem@, f, j) == if f == t && j == i { e } else { ent(pre.mem@, f, j) } by {}` | R2 |
| record a new table's level | `proof { self.lvl@ = self.lvl@.insert(n as nat, (l - 1) as nat); }` | R3 |
| a fact about the old memory after a write | mention the old term: `assert(ent(pre.mem@, n as nat, j) == 0);` | R4 |
| name the state, change it, prove it good | `let ghost pre = *self;` … `proof { PageTable::lemma(pre, *self, ..); }` | R5 |
| make a fact about `ent(..)` fire on a word read | `assert(e2 == ent(self.mem@, n2 as nat, i2 as nat));` | R6 |
| pass an error up | `let n = self.next_table(..)?;` with an `Err` clause in the callee's `ensures` | R7 |
| a link to table `n` (P, RW, US) | `(n << 12) \| 7`, with a `bit_vector` fact `requires link == (n << 12u64) \| 7u64, n < 0x100_0000_0000u64` | E113 |
| a 4 KiB leaf | `pa \| 5 \| wb \| xb` with `wb`, `xb` from if-expressions, restated in the fact's `requires` | E113 |
| two pages with the same four indices are one page | a lemma `same_page(a, b)`, proved by one `bit_vector` assert with the four index equalities on `u64` in its `requires`, called in the tree case | Part 2 |
| an exact read before the first `mem[k as usize]` | `assert(k < self.mem.len());` | M145 R3 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
