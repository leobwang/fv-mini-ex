# H081 · Collapse 512 pages into 2 MiB: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `for` loops with invariants and loop
isolation, `u64`, `Vec` and `v@`, `spec fn`, `proof fn`, `assert forall … implies … by`, `&mut`
with `old`/`final`; the topic's paging model and its walk in exec code (M145: index bridge, exact
`as usize` read, early return, permission AND), a bit_vector fact with `requires` about one new
entry and why `pte_perm` cannot appear in it (M148), and a zeroing loop with "the part written"
and "the rest is untouched" invariants (M150). This folder does not include those guides: the
rows marked *assumed* in the final Cheatsheet table write each of them out as this exercise uses
it. **New here:** a check loop that returns `false`
at the first bad entry (R2) with a masked-word comparison (R1); firing a forall whose trigger is
a named predicate by writing that predicate (R3); restating a fact with the trigger a goal needs
(R4); a witness index for a range (R5); a frame fact asserted once at the level of the goal's
terms (R6); a `Ghost` field update (R7); a per-address lemma turned into a map equality (R8).

**Words.** The model is M145's: *mem* is physical memory as 8-byte words, frame *f* holds table
words `f*512 .. f*512+511`, and `ent(mem, f, i)` is entry *i* of table *f*. *lvl* maps every
page-table frame to its level (4 = the L4 table *cr3*, 1 = an L1 table). A *link* is a present
entry of a level-2..4 table that is not a 2 MiB leaf (`link(mem, lvl, f, i)`): by wf it names a
table one level down. A *leaf* maps memory: a present entry of an L1 table maps one 4 KiB frame,
a present PS = 1 entry of an L2 table maps the 512 frames `frame .. frame + 511`
(`leaf_maps(mem, lvl, f, i, g)`: entry *i* of table *f* is a leaf that maps frame *g*). The add-ons:
*tree* (no two links name the same table), *isolation* (no leaf maps a frame in lvl),
*permissive_upper* (links have RW = 1, US = 1, NX = 0, so the leaf alone decides the
permission) and *free_ok* (each free frame is no table, lies in mem, is all zero, appears once and
is mapped by no leaf). *Uniform* (L1 table *t*): its 512 entries are present, entry *i* names
frame `base + i` with `base % 512 == 0`, and all carry entry 0's permission. The *view* maps each
virtual page number `vpn < 2^35` to `walk(mem, cr3, vpn * 4096)` where that is `Some`.
*Collapsing* (the in-place case of Linux's khugepaged, collapse_pte_mapped_thp: the 512 small
pages already form one aligned 2 MiB block, so nothing is copied) replaces the link to a uniform
*t* by one 2 MiB leaf `h` for `base`: same translations, one TLB entry instead of 512, and *t*
goes back to the free list.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H081` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| "function body check: Resource limit (rlimit) exceeded" on `collapse`, alone | a fact the postconditions need is missing, and the solver searched for it until its budget ran out: the `lemma_huge_entry(g0)` call (without it nothing is known about `g0 \| 0x80`, since `\|` means nothing outside bit_vector), the walk `assert forall` with `lemma_walk_same`, the `lemma_tables_after` call, the `lvl` update or the push | add the missing step (SKELETON steps 3, 5 and 6); do not try to prove the new tables in collapse itself |
| the rlimit error on `collapse` next to "possible arithmetic underflow/overflow" on `let k4 = cr3 * 512 + i4;` | the L4 index's bridge is missing, so `i4 < 512` is unknown | the L4 bit_vector bridge (M145 R1) |
| postcondition not satisfied, on `final(self).wf()`, the tree showing `free_ok(..)` ✘ | the free list's facts about the new memory: "old free frames are still zero" needs the frame fact at the `ent(..)` level | `assert(same_except(..));` before the lemma calls (R6) |
| postcondition not satisfied, on `r is Ok <==> collapsible(..)` at a `return Err(())` | that early return does not show `!collapsible`: the entry read is not known to be the one the spec reads | the index bridge of that level, and `assert(k4 < self.mem.len());` before the first read (M145 R1, R3) |
| precondition not satisfied and possible arithmetic underflow/overflow, both on the read `self.mem[(f3 * 512 + i3) as usize]`, or overflow on `let k2 = f2 * 512 + i2;` and the precondition on the read after it | that level's bridge is missing, so `i3 < 512` (or `i2 < 512`) is unknown | the bit_vector bridge for that level (M145 R1) |
| postcondition not satisfied, on `ok == uniform(mem@, t as nat)` at a `return false` | the bad entry is not written as `ent(mem@, t, i)`, so uniform's forall never meets it | `assert(g == ent(mem@, t as nat, i as nat));` (R2) |
| postcondition not satisfied, on `lemma_walk_same`'s `walk(mem2, cr3, va) == walk(mem, cr3, va)` | the walk may reach a link to `t` through another slot: tree was not fired | mention that link (R3) |
| postcondition not satisfied, on `tree(mem2, lvl.remove(t))`, with assertion failed on the forall `… implies l2.contains_key(pte_frame(#[trigger] ent(mem2, f, i))) && …` | nothing is known about the new tables' links: the facts about them are triggered by `link(mem2, ..)` and were never stated | the first forall of `lemma_tables_after`: every `link(mem2, l2, f, i)` is an old, unchanged link not naming `t` (R3) |
| postcondition not satisfied, on `wf(mem2, cr3, lvl.remove(t))` | the link facts are triggered by `link(..)`, wf's link clause by `ent(..)`: they never meet | the restatement with trigger `ent(mem2, ..)` (R4) |
| assertion failed, on an `assert forall … implies !l2.contains_key(g)` | the 2 MiB leaf's frame g needs the old entry that mapped it | the witness `leaf_maps(mem, lvl, t, (g - base) as nat, g)` (R5) |
| bitvector assertion not satisfied | the bit-vector solver sees only the assert's own `requires`: one is missing, or the fact is false at 64 bits | add the `requires` (M148 R1) |
| "unsupported for bit-vector: expression conversion Ctor(Path(Path(v, ["Perm"])), "Perm", …", pointing at `pte_perm`'s body | `pte_perm` builds a `Perm` struct, and a bit_vector fact may hold only bit-vector terms; the run stops before verifying | compare `pte_rw`, `pte_us` and `pte_nx` one by one inside the fact; `pte_perm(..) == pte_perm(..)` then follows outside it |
| possible arithmetic underflow/overflow on `base + i` in `l1_uniform` | the bound `base < 0x100_0000_0000` is not in the loop's invariant (loop isolation) | restate it there (see the table after W1) |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only; on a large clause such as `wf()` several parts can be marked ✘ when only one is missing |

In the trees `old(x)` is `x` at the start, `mut_ref_current(old(self))` is `old(self)` and
`mut_ref_future(old(self))` is `final(self)`; `v.len()` is `spec_vec_len(v)`.

---

## Part 1 · `collapse` (milestones `l1_uniform`, `zero_frame`, `lemma_huge_entry`, `lemma_walk_same`, `lemma_tables_after`)

Statement: for a 2 MiB-aligned `va < 2^47`, return `Ok` exactly when `collapsible(mem, cr3, va)`:
replace the L2 entry by one present PS = 1 entry for `base` with the table's permission, zero the
L1 table `t`, keep every other word of `mem` (and its length), drop `t` from `lvl` and push it on
`free`. Return `Err` otherwise and change nothing.
Keep `wf()` and the view. The milestones split the proof so that each function stays under the
resource limit: the walk (`lemma_walk_same`) and the tables (`lemma_tables_after`) are the two
real proofs.

### Checking the table (`l1_uniform`)

**R1 · `assert(e & M == e0 & M <==> (bits of e == bits of e0)) by (bit_vector);`** changes the
**context**. One exec comparison of two masked words then decides several flag equalities at once:
`e & M != e0 & M` means some flag differs, `==` that all agree. The ordinary solver knows nothing
about `&`, so without the fact the comparison says nothing about `valid`/`writable`. In the
exercise the mask is RW, US and NX, `0x8000_0000_0000_0006`, against entry 0. Placeholders: toy
entries `e`, `e0`, the mask `3` (valid and writable).

| Experiment | Verifier |
|---|---|
| off R1 `assert(e & 3u64 == e0 & 3u64 <==> (valid(e) == valid(e0) && writable(e) == writable(e0))) by (bit_vector);` | ✗ postcondition `r == (valid(e) == valid(e0) && writable(e) == writable(e0)),` · ✘ `valid(old(e)) == valid(old(e0))` |

**R2 · a check loop that returns `false` at the first bad entry** changes the **goal list**. The
invariant "every entry checked so far is good" (`forall|k| k < i ==> good(slot(mem@, f, k))`)
gives the `true` at the end. Each `return false` must show one bad entry, and that entry is the
term `slot(mem@, f, i)`, the trigger of the ensures' forall; the exec read `mem[k]` is a word, not
that term. `assert(e == slot(mem@, f as nat, i as nat));` writes it, so the counterexample is
found. Placeholders: toy table `f` of 16 entries, the test `valid`.

| Experiment | Verifier |
|---|---|
| off R2 `forall\|k: nat\| k < i ==> valid(#[trigger] slot(mem@, f as nat, k)),` | ✗ postcondition `ok == forall\|i: nat\| i < 16 ==> valid(#[trigger] slot(mem@, f as nat, i)),` · ✘ `valid(slot(old(mem).view(), old(f), i))` |
| off R2 `assert(e == slot(mem@, f as nat, i as nat));` | ✗ postcondition `return false;` · ✘ `ok` |

### Firing the tables' foralls (`lemma_walk_same`, `lemma_tables_after`)

**R3 · `assert(up(mem, tops, f, i));`** changes the **context**: it writes the term `up(..)`, and a
forall whose trigger is `up(..)` fires on it. Facts that say the same thing in other words
(`tops.contains(f)`, `valid(slot(..))`) do not fire it: the trigger is a call that has to appear.
In the exercise `tree` and `permissive_upper` are triggered by `link(..)`: in `lemma_walk_same`,
writing the link the walk takes at L2 makes tree say that its L1 table is not `t`. Placeholders:
`up` for `link`, `single` for `tree`.

| Experiment | Verifier |
|---|---|
| off R3 `assert(up(mem, tops, f, i));` | ✗ postcondition `frame16(slot(mem, f, i)) != frame16(slot(mem, g, j)),` |

**R4 · `assert forall|x| P(x) implies Q(#[trigger] t(x)) by {}` with a new trigger** changes the
**context**. The goal "every valid entry of `m2` names a table in `tabs`" is a forall triggered by
`slot(m2, f, i)`. A fact triggered by `up(m2, ..)` never meets it, even with the same meaning.
Restating the fact with the goal's trigger (an empty `by`) lets the old fact fire. In the exercise:
wf's link clause is triggered by `ent(..)`, while what you know about the new links is triggered
by `link(mem2, ..)`. Placeholders: `tops` (top tables), `tabs` (all tables).

| Experiment | Verifier |
|---|---|
| off R4 `assert forall\|f: nat, i: nat\| up(m2, tops, f, i) implies #[trigger] slot(m2, f, i) == slot(m, f, i) by {}` | ✗ postcondition `forall\|f: nat, i: nat\| tops.contains(f) && i < 16 && valid(#[trigger] slot(m2, f, i)) ==> tabs.contains(frame16(slot(m2, f, i))),` |

**R5 · a witness term** changes the **context**. To use a fact about every entry `k` of table `t`
at the one entry that maps frame `g`, write that entry: `slot(m, t, (g - b) as nat)`. The verifier
never invents the index `g - b` itself; the assert gives the forall its instance, and the rest is
arithmetic. In the exercise the new 2 MiB leaf maps `g` in `base .. base + 511`, and old entry
`g - base` of `t` mapped it: isolation's old fact at that leaf says `g` is no table.
Placeholders: `b` for `base`, a set `s` for `lvl`'s domain.

| Experiment | Verifier |
|---|---|
| probe `assert(!s.contains(g));` | ✗ unknown |
| off R5 `assert(frame16(slot(m, t, (g - b) as nat)) == g);` | ✗ postcondition `!s.contains(g),` |

### The frame, the ghost state and the view (`collapse`)

**R6 · a frame fact at the level of the goal's terms, asserted once,** changes the **context**.
After a write loop, what you know is about words: `m2[k] == m[k]` outside block `z`. A goal about
entries `slot(m2, fs[k], j)` of other tables needs the verifier to unfold `slot` and see that
table `fs[k]` lies outside the block, inside the quantified goal, and it does not. A predicate
that says it per entry (`same16`, `same_except` in the exercise), asserted on its own line, is
proved by itself and then fires on every `slot(m2, ..)`. In the exercise the lemma calls and
the `free_ok` part of `final(self).wf()` (old free frames are still zero) both use it.
Placeholders: `same16(m, m2, z)`, a list `fs` of other frames.

| Experiment | Verifier |
|---|---|
| off R6 `assert(same16(m, m2, z));` | ✗ postcondition `forall\|k: int, j: nat\| 0 <= k < fs.len() && j < 16 ==> #[trigger] slot(m2, fs[k], j) == 0,` |

**R7 · `proof { self.free@ = self.free@.insert(x as nat); }`** changes the **context**. A `Ghost`
field is ghost state: only proof code writes it, and it costs nothing at run time. After the line
`self.free@` is the old set with `x` added, and every other value keeps its membership. A ghost
`Map` field is updated the same way: after `proof { self.tags@ = self.tags@.remove(x as nat); }`,
`x` is no key and every other key keeps its value. The exercise uses the Map form:
`proof { self.lvl@ = self.lvl@.remove(t as nat); }`. Placeholders: `Pool { low, free, tags }`.

| Experiment | Verifier |
|---|---|
| off R7 `proof { self.free@ = self.free@.insert(x as nat); }` | ✗ postcondition `final(self).free@ == old(self).free@.insert(x as nat),` · ✘ `(mut_ref_future(old(self))).free == (mut_ref_current(old(self))).free.insert(old(x))` |
| probe `assert(self.free@.contains(x as nat));` | ✓ known |
| off R7 `proof { self.tags@ = self.tags@.remove(x as nat); }` | ✗ postcondition `final(self).tags@ == old(self).tags@.remove(x as nat),` · ✘ `(mut_ref_future(old(self))).tags == (mut_ref_current(old(self))).tags.remove(old(x))` |
| probe `assert(!self.tags@.contains_key(x as nat));` | ✓ known |

**R8 · `assert forall|a: nat| look(m2, r, a) == look(m, r, a) by { lemma(.., a); }`** changes the
**context**: a lemma about one address, called for an arbitrary `a`, gives the fact for every
address. Then two maps built by `IMap::new` from the two lookups are equal: `==` between maps
written directly in an ensures is proved key by key, and each key's value is known to agree.
In the exercise the lemma is `lemma_walk_same` and the maps are `view(..)`. Placeholders: toy
`look`, the lemma `r8_one` (which needs a bit_vector step of its own).

| Experiment | Verifier |
|---|---|
| off R8 `assert forall\|a: nat\| #[trigger] look(m2, r, a) == look(m, r, a) by { r8_one(m, m2, r, a); }` | ✗ postcondition `== IMap::new(\|a: nat\| a < 0x1_0000 && look(m, r, a) is Some, \|a: nat\| look(m, r, a)->Some_0),` |

### Worked combinations

**W1 · R2 + R1:** every entry of toy table `f` is valid and has entry 0's writable bit. Entry 0
is read before the loop and restated in the invariant (loop isolation); each pass writes the
trigger (R2) and compares masked words (R1).

| Experiment | Verifier |
|---|---|
| off W1 `e0 == slot(mem@, f as nat, 0),` | ✗ postcondition `return false;` · ✘ `writable(slot(old(mem).view(), old(f), 0))` |
| off W1 `assert(e == slot(mem@, f as nat, i as nat));` | ✗ postcondition `return false;` · ✘ `ok` |
| off W1 `assert(e & 2u64 == e0 & 2u64 <==> writable(e) == writable(e0)) by (bit_vector);` | ✗ postcondition `return false;` · ✘ `writable(slot(old(mem).view(), old(f), i))` |

`l1_uniform` adds a third test, the frame: `(g & 0x000F_FFFF_FFFF_F000) >> 12 != base + i`, with
`base` bounded by bit_vector before the loop,
`assert(((g0 & 0x000F_FFFF_FFFF_F000u64) >> 12u64) < 0x100_0000_0000u64) by (bit_vector);`, so
`base + i` cannot overflow, and `base % 512` tested before the loop. W1 restates only `e0`; with
loop isolation the exercise's invariant must restate every fact from before the loop that the
body or the final `true` uses. Measured on the solution, each of these is needed:

| Invariant line left out | Verus says |
|---|---|
| `g0 == ent(mem@, t as nat, 0),` | "postcondition not satisfied" on `ok == uniform(mem@, t as nat)` at the frame test's and the permission test's `return false` |
| `base == pte_frame(g0),` | "postcondition not satisfied" on `ok == uniform(mem@, t as nat)` at the frame test's `return false` |
| `base < 0x100_0000_0000,` | "possible arithmetic underflow/overflow" on `base + i` in the frame test |
| `b == t * 512,` (if you name the row start `b`) | "precondition not satisfied" and "possible arithmetic underflow/overflow" on the read `mem[(b + i) as usize]` |

`base % 512 == 0` need not be restated: after a loop, facts from before it about variables the
loop does not modify are known again (ANNOTATION_EFFECTS, loop isolation), and the final `true`
is after the loop. Restating it is harmless.

**W2 · R3 + R6:** zeroing a toy leaf table that no valid top entry other than `(g, j)` names leaves
every lookup unchanged. The leaf table a lookup reads is named by a valid top entry: the step
writes it as `up(..)` (R3), `single` then says it is not `(g, j)`'s table, and `same16` (R6)
says that table kept its words.

| Experiment | Verifier |
|---|---|
| off W2 `assert(up(m, tops, root, (a / 4096) % 16));` | ✗ postcondition `look(m2, root, a) == look(m, root, a),` · ✘ `look(old(m), old(root), old(a)) is Some` |

The exercise's `lemma_walk_same` is W2 with one more case: the walk that reads the rewritten L2
slot itself. There the old walk went through `t` and the new one stops at `h`, and the two
translations agree: the frame is `base + l1i(va)` against `base` plus the 2 MiB offset (the
arithmetic `l1i(va) * 4096 + va % 4096 == va % 2^21`), and the permission is the same because the
old L2 link had RW = US = 1, NX = 0 (permissive_upper) and every entry of `t` had entry 0's bits.

What you write for that case: nothing. The whole case split is one `if` with no `else`: when the
walk's L4, L3 and L2 entries are present, the L2 entry is not PS, and it is not entry `i2` of
`f2`, assert its link (R3, as in W2). In the reference solution nothing else is written, and it
verifies. The rewritten-slot case needs no link mention for the L4 and L3 entries: both walks
read the same two words there, so their permissions are the same terms on both sides. At L2
the `requires` already contains the term `link(mem, lvl, f2, i2)`, which fires permissive_upper
for that link, and `uniform(mem, t)` gives entry `l1i(va)` of `t`. Extra asserts there (for
example `assert(pte_present(ent(mem, t, l1i(va))));`) are harmless but not needed.

## Traps

- **The usize cast.** `wf` bounds `mem@.len()`, a nat; `k as usize` is exact only once `k` is
  compared with `self.mem.len()`, the Vec's length (a 32-bit usize is possible). One
  `assert(k4 < self.mem.len());` before the first read is enough for every later read (M145 R3).
- **PS at L2 is an Err, not a walk on.** An L2 entry with PS = 1 is already a 2 MiB page:
  collapsible is false there, and `t` would be a data frame.
- **`h` keeps entry 0's other bits.** `g0 | 0x80` sets PS and keeps P, RW, US, NX and the frame;
  `pte_perm` cannot appear in the bit_vector fact (M148 R3), so state RW, US and NX one by one.
  The 2 MiB clause of wf needs `h & 0x1F_F000 == 0`, which follows from `pte_frame(g0) % 512 == 0`.
- **Prove the tables in a lemma.** Inside `collapse` alone, `wf()` of the new state runs out of
  resources. `lemma_tables_after` holds that proof; `free_ok` then needs no step, given R6.
- **The offset fact as its own lemma (robustness).** `l1i(va) * 4096 + va % 4096 ==
  va % 0x20_0000` is true with an empty body. On the default run `lemma_walk_same` verifies
  without it, so deleting the call shows no error. Over the random seeds 0..15
  (`--smt-option smt.random_seed=N`), `lemma_walk_same` without the call exceeded the rlimit on
  4 of 16; with the call, on none. Keep it so a small change elsewhere does not tip the lemma
  over the limit.
- **The rest of mem is part of the spec.** The `Ok` clause says every word outside `t` and the
  L2 slot keeps its value, and `mem`'s length is unchanged. zero_frame's "the rest is untouched"
  ensures and the one `set` give it with no step; a write anywhere else (even to a data frame
  that no table reads) fails it.
- **A trivially true assert mentions nothing.** `assert(x == x)` is simplified away before
  matching, so it fires no trigger. Write a fact that is not trivially true (R5's `== g`).
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| compare several flags at once | `assert(g & M == g0 & M <==> (pte_rw(g) == pte_rw(g0) && …)) by (bit_vector);` then `if g & M != g0 & M { return false; }` | R1 |
| a check loop | `invariant forall\|k: nat\| k < i ==> good(#[trigger] ent(mem@, t, k))`, and `assert(g == ent(mem@, t as nat, i as nat));` before the tests | R2 |
| fire tree or permissive_upper | `assert(link(mem, lvl, f, i));` | R3 |
| a fact the goal's trigger meets | `assert forall\|f, i\| link(mem2, l2, f, i) implies l2.contains_key(pte_frame(#[trigger] ent(mem2, f, i))) && … by {}` | R4 |
| the old entry behind a 2 MiB frame g | `assert(leaf_maps(mem, lvl, t, (g - pte_frame(ent(mem, t, 0))) as nat, g));` | R5 |
| the frame fact once | `assert(same_except(mem0, self.mem@, t as nat, f2 as nat, i2 as nat, h));` | R6 |
| drop a table from the ghost level map | `proof { self.lvl@ = self.lvl@.remove(t as nat); }` | R7 |
| the view unchanged | `assert forall\|va: nat\| #[trigger] walk(self.mem@, cr3 as nat, va) == walk(mem0, cr3 as nat, va) by { lemma_walk_same(…, va); }` | R8 |
| an index bridge, one per level (*assumed*) | `let i4 = (va >> 39) & 0x1ff;` then `assert((va >> 39u64) & 0x1ffu64 == (va / 0x80_0000_0000u64) % 512u64) by (bit_vector);` (L3: `30u64`, `0x4000_0000u64`; L2: `21u64`, `0x20_0000u64`); no `requires` needed | M145 R1 |
| exact `as usize` reads (*assumed*) | `assert(k4 < self.mem.len());` before the first read, `k4 = cr3 * 512 + i4` | M145 R3 |
| an entry's frame bound (*assumed*) | `assert(((g0 & 0x000F_FFFF_FFFF_F000u64) >> 12u64) < 0x100_0000_0000u64) by (bit_vector);` | M145 R2 |
| facts from before a loop, inside it | restate each in the invariant: `g0 == ent(mem@, t as nat, 0)`, `base == pte_frame(g0)`, `base < 0x100_0000_0000` | W1 |
| the 2 MiB entry (*assumed*) | `let h = g0 \| 0x80;` and one bit_vector fact with `requires pte_present(g), pte_frame(g) % 512 == 0`. Inside the fact write P, PS, the frame and each of RW, US, NX of `g \| 0x80u64` against `g` with the decoders (`pte_present`, `pte_ps`, `pte_frame`, `pte_rw`, `pte_us`, `pte_nx`: u64 arguments, the solver unfolds them, `pte_frame`'s `as nat` included), plus `(g \| 0x80u64) & 0x1F_F000u64 == 0`; never `pte_perm` | M148 R1 R3 |
| zero frame t (*assumed*) | M150's loop: `forall\|k\| t * 512 <= k < t * 512 + j ==> mem@[k] == 0` and the rest untouched | M150 R1 R2 |
| a 4 KiB offset as a 2 MiB one (robustness) | a lemma with an empty body: `l1i(va) * 4096 + va % 4096 == va % 0x20_0000`, called in `lemma_walk_same` | |
