# H082 · Buddy allocator: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there, and **Wn**
is **wn_…**. Toggle its step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `while` loops with `invariant` and
`decreases`, `Vec` and its view `v@`, `spec fn`, `proof fn`, `Option`; `&mut self` with `old(self)`
and `final(self)`; a struct with a `Ghost` field, a `wf()` predicate and ghost updates in
`proof { }` (E115, M153); `Map`, `choose` and `assert forall … implies … by` (H024); vstd's `pow2`
and `lemma_u64_shl_is_mul` (M154). **New here:** `% pow2(k)` with a variable `k` through a table
lemma, witnesses re-indexed after `Seq::remove`/`Seq::push`, naming the pair instance the
solver misses, a ghost map that carries the block a loop is working on, `loop` with `ensures`
left by `break`, and firing a `forall` over a map's keys.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H082` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the end does not imply that clause; for `pool_ok(…)` the ✔/✘ tree marks the conjunct | in a milestone: the witness (R4) or the pair instance (R5) for that conjunct; in a method: the milestone call |
| assertion failed on an `assert forall … implies B by { … }` (pointing at `B`) | inside the block, `B` was not proved for the arbitrary variables | the instance the old quantifier misses (R5), a witness (R4), or `lemma_buddy` at the bound variable |
| invariant not satisfied before loop | the invariant is false on entry | the given `lemma_take` call before the loop, the shift lemma (R2), or the `=~=` that puts the map in the invariant's form (R6) |
| invariant not satisfied at end of loop body | one pass does not give the invariant back | the milestone call for that pass (lemma_split, lemma_merge), or the `=~=` after the ghost update (R6) |
| loop invariant not satisfied … at this loop exit | at that `break`, a loop `ensures` (or invariant) clause is not known | the fact the break was taken for, proved before the `break` (R7) |
| precondition not satisfied on a lemma call | its `requires` fail for the arguments; the ✘ under `failed precondition` names the clause | call it on the snapshot taken before the change (R3, W2), or establish the clause first (R8) |
| possible arithmetic underflow/overflow on `c - m` or `b + m` | the bound comes from a fact not yet known | call `lemma_buddy` (for `c - m`) or `lemma_split` (for `b + m`) first |
| possible division by zero on `c % (m + m)` | `m > 0` is not known | `lemma_pow2_pos(j as nat)` with `m == pow2(j)` |
| function body check: Resource limit (rlimit) exceeded | the solver gave up on that function | split it into lemmas; for `%` facts, branch on `k` so that every divisor is a literal (as the given helpers do) |

In the trees Verus writes `v.len()` as `spec_vec_len(v)`, `s[i]` as `s.index(i)`,
`m.contains_key(k)` as `m.dom().to_iset().contains(k)`, `e as nat` as `clip(nat, e)`, and
`final(self)` as `mut_ref_future(old(self))`.

---

## Part 1 · `alloc` (milestone `lemma_split`; given: `lemma_buddy`, `find_smallest`, `lemma_take`)

Statement: the pool is 16 frames. A block `(b, k)` is the `2^k` frames `b .. b + 2^k - 1`;
`block_ok(b, k)` says `k <= 4`, `aligned(b, k)` (`b % pow2(k) == 0`) and `b + pow2(k) <= 16`.
`free: Vec<(u64, u64)>` lists the free blocks as (start, order), and the ghost map `alloc` sends
the start of each allocated block to its order. The frozen `pool_ok(free@, alloc@)` says: every
block, free or allocated, is `block_ok`; any two are `apart` (`b + 2^k <= c || c + 2^j <= b`); every
frame `f < 16` is `covered` (within a free block or an allocated one); and no two free blocks of
one order are buddies (`buddy(b, k)` is `b + 2^k` when `b` is aligned at `k + 1`, else `b - 2^k`).
`alloc(k)` returns `Some(b)` with `b` aligned at `k`, `b` not allocated before and
`alloc' == alloc.insert(b, k)`, or `None` only when every free block has order below `k`, changing
nothing. `wf()` holds on return. The given `find_smallest` picks a free block of the smallest
order `>= k`, as Linux's `__rmqueue_smallest` does, so a larger block is split only when needed.

### Arithmetic on pow2

**R1 · a table lemma for `% pow2(k)`** changes the **context**. With a variable `k`, `x % pow2(k)`
means nothing to the solver: it knows no value of `pow2`, and `%` by a term that is not a literal is
opaque. `lemma2_to64()` gives `pow2(0) .. pow2(32)` and `pow2(64)` as literals (33 .. 63 come from
`lemma2_to64_rest`), and a lemma whose `ensures` read
`k == 2 ==> pow2(k) == 4 && x % pow2(k) == x % 4` (one line per small `k`) turns every alignment
fact into `%` by a literal, which is linear arithmetic. Call the table at every `(x, k)` whose `%`
the proof mentions: `(b, k)`, `(b, k + 1)`, `(b + pow2(k), k)`, … . Placeholders: `x: nat`,
`1 <= k <= 2`.

| Experiment | Verifier |
|---|---|
| off R1 `lemma2_to64();` | ✗ postcondition `k == 2 ==> pow2(k) == 4 && x % pow2(k) == x % 4,` · ✗ postcondition `k == 1 ==> pow2(k) == 2 && x % pow2(k) == x % 2,` · ✘ `pow2(old(k)) == 2` · ✘ `pow2(old(k)) == 4` |
| probe `assert(x % 2 == 0);` | ✗ unknown |
| off R1 `r1_table(x, k);` | ✗ postcondition `x % 2 == 0,` |

The probe sits before the table call: from `x % pow2(k) == 0` alone, `x % 2 == 0` is not known.
In the exercise the GIVEN block holds this table for `k` from 0 to 4 (`lemma_mod_table`), and
`lemma_buddy` on top of two helpers: `lemma_halves` (the halves of an aligned order-`(k+1)` block)
and `lemma_upper` (an order-`k` block that is not `(k+1)`-aligned sits `2^k` above one). You call
the table yourself only once, in `lemma_release` at `j == 4`, for `pow2(4) == 16`. `lemma_split`
and `lemma_merge` need no table call: `lemma_halves` and `lemma_buddy` already give every
alignment fact they use and `pow2(k + 1) == 2 * pow2(k)` (the solution calls only those two
there). An extra table call is harmless.

**R2 · `lemma_u64_shl_is_mul(1u64, k)`** changes the **context**: `1u64 << k == 1 * pow2(k)`.
Exec `<<` has no arithmetic meaning without it. Its `requires` is that the product fits in `u64`;
in the exercise `b + pow2(k) <= 16` (from `block_ok`) gives that. In `alloc` no
`assert(block_ok(…))` is needed before the call (measured): the removed entry is the snapshot's
`s[i]`, and that term fires the `block_ok` clause of `pool_ok(s, …)`. Placeholders: `k: u64` with
`pow2(k as nat) <= 128`.

| Experiment | Verifier |
|---|---|
| off R2 `lemma_u64_shl_is_mul(1u64, k);` | ✗ postcondition `m == pow2(k as nat),` |

### Taking an entry out of the free list

**R3 · `let x = v.remove(i);`** changes the **context**: `v@` is the old `v@.remove(i)` (entries
after `i` move down by one), and `x` is the old `v@[i]`. A milestone about the list before the
change (`lemma_take`, `lemma_merge`) must get that list, so take a snapshot first:
`let ghost s = v@;`. Placeholders: `v: &mut Vec<u64>`, `i < v.len()`.

| Experiment | Verifier |
|---|---|
| probe `assert(i + 1 < s.len() ==> v@[i as int] == s[i + 1]);` | ✓ known |
| probe `assert(v@.len() == s.len() - 1);` | ✓ known |

**R4 · a witness re-indexed after a remove or a push** changes the **context**. A goal
`exists|i| … s2[i] …` (`covered(fr2, al2, f)`, or `on_shelf` in the guide) is proved only from a term
`s2[w]` already around: the trigger. Name the old index with `choose`, then state the entry at its
new place: after `s.remove(i0)`, below `i0` it stayed (`s2[i] == s[i]`), above it moved down
(`s2[i - 1] == s[i]`); after `s.push(x)` it stayed, and the new entry is at `s.len()`.
Going the other way, from a new index `x` of `s2 = s.remove(i0)` to the old one, one line per
bound variable does both cases: `let ox = if x < i0 { x } else { x + 1 };`, after which `s2[x]`
is `s[ox]` (`assert(s2[x] == s[ox]);` states it; the solution's `lemma_merge` needs only the
`let`, since its next lines mention `s[ox]`). This is the neat form for pairs.
Placeholders: `s: Seq<u64>`, `i0`, a ticket `t` on the shelf that is not `s[i0]`.

| Experiment | Verifier |
|---|---|
| off R4 `assert(s.remove(i0)[i] == s[i]);` | ✗ postcondition `on_shelf(s.remove(i0), t),` |
| off R4 `assert(s.remove(i0)[i - 1] == s[i]);` | ✗ postcondition `on_shelf(s.remove(i0), t),` |

### Pairs after a change

**R5 · naming the instance inside `assert forall|x, y| … implies Q(x, y) by { … }`** changes the
**context**. After a change, the pairs that involve the new block need a fact the old quantifier
gives only at a term it never sees. In `lemma_split` the new free half is not apart from `fr[y]`
by any instance of the free-free clause: it is the old `(b, j)` that was apart from `fr[y]`, a
free-alloc instance at `(y, b)`. Write that instance in the block (`assert(apart(fr[y].0 as nat,
fr[y].1 as nat, b, j));`) and linear arithmetic shrinks it to the half. Placeholders: `s: Seq<int>`
whose entries are pairwise `far` (at least 2 apart), and `c` far from each of them.

| Experiment | Verifier |
|---|---|
| probe `assert(far(s2[i], s2[j]));` | ✗ assertion `assert(far(s2[i], s2[j]));` |
| off R5 `assert(far(s[j], c));` | ✗ assertion `implies far(s2[i], s2[j]) by {` |

In the guide the other order, `far(s[i], c)`, is the quantifier's own trigger and needs no line. In
the exercise each changed block needs its line: `apart(fr[y], b, j)` (split), `apart(fr[y], c, j)`
and `apart(fr[y], bb, j)` (merge: a block apart from both halves is apart from their union),
`apart(b, k, x, al[x])` (the given `lemma_take`). In `lemma_take` and `lemma_merge` one instance pairs a free block
with itself, to show its start is not a key of `al`:
`if al.contains_key(b) { assert(apart(b, k, b, al[b])); }`. That instance is false (a block of size
at least 1 is not apart from itself), so the branch is impossible.

The coalesced clause of `pool_ok` carries `#![trigger fr[i], fr[j]]`. Two shapes prove it. The
solution's: a one-index `assert forall|t: int| #![trigger fr[t]] 0 <= t < n && fr[t].1 == k
implies … by { … }` over the old list, stating what the new entry must not be; the clause for
`fr2` then follows. Or a pair `assert forall|x: int, y: int|` over `fr2` itself, as the clause is
written. For the pair form, copy the trigger: `#![trigger fr2[x], fr2[y]]`. Measured: without it
the proof still verifies, but Verus prints the note "automatically chose triggers for this
expression" with the trigger `fr2[x].1, fr2[y].1` ("low confidence").

### The carried block in the ghost map

**R6 · a ghost map update and its `=~=`** changes the **context**: after
`proof { m.marks@ = m.marks@.insert(0, v); }` the field is that map. Two inserts at one key equal
one insert, but a loop invariant `marks@ == old(m).marks@.insert(0, count)` is compared key by key
only after `assert(a =~= b);`. In the exercise, the block being split (or merged) is kept in
`self.alloc@` as if allocated, at its current order: `self.alloc@ == old(self).alloc@.insert(b, j)`
in the split loop, `… .remove(b).insert(c, j)` in the coalescing loop. Every ghost update there
needs its `=~=`. Placeholders: the `Meter` struct, its ghost `marks`.

| Experiment | Verifier |
|---|---|
| off R6 `assert(m.marks@ =~= old(m).marks@.insert(0, m.count as nat));` | ✗ invariant maintained `m.marks@ == old(m).marks@.insert(0, m.count as nat),` |

**R8 · `assert(m.contains_key(c));`** changes the **context**. A fact
`forall|b| m.contains_key(b) ==> P(b, m[b])` (the `block_ok` clause of `pool_ok`) fires only at a
term `m.contains_key(c)`. When `m` is known only as equal to another map (a loop invariant
`self.alloc@ == ….insert(c, j)`), that term is missing, and so is `P(c, j)`. The assert supplies
it. Placeholders: `m`, `base: Map<nat, nat>`, `m == base.insert(c, j)`.

| Experiment | Verifier |
|---|---|
| off R8 `assert(m.contains_key(c));` | ✗ postcondition `j < 5,` |

### Worked combination

**W1 · R4 at a push:** giving ticket `t` back to the shelf keeps the desk tidy. Every ticket
below 8 needs a witness: `t` at the new index `s.len()`, the others at their old index (they
stayed). The pairs need no line here (the "not out" clause fires on the equality the goal
assumes); in the exercise the pairs are `apart` facts and need R5.

| Experiment | Verifier |
|---|---|
| off W1 `assert(s2[n] == t);` | ✗ assertion `assert forall\|u: nat\| u < 8 implies on_shelf(s2, u) \|\| out2.contains_key(u) by {` |
| off W1 `assert(s2[i] == s[i]);` | ✗ assertion `assert forall\|u: nat\| u < 8 implies on_shelf(s2, u) \|\| out2.contains_key(u) by {` |

`lemma_split` and `lemma_release` have this `covered` block; the given `lemma_take` and
your `lemma_merge` have it with the remove's two cases (R4), where the list shrinks.

## Part 2 · `free` (milestones `lemma_merge`, `lemma_release`)

Statement: `free(b, k)` requires `wf()` and that `alloc` maps `b` to `k`. It must keep `wf()` and
leave `alloc' == alloc.remove(b)`. Because `pool_ok` asks for every frame to be covered and for no
two free buddies, the block cannot just be pushed: while its buddy is free, the two merge into
their parent, one order up, until the buddy is not free or the order is 4 (the whole pool).

### A loop left by break

**R7 · `loop { … break; … }` with `invariant J` and `ensures E`** changes the **goal list**: `J`
and `E` must hold at every `break`, and `J` after each pass that goes round again. After the loop
only `J` and `E` are known, so the reason a `break` was taken goes into `E`. In `free`, the second
`break` is taken when the buddy is not on the list: that is the `ensures` clause
`j < 4 ==> forall|t| … !(self.free@[t] == (buddy(c, j), j))`, which `lemma_release` requires.
Placeholders: `v: &Vec<u64>`, the value `x` searched for.

| Experiment | Verifier |
|---|---|
| off R7 `i < v.len() ==> v@[i as int] == x,` | ✗ postcondition `i < v.len() ==> v@[i as int] == x,` · ✘ `old(v).view().index(i) == old(x)` |

### Worked combination

**W2 · R3 + R7:** hand out the first shelf ticket numbered at least `lo`. The search is a loop
left by break whose `ensures` records what the break found (R7). The lemma about the shelf before
the remove gets the snapshot (R3); called on `v@` after the remove, its `requires` fail.

| Experiment | Verifier |
|---|---|
| off W2 `i < v.len() ==> v@[i as int] >= lo,` | ✗ postcondition `r.0 is Some ==> r.0->0 >= lo && r.1@ == out.insert(r.0->0 as nat, h as nat),` · ✘ `r.0.0 >= old(lo)` |
| off W2 `w2_take(s, out, i as int, h as nat);` | ✗ postcondition `tidy(final(v)@, r.1@),` · ✘ `tidy((mut_ref_future(old(v))).view(), r.1)` |
| probe `proof { w2_take(v@, out, i as int, h as nat); }` | ✗ precondition `tidy(s, out),` · ✘ `tidy(tmp%, out)` |

`free` is W2's shape twice: the coalescing loop is R7's (it also carries `(c, j)` in the ghost map,
R6), and each merge removes the buddy after a snapshot (R3).

## Traps

- **`% pow2(k)` with a variable `k` is opaque** (R1). Without a table no alignment fact
  follows, even for `k` known to be at most 4. The given `lemma_halves` and `lemma_upper` go one
  step further: they branch on `k` and call a lemma whose divisors are literals
  (`lemma_lit0` .. `lemma_lit3`). Measured: the earlier form, four `lemma_mod_table` calls above
  the same branch, depended on where it sat in the file. Below the impl it passed at
  `--rlimit 1`; moved above the impl it hit "Resource limit (rlimit) exceeded" at 10 (it passed
  at 20). With the literal lemmas the solution passes at `--rlimit 1` in either place.
- **Carry the block in the ghost map.** Recording the block being split or merged in
  `self.alloc@` at its current order makes the loop invariant plain `pool_ok`, with no
  "wf except the carried block". The ghost map then has to equal `old(self).alloc@` with that one
  entry changed, which needs a `=~=` after every update (R6).
- **Call a lemma on the list before the change** (R3, W2). After `self.free.remove(i)` the list
  is shorter, and `lemma_take(self.free@, …)` fails its `requires`.
- **Pairs and witnesses are never found for you** (R4, R5). Most of each milestone is
  `assert forall` blocks that name one old instance or one new index.
- **No buddy at order 4.** The pool is one order-4 block, so the coalescing loop stops at `j == 4`
  without a search; `lemma_release` then needs `pow2(4) == 16` (the table) for the coalesced clause.
- **The buddy without bits.** `if c % (m + m) == 0 { c + m } else { c - m }` is `buddy(c, j)` as
  written, with `m == pow2(j)`; `c - m` needs `lemma_buddy`'s `c >= pow2(j)` first, and `%` needs
  `m > 0` (`lemma_pow2_pos`). Linux's `c ^ m` works too, with M154's bit bridge.
- **`free` entries are `u64`, indices are `usize`.** `find_smallest` and `find_block` return `usize`;
  `let (b, big) = self.free.remove(i);` takes the pair apart.
- **A `while` loop left by `break` forgets why it stopped.** Use `loop` with an `ensures` (R7), or a
  helper fn with an early `return` inside a `for` loop.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| alignment facts for a variable order `k <= 4` | the given `lemma_mod_table(x, k)`: a table `k == 2 ==> pow2(k) == 4 && x % pow2(k) == x % 4`, …, body `lemma2_to64();` | R1 |
| `1u64 << k` as a number | `proof { lemma_u64_shl_is_mul(1u64, k); }` (needs `pow2(k)` small) | R2 |
| a lemma about the list before a remove | `let ghost s = self.free@; self.free.remove(i); proof { lemma(s, …); }` | R3 |
| `exists` goal after `s.remove(i0)` | `let w = choose\|w: int\| …; assert(s2[w] == s[w]);` (or `s2[w - 1]` above `i0`) | R4 |
| new index `x` of `s.remove(i0)` back to the old one | `let ox = if x < i0 { x } else { x + 1 };` (then `s2[x] == s[ox]`) | R4 |
| a pair with the new block | `assert forall\|x, y\| … implies apart(…) by { if x == n { assert(apart(fr[y]…, b, j)); } }` | R5 |
| the coalesced clause | one-index `assert forall\|t\| #![trigger fr[t]] …` over the old list, or a pair form over `fr2` with `#![trigger fr2[x], fr2[y]]` | R5 |
| a ghost map that changed at one key | `proof { self.alloc@ = self.alloc@.insert(b as nat, j as nat); assert(self.alloc@ =~= …); }` | R6 |
| a loop that stops for a reason | `loop invariant J ensures J, E decreases … { … break; … }` | R7 |
| `block_ok` of the carried block | `assert(self.alloc@.contains_key(c as nat));` | R8 |
| covered after a push | the new block at index `fr.len()`, old ones at their index | W1 |
| search, then remove with a lemma | R7's loop, then R3's snapshot | W2 |
| the buddy in exec code | `if c % (m + m) == 0 { c + m } else { c - m }` with `m == pow2(j)` | |
| the parent in exec code | `if c < bb { c } else { bb }` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
