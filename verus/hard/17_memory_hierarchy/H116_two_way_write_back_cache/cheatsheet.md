# H116 · Two-way write-back cache with flush: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: structs and `impl` blocks, `&mut self` methods with
`old(self)`/`final(self)` in the `ensures`, `Vec`, its view `v@`, `v.set(i, x)` and `vec![x; n]`,
`spec fn`, `proof fn`, `for` loops with invariants, `forall` with `#[trigger]`.
M207 (*Write-back direct-mapped cache refines memory*): a view over a struct, a `well_formed` kept
by every operation, the clean-line clause, and what a caller knows after a `&mut self` call (only
the callee's `ensures`). **New here:** writing the invariant yourself; a range conjunct on stored
values; the distinct-tags clause of a set-associative cache and how to instantiate it; re-proving a
`forall` clause after a `set` with `assert forall … implies … by`; `=~=` for a Seq equality that
sits inside a spec fn body; a loop of `&mut self` calls with a "done so far" invariant and frame
invariants.

Symbols: a word address `a` is below 256. `set_of(a) = a % 8` is the set it maps to, and
`tag_of(a) = a / 8` (below 32) the tag that tells apart the 32 addresses of one set, so
`a == tag_of(a) * 8 + set_of(a)`. Way `w < 2` of set `s` is slot `slot(s, w) = 2 * s + w` of the
16-entry Vecs `valid`, `dirty`, `tags`, `data`; the line in slot `i` copies the word at its home
`home(i) = tags[i] * 8 + i / 2`. `lru[s]` names the least recently used way of set `s`:
`victim(s)` is 1 when `lru[s]` holds, else 0. `hits(a, w)`: way `w` of `a`'s set is valid with
`a`'s tag. `missed(a)`: neither way hits `a`; `way(a)`: the way that hits `a`, or `victim(s)` on
a miss. `view()` is the memory the CPU sees (way 0 first, then way 1, then `mem`). **Refines
memory**: every operation changes `view()` exactly as a plain memory would. **Write-back**: a
write changes only the cache line and marks it dirty; `mem` catches up when the line is evicted
or flushed. `placed`'s last clause enforces this: `mem` changes only on a miss whose victim is
valid and dirty, by storing that victim's word at its address. **Write-allocate**: a write to a
missing address first brings it into the cache.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H116` checks that.
To try a step of the exercise, copy `problem.rs`, edit the copy and run `tools/check-file <copy>`.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied, on `final(self).well_formed()` | one of your conjuncts is not re-established; the ✘ in the tree names it | the step that re-proves it: an `assert forall` (R4), or the missing `set` (marking a line dirty or clean) |
| postcondition not satisfied, on a `view()` clause | the CPU would see a different memory: a dropped line was not clean, or the other way still holds the same address | write back before overwriting; the clean-line clause (R2) and the distinct-tags clause (R3) |
| postcondition not satisfied, on `placed(..)`, ✘ on a `@ == …update(j, …)` frame | a Seq equality inside a spec fn body is not proved element by element | `assert(x@ =~= y@.update(j, x@[j]));` first (R5) |
| postcondition not satisfied, on `placed(..)`, ✘ on its `mem.view() == if … missed …` clause | `mem` changed where a write-back cache leaves it alone: `write` also stored to `mem` (write-through) | store only into the line and mark it dirty; `mem` changes only in `write_back` |
| precondition not satisfied, at `v[i]` or `v.set(i, x)` | `i < v.len()` is not known: a length or a range conjunct is missing from your invariant | R1 |
| precondition not satisfied, at a `&mut self` call | the callee's `requires` (usually `well_formed`) is not known there; in a loop, it must be in the invariant | R6 |
| possible arithmetic underflow/overflow, at `(self.tags[i] as usize) * 8` | the stored tag has no known bound | a range conjunct (R1) |
| assertion failed, on an `assert forall` | the block does not prove the clause for an arbitrary `j` | the lemma call for the case that collides (R4) |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the trees Verus writes `final(self)` as `mut_ref_future(old(self))` and `old(self)` as
`mut_ref_current(old(self))`, `v[k]` as `v.view().index(k)`, a cast `b as usize` as
`clip(usize, b)`, and a failed `==` between two Seqs as `=~=`.

---

The parts follow the order of HINTS H1: the invariant, the constructor, the milestones, then the
operations built on them.

## Part 1 · `well_formed`

Statement: you write the struct's invariant. `new` must establish it, and `read`, `write` and
`flush_all` require it and must keep it. It has to be strong enough for their `ensures`: lengths
and ranges for every index, and enough about the lines that dropping, overwriting and flushing
them never changes `view()`.

### What an invariant gives the operations

**R1 · the conjuncts of an invariant you write** change the **context** of every fn that requires
it: they are all it knows about the struct. A length conjunct makes reads at an index in range. A
range conjunct on the *values* stored in one Vec makes them usable as an index into another (in
the exercise, a stored tag becomes part of a `mem` address). Placeholders: `page: Vec<u64>` (4
entries, each a page number) and `book: Vec<u64>` (32 pages).

| Experiment | Verifier |
|---|---|
| off R1 `&&& self.page.len() == 4` | ✗ precondition `self.book[self.page[k] as usize]` |
| off R1 `&&& forall\|k: int\| 0 <= k < 4 ==> #[trigger] self.page[k] < 32` | ✗ precondition `self.book[self.page[k] as usize]` · ✗ postcondition `r == self.book[self.page[k as int] as int]` |

**R2 · a clause "every entry that is not excused equals its backing copy"** changes the
**context** of an operation that *drops* an entry: what the reader saw equals what it will see,
so the view does not change. The excuse (`edited` in the guide, `dirty` in the exercise) marks the
entries the clause says nothing about; those must be copied back before they are dropped. M207
gave you this clause; here you write it. Placeholders: one tray with `used`, `edited`, `page`,
`text` over a 32-page `book`.

| Experiment | Verifier |
|---|---|
| off R2 `&&& self.used && !self.edited ==> self.text == self.book[self.page as int]` | ✗ postcondition `final(self).r2_seen() == old(self).r2_seen()` · ✘ `(mut_ref_future(old(self))).r2_seen() =~= (mut_ref_current(old(self))).r2_seen()` |

The fourth kind of conjunct, the distinct-tags clause, is new with associativity: the view looks
at way 0 before way 1, so if both ways held the same tag, way 1's copy would be hidden and could
be stale. Dropping way 0 (a clean line, which R2 allows) would then show the stale copy. Write it
as a `forall` over the set `s`, with the two slots as `slot(s, 0)` and `slot(s, 1)`. Part 3 shows
how to use it.

## Part 2 · `new`

Statement: from `mem` with 256 words, build a cache that satisfies your invariant, keeps `mem`
itself as its `mem` field, has no valid line, and whose view is `mem`. No new entry: a struct literal with `vec![x; n]` at the lengths of R1's conjuncts.
With no line valid, the view is `mem`, and every clause about valid lines holds vacuously.

## Part 3 · `lemma_one_home` (milestone)

Statement: two valid slots with the same home are the same slot. This is the distinct-tags clause
turned into the form the other proofs need.

### Instantiating a quantified clause

**R3 · `assert(v[lane(r, 0)] != v[lane(r, 1)]);`** changes the **context**: it instantiates a
quantified clause at one value `r`. A `forall` is used only where a term matching its trigger
appears. The trigger is `v[lane(r, 0)]`; the facts mention `v[i]` and `v[j]`, equal values but not
that shape, so the clause stays unused until a line mentions it. In the exercise the same happens
with `tags[slot(s, 0)]` against `tags[i]`. Placeholders: `v: Seq<u64>` of 16 entries in two lanes
of 8, `lane(r, k) = r + 8 * k`, and `apart(v)`: the two lanes of a row differ.

| Experiment | Verifier |
|---|---|
| probe `assert(false);` | ✗ unknown |
| off R3 `assert(v[lane(i % 8, 0)] != v[lane(i % 8, 1)]);` | ✗ postcondition `i == j` |

The probe sits before the step: there, the contradiction (`i != j`, same row, same value) is not
yet known.

## Part 4 · `write_back` (milestone)

Statement: make slot `i` not dirty; if it was valid and dirty, copy its word to `mem` at its home
first (the `mem@` clause says exactly that; `Vec::set`'s `ensures` prove it). The view, `valid`,
`tags`, `data` and `lru` do not change, and `dirty` changes only at `i`.

### Re-proving a forall clause after a `set`

**R4 · `assert forall|j| R(j) implies Q(j) by { … }`** changes the **context**: after a `set` that
moved a backing word, it re-proves a `forall` clause for every `j` at once. Inside the block `j`
is arbitrary and `R(j)` is known. Split on whether `j`'s backing word is the one that moved, and in
that case call the lemma that rules a collision out. `old(self)` passes the state before the
`set`, where the invariant still held. Placeholders: a board of 16 entries `key`/`val` backed by a
64-word `store`, with `val[i] == store[key[i]]` and keys in distinct lanes (R3's `apart`).

| Experiment | Verifier |
|---|---|
| off R4 `r3_same_row(old(self).key@, i as int, j);` | ✗ assertion `assert forall\|j: int\| 0 <= j < 16 implies` |

## Part 5 · `allocate` (milestone)

Statement: make `a` hit, and return the way `way(a)`: the way that already hits, or on a miss
the victim. The view does not change, only the slot of that way changes (clean after a miss),
and `mem` changes only by writing back a dirty victim, which is what `placed` needs later. No new entry: write the
victim back with `write_back` (as in M207, you then know only its `ensures`), then load `a`. The
view stays the same because of R2 (the evicted line is now clean) and the distinct-tags clause
(the other way does not hold the evicted address).

## Part 6 · `read`

Statement: return `view[a]` with the view unchanged, and end with `placed`: `a` in the way that
hit or in the old victim, the LRU bit pointing at the other way, `mem` changed only by the
victim's write-back, nothing else changed. The line keeps its dirty bit on a hit and is clean on
a miss (both from `allocate`'s `ensures`). No new
entry: `allocate`, one `lru.set`, one read of `data`.

## Part 7 · `write`

Statement: the view becomes `view[a := v]`, the line holding `a` is dirty, and `placed` holds.
`mem` is not written: a hit leaves it alone, and a miss changes it only through `allocate`.

### A Seq equality inside a spec fn

**R5 · `assert(x =~= y.update(j, x[j]));`** changes the **context**. A Seq `==` written directly in
an `ensures` or `assert` is proved element by element. The same `==` inside the body of a spec fn
(`only_at` in the guide, `placed` in the exercise) is not: there it is plain equality, which the
solver cannot prove for two Seqs built in different ways. The `=~=` assert compares them element
by element first, and then the spec fn's `==` is known. Placeholders: `v: &mut Vec<u64>`, an
index `j`, and `only_at(x, y, j)`: `x` is `y` with at most entry `j` changed.

| Experiment | Verifier |
|---|---|
| probe `assert(v@ == old(v)@.update(j as int, v@[j as int]));` | ✓ known |
| off R5 `assert(v@ =~= old(v)@.update(j as int, v@[j as int]));` | ✗ postcondition `only_at(final(v)@, old(v)@, j as int)` |

The probe passes because its `==` is written in the assert itself, so it works like the step.

## Part 8 · `flush_all`

Statement: copy every dirty line back. Afterwards `mem` equals the old view, no slot is dirty,
and the view, `valid`, `tags`, `data` and `lru` are unchanged.

### A loop of `&mut self` calls

**R6 · a loop whose body calls a `&mut self` fn** changes the **goal list**: after each call only
the callee's `ensures` are known, so the invariant carries what the loop has achieved so far
("entries below `i` are done", which the callee's `ensures` extend by one) and every field the
postcondition says is unchanged (a frame invariant, `field == old(self).field`). Placeholders: a
row of 8 lamps, `lit` and `color`, and `r6_off(i)`, which turns lamp `i` off.

| Experiment | Verifier |
|---|---|
| off R6 `self.color == old(self).color,` | ✗ postcondition `final(self).color == old(self).color` · ✘ `(mut_ref_future(old(self))).color == (mut_ref_current(old(self))).color` |
| off R6 `forall\|j: int\| 0 <= j < i ==> !#[trigger] self.lit[j],` | ✗ postcondition `forall\|j: int\| 0 <= j < 8 ==> !#[trigger] final(self).lit[j]` · ✘ `!((mut_ref_future(old(self))).lit.view().index(j))` |
| probe `assert(!self.lit[i as int]);` | ✓ known |

In the exercise the invariant also keeps `self.well_formed()` (the callee's `requires`) and
`self.view() == old(self).view()`. After the loop, `mem@ == old(self).view()` needs no extra
line: with no slot dirty, your clean-line clause says every valid line equals `mem`.

## Traps

- **`true` is not an invariant you can use, and `false` cannot be established.** `new` must prove
  your `well_formed`, and every operation must re-prove it, so it has to be true of real caches
  and strong enough for the `ensures`.
- **Without the distinct-tags clause the view can change on an eviction.** With the same tag in
  both ways, evicting way 0 uncovers way 1's copy, which may differ from `mem`. The failure shows
  as "postcondition not satisfied" on `allocate`'s view clause.
- **A quantified clause needs its trigger term** (R3). `tags[i]` does not match a trigger written
  `tags[slot(s, 0)]`: assert the clause at `s = i / 2` with the same terms.
- **Pass `old(self)` to a lemma that requires `well_formed`** (R4). After `mem.set` the current
  state does not satisfy it yet; that is what you are proving.
- **Write back before you overwrite.** A dirty line's word exists nowhere else.
- **Do not write through.** Storing `v` into `mem` as well as the line also keeps the view
  right, but `placed`'s `mem` clause rejects it: a write-back cache touches `mem` only when a
  dirty line leaves.
- **`placed` needs `=~=`** after `write`'s two `set`s (R5). `read` does not, because it changes no
  Vec that `placed` compares except `lru`, whose frame is proved directly.
- **A `u64` cast to `usize` is exact only when the value is known to fit.** `(a % 8) as usize` is
  fine; `self.tags[i] as usize` relies on your tag range (R1).
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| index bounds inside the operations | length conjuncts in `well_formed` | R1 |
| a stored value used as an index | a range conjunct `forall\|i\| … ==> #[trigger] self.x[i] < N` | R1 |
| drop a line without changing the view | a clean-line clause, excused by `dirty` | R2 |
| use a `forall` whose trigger is `x[f(s, 0)]` | `assert(x[f(s, 0)] != x[f(s, 1)]);` at the value you need | R3 |
| re-prove a `forall` clause after `v.set(k, …)` | `assert forall\|j\| R(j) implies Q(j) by { if hit(j) { lemma(old(self), …); } }` | R4 |
| a spec fn that says `x == y.update(j, x[j])` | `assert(x =~= y.update(j, x[j]));` first | R5 |
| a loop of `&mut self` calls | invariant: requires of the callee, "done below `i`", `field == old(self).field` | R6 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
