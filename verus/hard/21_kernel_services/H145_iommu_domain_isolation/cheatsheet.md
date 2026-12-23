# H145 · IOMMU domains: map, unmap, isolation: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there, and entry
**W1** is `w1_park`. Toggle its step, save, and watch the same errors appear. Generic annotations
are in [`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` and `proof fn` with `requires`/`ensures`, `u64`/`u8`/`usize`,
`Vec` and its view `v@`, `v.set(i, x)`, `spec fn`, `match`, `for` loops with invariants. From
M037: building a `Vec` with a push loop (the length and "every entry pushed so far is right" as
invariants). From M259: `translate` (page number and offset by `/` and `%` by a literal, the
bound test before the index, perm_ok's own `&` form). From E143: the `Errno` enum, and `match`
to tell enum variants apart in exec code. From H107 (if you did it): a struct invariant on
`&mut self`, written by you.
**New here:** writing the invariant of a two-table state yourself; an "at most one mapping"
conjunct and why removal needs it; an `exists` conjunct kept across an update (a witness for the
new entry, `choose` for the old ones, inside one `assert forall`); two-state lemmas called after
the writes; reading and writing a `Vec<Vec<_>>`; a loop around a `&mut self` call whose
invariant is the struct invariant plus frame facts.

**Domain words.** An *IOMMU* sits between devices and memory. Every DMA (a device reading or
writing memory by itself) uses an *IOVA* (I/O virtual address), which the IOMMU translates
through the page table of the device's *domain*. A device whose domain does not map a page
cannot touch it: the access faults. Linux's API: `iommu_map(domain, iova, paddr, size, prot)`,
`iommu_unmap`, `iommu_iova_to_phys`, `iommu_detach_device`. *Isolation* is the reason to have an
IOMMU: a buggy or hostile device must never reach the kernel's memory or another device's
buffers. Linux leaves the "whose frame is this" bookkeeping to its callers; hypervisors such as
pKVM track an owner per page and refuse to map a page the caller does not own (`-EPERM`). This
problem builds that bookkeeping in.

**The model.**

| Name | Meaning |
|---|---|
| `NDEV = 2`, `NPAGES = 16`, `NFRAMES = 32`, `PAGE = 4096` | devices, IOVA pages per domain, physical frames, page size |
| `entry(d, pg)` = `table[d][pg]` | `Some((frame, perms))`: IOVA page `pg` of device `d` maps to `frame` with permission bits `perms`; `None`: unmapped |
| `owner[f]` | `Owner::Kernel` (the kernel's own memory), `Owner::Free`, or `Owner::Dev(d)` (handed to device `d`) |
| `shape()` | 2 tables of 16 entries, 32 owners |
| `safety()` | `shape()`, and every mapped entry of device `d` names a frame `< NFRAMES` owned by `Dev(d)` |
| `perm_ok(perms, write)` | `perms` has `IOMMU_WRITE = 2` for a write, `IOMMU_READ = 1` for a read |
| `translate_spec(d, a, write)` | M259's, per device: `Some(frame * PAGE + a % PAGE)` when `d < NDEV`, page `a / PAGE < NPAGES` is mapped and `perm_ok`; else `None` (a DMA fault) |
| `isolated(d, pa)` | frame `pa / PAGE` is `< NFRAMES` and owned by `Dev(d)` |
| `map_err(dev, pg, frame)` | the frozen error order of `dma_map`: `EINVAL`, then `EEXIST`, then `EPERM`, else `None` |
| `unmap_ok(dev, pg)` | `dev` and `pg` in range and the page mapped |
| `inv()` | yours |

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H145` checks that.
To try a SKELETON checkpoint, copy `problem.rs` (or your solution) to a scratch file, delete the
step, and run `tools/check-file <copy>`: it prints every error in full, where plain `./check` cuts
a long output to its last lines and keeps only the message and location of each earlier error.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the return does not imply that clause | the lemma call (R4), a stronger inv, or a witness (R2) |
| assertion failed, on an `assert forall … implies … by { … }` | the block did not prove the conclusion for an arbitrary `x` | inside the block: the witness assert (R2, R3) |
| precondition not satisfied at a call | the callee's `requires` (often `old(self).inv()`) is not known there | a loop invariant (R6), or the facts before the call |
| precondition not satisfied at `v[i]` or `v[i][j]`, pointing into `std_specs/vec.rs` | an index may be out of range; for `v[i][j]` there is one goal per index | a bound test first, or the `shape()` lengths from inv |
| invariant not satisfied at end of loop body | one pass of the body does not keep that invariant | another invariant it depends on (R6) |
| possible arithmetic underflow/overflow | an exec `+ - *` may leave its type's range | a bound from inv (`frame < NFRAMES`) |
| note: recommendation not met | `s[i]` in spec code where `i < s.len()` is not known; not an error, shown only next to a real one | nothing, or the length in the invariant |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the trees Verus writes `old(self)` as `mut_ref_current(old(self))` and `final(self)` as
`mut_ref_future(old(self))`, `v[k]` as `v.view().index(k)`, and `x == y` between two values of a
datatype as `x =~= y`, with the fields compared one by one underneath.

---

## Part 1 · `inv`

Statement: a `spec fn` of yours. `new` must establish it, `dma_map`, `dma_unmap` and `dma_detach`
must keep it, and every operation must get `safety()` from it. The first try, `inv = safety()`,
is not enough: `dma_unmap` frees a frame, and `safety()` alone does not say that no other entry
still names it. `dma_detach` needs one more fact, an `exists` (R2, R3): which frames can still
be `Dev(dev)` once every page of `dev` is gone?

### At most one

**R5 · an "at most one" fact** changes the **context**: a forall over two positions, "two bays
that hold the same car are the same bay". After emptying one bay, it is what says the car is
parked nowhere else. Placeholders: two `Lot` states `pre`, `post`, bay `(l, b)`, plate `car: u32`.

| Experiment | Verifier |
|---|---|
| off R5 `forall\|l1: int, b1: int, l2: int, b2: int\| 0 <= l1 < 2 && 0 <= b1 < 4 && 0 <= l2 < 2 && 0 <= b2 < 4 && #[trigger] pre.at(l1, b1) == Some(car) && #[trigger] pre.at(l2, b2) == Some(car) ==> l1 == l2 && b1 == b2,` | ✗ postcondition `!post.parked(car)` |

The two marked terms form one trigger (ANNOTATION_EFFECTS, Quantifiers): the fact is used for
every pair of positions the proof mentions.

## Part 2 · `new`

Statement: no page mapped; frame `f` is `Kernel` when `reserved[f]`, else `Free`. Two push loops
(M037): one in the milestone `empty_table()`, one for `owner`. `table` is a new `Vec` with two
pushes of `empty_table()`. Nothing is mapped and no frame is `Dev(_)`, so inv holds with no proof
text once the loops' invariants give the contents.

## Part 3 · `dma_map`

Statement: errors in `map_err`'s order (`EINVAL`, `EEXIST`, `EPERM`), nothing changed on an error;
otherwise the entry `(dev, pg)` becomes `Some((frame, perm))` and `owner[frame]` becomes
`Dev(dev)`.

### Two indexes

**R1 · `v[i][j]` and `v[i].set(j, x)` on a `Vec<Vec<T>>`** change the **context**. The read adds
one bound goal per index (`i < v.len()`, `j < v[i].len()`). After the set, row `i`'s view is the
old one updated at `j`, every other row is unchanged, and so is every length. Placeholders: the
lot's `bays: Vec<Vec<Option<u32>>>`, level `l < 2`, bay `b < 4`.

| Experiment | Verifier |
|---|---|
| off R1 `self.bays[l].set(b, Some(car));` | ✗ postcondition `final(self).at(l as int, b as int) == Some(car)` · ✘ `(mut_ref_future(old(self))).at(old(l), old(b)) =~= Some(old(car))` |
| probe `let e = self.bays[l][4];` | ✗ precondition `let e = self.bays[l][4];` |

In the exercise, inv's `shape()` gives both lengths, so `self.table[d][p]` and
`self.table[d].set(p, …)` need only the range tests on `dev` and `pg`.

### Proving and keeping an exists

**R2 · a goal `exists|x| P(x)`** is proved only when a term that matches its trigger, at some `w`
with `P(w)`, is already in the **context**. The verifier does not search. `assert(P(w));` supplies
the term. Placeholders: `lot: Lot`, bay `(l, b)` given by raw indexing `lot.bays@[l]@[b]`, which
is not the trigger term `lot.at(l, b)`.

| Experiment | Verifier |
|---|---|
| off R2 `assert(lot.at(l, b) == Some(car));` | ✗ postcondition `lot.parked(car)` |

**R3 · `assert forall|x| R(x) implies Q(x) by { let w = choose|w| P(w); … }`** changes the
**context**: it proves `Q(x)` for an arbitrary `x`, after which the forall is known. When `Q` is an
exists that held before an update, `choose` names the old witness, and one assert says the update
left it alone: that is R2's witness for the new state. Placeholders: `pre`, `post`, bay `(l, b)`
empty in `pre`, every other bay the same.

| Experiment | Verifier |
|---|---|
| probe `assert(pre.at(k, j) == Some(pre.tickets@[t]));` | ✓ known |
| off R3 `assert(post.at(k, j) == pre.at(k, j));` | ✗ assertion `implies post.parked(#[trigger] post.tickets@[t]) by {` |

The probe shows what `choose` gives: `P` at the chosen `(k, j)`, and nothing else.

### Calling the lemma

**R4 · `let ghost pre = *self;` and `proof { Lot::lemma(pre, *self, …); }`** change the
**context**: the two-state lemma's `ensures` about its `post` becomes known about the current
`*self`. Its `requires` are goals at the call, proved from the writes in between. Placeholders: the
lot, a staff car parked without a ticket, R3's lemma.

| Experiment | Verifier |
|---|---|
| off R4 `Lot::r3_keep(pre, *self, l as int, b as int);` | ✗ postcondition `final(self).valid()` · ✘ `(mut_ref_future(old(self))).parked((mut_ref_future(old(self))).tickets.view().index(t))` |

### Worked combination

**W1 · R2 + R3:** a ticketed car parks in an empty bay, and every ticket's car must still be
parked. One `assert forall` over the tickets, split on whether ticket `t` is the new one (R2: its
bay is the witness) or an old one (R3: choose its old bay, which the update did not touch). The
`requires` describes `post` by one forall over all bays, as the exercise's lemmas do, so the new
bay's term is not in the context until you assert it.

| Experiment | Verifier |
|---|---|
| off W1 `assert(post.at(l, b) == Some(car));` | ✗ assertion `implies post.parked(#[trigger] post.tickets@[t]) by {` |
| off W1 `assert(post.at(k, j) == pre.at(k, j));` | ✗ assertion `implies post.parked(#[trigger] post.tickets@[t]) by {` |

`lemma_map` is W1 over frames: the new frame's witness is the entry `(dev, pg)`, and every other
`Dev` frame keeps its old page.

## Part 4 · `dma_unmap`

Statement: `EINVAL`, nothing changed, when `dev` or `pg` is out of range or the page is unmapped;
otherwise the entry becomes `None`, its frame becomes `Free`, and the result is `Ok(frame)`. The
same moves as Part 3 (R1, R4, and in `lemma_unmap` R3 without the new-frame case). The frame it
frees is named by no other entry only if inv says so (R5).

## Part 5 · `dma_access`

Statement: return what `translate_spec` gives, and every address returned is `isolated(dev, pa)`.
The code is M259's `translate` with a device test first. Isolation needs no proof text and no
check of `owner`: inv's safety part says the entry's frame is owned by `Dev(dev)`, and
`(frame * PAGE + iova % PAGE) / PAGE == frame` is division by a literal, which the solver does
by itself (ANNOTATION_EFFECTS, Machine integers). This is the point of the problem: with the right
invariant, isolation is a consequence of the table, not a check at every DMA.

## Part 6 · `dma_detach`

Statement: every page of `dev` unmapped, every frame `dev` held now `Free`, the other device's
table and every other frame unchanged.

### A loop around a `&mut self` call

**R6 · a loop around a `&mut self` call** changes the **goal list**: the call's `requires` is a goal
on every pass, so the struct predicate it needs is a loop invariant, and so is every frame fact
about `old(self)` that the `ensures` will need. Inside the loop nothing about `self` before the
loop is known otherwise (loop isolation). Placeholders: `r6_clear_level` empties level `l` with
`leave(l, b)` for each bay.

| Experiment | Verifier |
|---|---|
| off R6 `self.sized(),` | ✗ precondition `self.leave(l, b);` · ✗ postcondition `final(self).sized()` · ✘ `(mut_ref_current(tmp%)).sized()` |
| off R6 `forall\|k: int, j: int\| 0 <= k < 2 && k != l && 0 <= j < 4 ==> #[trigger] self.at(k, j) == old(self).at(k, j),` | ✗ postcondition `k != l && 0 <= j < 4 ==> #[trigger] final(self).at(k, j) == old(self).at(k, j)` |

In the exercise the call is `self.dma_unmap(dev, p)`. Its result can be ignored: on an unmapped
page it is `Err` and `*final(self) == *old(self)`, so the invariants hold either way. After the
loop, inv's `exists` conjunct does the rest: no page of `dev` is mapped, so no frame can still be
`Dev(dev)`.

## Traps

- **`inv = safety()` is not inductive.** It holds in every reachable state, but `dma_unmap` cannot
  keep it: nothing says the freed frame is not named by a second entry. An invariant must carry
  what the next step needs (R5).
- **The milestone lemmas verify while inv is `true // TODO`**: their goal `post.inv()` is then
  `true`. They are done only once inv is written.
- **An exists is never searched for** (R2). In `lemma_map` the new frame's witness is the entry
  `(dev, pg)`, but the `requires` describes `post` by a forall over all entries, so no term
  `post.entry(dev, pg)` exists until you assert it.
- **The device inside `Dev(d)` can be any `u64`.** The lemmas' `requires` describe `post` only for
  `d < NDEV`, so a chosen page at a larger `d` says nothing about `post`. Put `d < NDEV` in inv's
  exists conjunct.
- **A probe can pass because of a later line.** The solver sees every term of the function at
  once, so `assert(post.parked(…))` placed just above R3's step verifies: the step's term
  `post.at(k, j)` is already there. Commenting the step out is the real test.
- **Exec `==` on `Owner` or `Errno` has no spec.** Test variants with `match` (`Owner::Free =>
  {}`, `_ => return Err(Errno::EPERM)`).
- **Every table read and `frame * PAGE` lean on inv.** The read `self.table[d][p]` needs the
  `shape()` lengths and the product needs `frame < NFRAMES`; only inv's safety part gives them.
  With `true` as inv, every table read gives "precondition not satisfied" (twice, one per index).
- **`perms & need != 0` is not perm_ok's form**: the ordinary solver does not know `&` (M259 R3).
  Write `perms & IOMMU_WRITE == IOMMU_WRITE` (or READ).

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| read entry `(d, p)` of a `Vec<Vec<_>>` | `match self.table[d][p] { Some((f, _)) => …, None => … }` | R1 |
| write entry `(d, p)` | `self.table[d].set(p, Some((frame, perm)));` | R1 |
| prove an exists | `assert(P(w));` at the witness `w`, with the trigger term | R2 |
| keep an exists across an update | `assert forall\|x\| R(x) implies Q(x) by { let w = choose\|w\| P(w); assert(… w unchanged …); }` | R3 |
| name the state, then use a two-state lemma | `let ghost pre = *self;` … writes … `proof { Iommu::lemma_map(pre, *self, …); }` | R4 |
| "no frame named twice" | `forall\|d1, p1, d2, p2\| … #[trigger] e(d1, p1) … #[trigger] e(d2, p2) … ==> d1 == d2 && p1 == p2` | R5 |
| loop around a `&mut self` call | `for p in 0..N invariant self.inv(), <frame facts over old(self)> { self.op(p); }` | R6 |
| a new and an old witness in one proof | `if x == new { assert(witness new); } else { choose; assert(old unchanged); }` | W1 |
| tell enum variants apart in exec code | `match self.owner[f] { Owner::Free => {}, _ => return Err(Errno::EPERM) }` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
