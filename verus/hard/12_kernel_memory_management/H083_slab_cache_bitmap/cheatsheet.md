# H083 · Slab cache with double-free detection: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, loops with invariants, `u32`/`u64`, `Vec`
and its view `v@`, `spec fn`, `proof fn`; `by (bit_vector)` with `requires` and
`x.trailing_zeros()`; the allocator pattern of E115 (a `&mut self` method with
`old(self)`/`final(self)`, a `Ghost<Set<…>>` field updated in `proof { }`, a `wf()` predicate, an
`Option` result specified with `match`); M153's single-word bitmap allocator helps but is not
needed. **New here:** a `wf()` that is a **set-builder** (a `forall` over members with an `exists`
inside), and the three tools that re-prove it after a change: witness terms, `choose`, and
`assert forall … <==> … by { }`; two-state milestone lemmas called with `*old(self)` and `*self`;
address validation by `/` and `%` with literal divisors, which needs no proof (R11); detecting a double free with `Err`.

**The slab model.** A *slab cache* (Linux's SLUB) serves one object size from whole pages. Here
the size is 256 bytes and a page is a 4 KiB frame, so a page holds 16 objects. A *frame number*
`p` names the page at bytes `p * 4096 .. p * 4096 + 4095`, and slot `j` of it starts at
`addr(p, j) = p * 4096 + 256 * j`. Each slab page has a 16-bit bitmap: `bit(x, j)` is
`(x >> j) & 1 == 1`, bit `j` of the `u16` `x` with bit 0 the least significant, and slot `j` is in
use exactly when its bit is 1. A *wild pointer* is an address that is no object (outside every
slab page, or not on a 256-byte boundary); a *double free* frees an object that is already free.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H083` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied on `final(self).wf()` (tree: ✘ on the `exists` of the set-builder clause) | the new state's `objs` is not shown to be exactly the set of addresses of set bits | an `assert forall` over the members (R10), or the milestone lemma that holds one |
| assertion failed on an `assert forall … <==> …` (tree: ✘ on the `exists`) | for an arbitrary member, no witness was found | `choose` the old witness (R9), then name its trigger term in the new state (R8) |
| postcondition not satisfied on a `match r { … }` clause | the arm for the value returned there is not proved; the tree marks the part with ✘ | `None`: `lemma_full` (R5, R8); `Some`: the fresh bit (R2); `Err`: test the bit as `bit`'s body |
| precondition not satisfied at a call of a milestone lemma | one of its `requires` is not known there; the note under it names the clause | the bit fact (R3, R4), or the ghost update, before the call |
| requires not satisfied (on a clause after `by (bit_vector) requires`) | that fact is not known where the assert stands | prove it first: for `(x >> j) & 1u16 == 1u16`, the nonzero assert before `trailing_zeros` (R1) |
| possible bit shift underflow/overflow | an exec `1u16 << j` with `j < 16` not known | the nonzero assert before `trailing_zeros` (R1) |
| precondition not satisfied, pointing into `std_specs/vec.rs` | a read `v[i]` or `v.set(i, x)` with `i < v.len()` not known | in a loop that writes `self`: `invariant *self == *old(self)` (R6) |
| possible arithmetic underflow/overflow on the address | `pages[s] * 4096 + 256 * j` is not known to fit in `u64` | restate `self.wf()` in the loop invariant: it bounds `pages[s] < 2^40` |
| note: automatically chose triggers … low confidence | information about a `forall`, not an error | nothing; a `#[trigger]` on the intended term silences it |

In the trees Verus writes `final(self)` as `mut_ref_future(old(self))`, `old(self)` as
`mut_ref_current(old(self))`, `v[k]` as `v.view().index(k)`, a ghost field `s.objs@` as `s.objs`,
and `s.contains(x)` as `s.to_iset().contains(x)`. A parameter `d` in an `ensures` appears as
`old(d)`, and a lemma argument such as `*old(self)` as `tmp%`.

---

## Part 1 · `alloc`, with `lemma_set_slot` and `lemma_full`

Statement: `alloc` keeps `wf()` and `pages`. It returns `Some(a)` with `a % 256 == 0`, `a / 4096` a
slab page, `[a, a + 256)` disjoint from every object already allocated, and `objs` grown by exactly
`a`. It returns `None` only when every slot of every page is in `objs`, and then nothing changes.
`lemma_set_slot` (a milestone) says: giving page `s` a bitmap with bit `j` set and every other bit
unchanged, and inserting `addr(pages[s], j)` into `objs`, keeps `wf()`. It does not need bit `j` to
have been clear (inserting an address already in `objs` changes nothing); `alloc` uses it on a
clear bit. `lemma_full` says: when every bitmap is `0xFFFF`,
every slot's address is in `objs`.

### The lowest 0 bit of a bitmap

**R1 · `assert(x != 0u32) by (bit_vector) requires x == !d, d != 0xFFFF_FFFFu32;`** changes the
**context** before `x.trailing_zeros()`. The lowest 0 bit of `d` is the lowest 1 bit of `x = !d`,
and `trailing_zeros` finds that. Its spec gives `r < 32` only when `x != 0` is known; for `x == 0`
it is 32. Outside `by (bit_vector)` the verifier knows nothing about `!`, so `d != 0xFFFF_FFFF`
does not tell it that `!d` is nonzero. On a `u16` the same holds with 16. Placeholders: a 32-bit
flag word `d: u32`, flag `k` on when `on(d, k)`, that is `(d >> k) & 1 == 1`.

| Experiment | Verifier |
|---|---|
| probe `assert(x != 0);` | ✗ unknown |
| off R1 `assert(x != 0u32) by (bit_vector) requires x == !d, d != 0xFFFF_FFFFu32;` | ✗ postcondition `r < 32,` |

**R2 · `assert(!on(d, r)) by (bit_vector) requires x == !d, (x >> r) & 1u32 == 1u32;`** changes the
**context**. After `r = x.trailing_zeros()`, the verifier knows bit `r` of `x` is 1: a fact about
`x` only. The assert carries it over to `d`. Both `requires` are needed: the solver sees neither
the `let` nor the `trailing_zeros` fact unless they are listed. Placeholders: as in R1.

| Experiment | Verifier |
|---|---|
| probe `assert(!on(d, r));` | ✗ unknown |
| probe `assert(!on(d, r)) by (bit_vector) requires (x >> r) & 1u32 == 1u32;` | ✗ unknown |
| off R2 `assert(!on(d, r)) by (bit_vector) requires x == !d, (x >> r) & 1u32 == 1u32;` | ✗ postcondition `!on(d, r),` · ✘ `!(on(old(d), r))` |

The second probe shows the `requires` without `x == !d`. In the exercise this fact is what makes
the new object fresh, and so disjoint from every old one.

### Setting the bit

**R3 · the set-bit assert** changes the **context**: after `e = d | (1u32 << k)`,
`assert(on(e, k) && forall|j: u32| j < 32u32 && j != k ==> on(e, j) == on(d, j)) by (bit_vector)
requires e == d | (1u32 << k), k < 32u32;` says flag `k` of `e` is on and every other flag of `e`
is the flag of `d`. `k < 32` is needed: in the bit-vector solver `1u32 << 32` is 0, so `e` would be
`d`. These two facts are exactly the bit `requires` of `lemma_set_slot`. Placeholders: `d, k: u32`.

| Experiment | Verifier |
|---|---|
| probe `assert(on(e, k) && forall\|j: u32\| j < 32u32 && j != k ==> on(e, j) == on(d, j)) by (bit_vector) requires e == d \| (1u32 << k);` | ✗ unknown |
| off R3 `assert(on(e, k) && forall\|j: u32\| j < 32u32 && j != k ==> on(e, j) == on(d, j)) by (bit_vector) requires e == d \| (1u32 << k), k < 32u32;` | ✗ postcondition `on(e, k),` · ✗ postcondition `forall\|j: u32\| j < 32 && j != k ==> on(e, j) == on(d, j),` · ✘ `on(e, old(k))` |

### Every slot is taken

**R5 · the all-ones assert** changes the **context**: `assert(forall|j: u32| j < 32u32 ==>
on(0xFFFF_FFFFu32, j)) by (bit_vector);` states every flag of the constant all-ones word. It is used
wherever a word is known to equal that constant: the verifier matches `on(d, j)` with
`on(0xFFFF_FFFFu32, j)` once `d == 0xFFFF_FFFF` is known, also when `d` is a `Seq` element. Its
counterpart for an empty bitmap, `assert(forall|k: u16| k < 16u16 ==> !bit(0u16, k)) by
(bit_vector);`, is what `grow` needs. Placeholders: `d: u32` with `d == 0xFFFF_FFFF`.

| Experiment | Verifier |
|---|---|
| probe `assert(on(d, 5));` | ✗ unknown |
| off R5 `assert(forall\|j: u32\| j < 32u32 ==> on(0xFFFF_FFFFu32, j)) by (bit_vector);` | ✗ postcondition `forall\|j: u32\| j < 32 ==> on(d, j),` |

### The scan loop

**R6 · `invariant *self == *old(self)`** changes the **context** inside a loop of a `&mut self`
method whose body writes `self` only right before a `return`. Verus counts `self` as modified by the
loop, so inside it, and after it, `self` is unknown, even its length. The invariant says no write
happened on the paths that go round again: every fact about `old(self)` is back, and after the loop
the "nothing changed" arm is provable. The `requires` are not known in the loop either (loop
isolation): restate `self.wf()`. A second invariant "every bitmap before `s` is `0xFFFFu16`" gives
`lemma_full`'s `requires` after the loop. Placeholders: a `Shelf` with `bins: Vec<u32>`.

| Experiment | Verifier |
|---|---|
| off R6 `*self == *old(self),` | ✗ precondition `let c = self.bins[i];` · ✗ precondition `self.bins.set(i, c - 1);` · ✗ postcondition `None => *final(self) == *old(self),` |
| probe `assert(i < self.bins.len());` | ✓ known |

### Re-proving a set-builder

`wf()`'s last clause is a **set-builder**: `forall|a| objs.contains(a) <==> exists|s, j| … &&
#[trigger] bit(used[s], j) && a == addr(pages[s], j)`. The verifier never proves such a clause by
itself after a change. The guide's `Tally` has the same shape with one index: `tags` is exactly
`{ 10 * i : i < v.len(), v[i] odd }`, the `exists` triggered on `odd(v[i])`.

**R8 · a witness term** changes the **context** when the goal is membership in a set-builder.
`tags.contains(10 * i)` unfolds to an `exists` goal, and the verifier does not search for a
witness: it tries only the terms that match the trigger `odd(v[_])`. Knowing `v[i] == 7` mentions
`v[i]` but not `odd(v[i])`. `assert(odd(t.v[i]));` puts the trigger term in, and the `exists` is
proved with witness `i`. In the exercise the trigger is `bit(used[s], j)`: write
`assert(bit(d.used[s], j));` for the new object. Placeholders: `t: Tally`, `i: int`.

| Experiment | Verifier |
|---|---|
| probe `assert(t.v[i] % 2 == 1);` | ✓ known |
| off R8 `assert(odd(t.v[i]));` | ✗ postcondition `t.tags@.contains(10 * i),` |

The probe shows the parity itself is known: what is missing is the term, not the fact.

**R9 · `let i = choose|i: int| P(i);`** changes the **context**: when `exists|i| P(i)` is known,
`choose` names a witness, so later lines can write terms about it. With two bound variables write
`let (t, k) = choose|t: int, k: u16| …;`. Here `n` is a tag of `t`, so some odd reading of `t`
has label `n`, but nothing names it. To show `n` is a tag of `u` (the same readings plus one), the
witness term `odd(u.v[i])` (R8) needs that reading's index. Placeholders: `t, u: Tally`, `n: int`.

| Experiment | Verifier |
|---|---|
| off R9 `assert(odd(u.v[i]));` | ✗ postcondition `u.tags@.contains(n),` |

**R10 · `assert forall|n| A(n) <==> B(n) by { … }`** changes the **context**: it states the body of
the set-builder for an arbitrary `n`, and its block proves it; afterwards the `forall` is known, so
`u.ok()` follows. Inside, split on the direction with `if A(n) { … }` and `if B(n) { … }`. Each
direction that needs work is R9 then R8: choose the other side's witness, name its term on this
side. Here `u`'s readings are `t`'s plus 2 (the same parity) and the tags are the same, so both
directions need a witness. In the exercise only one direction does (see the SKELETON).
Placeholders: `t, u: Tally`.

| Experiment | Verifier |
|---|---|
| off R10 `assert(odd(u.v[i]));` | ✗ assertion `assert forall\|n: int\| u.tags@.contains(n) <==>` · ✘ `odd(u.v.view().index(i))` |
| off R10 `assert(odd(t.v[i]));` | ✗ assertion `assert forall\|n: int\| u.tags@.contains(n) <==>` · ✘ `u.tags.to_iset().contains(n)` |

The ✘ shows which direction failed: the first row the `exists` on `u`'s side, the second the
membership.

### Worked combination

**W1 · R1 + R2 + R3 and E115's ghost update:** a `Flags` value hands out the 32 flags of one word
`d`; the ghost set `marks` holds the flags handed out, and `ok()` says it is exactly the flags that
are on. The nonzero assert (R1, no marker here: without it the next assert's `requires` fails),
`k = (!d).trailing_zeros()`, "flag `k` of `d` is off" (R2), the set-bit assert (R3), and `marks`
grows by `k`.

| Experiment | Verifier |
|---|---|
| off W1 `assert(!on(d, k)) by (bit_vector) requires x == !d, (x >> k) & 1u32 == 1u32;` | ✗ postcondition `Some(k) => k < 32 && !old(self).marks@.contains(k as nat)` · ✘ `!((mut_ref_current(old(self))).marks.to_iset().contains(k))` |
| off W1 `assert(on(e, k) && forall\|j: u32\| j < 32u32 && j != k ==> on(e, j) == on(d, j)) by (bit_vector) requires e == d \| (1u32 << k), k < 32u32;` | ✗ postcondition `final(self).ok(),` · ✘ `(mut_ref_future(old(self))).ok()` |
| off W1 `proof { self.marks@ = self.marks@.insert(k as nat); }` | ✗ postcondition `final(self).ok(),` · ✗ postcondition `match r {` · ✘ `(mut_ref_future(old(self))).ok()` |

W1's `ok()` is not a set-builder, so the set-bit facts give it directly. In the exercise the bitmap
lies inside R6's scan, `ok()` becomes the set-builder of R8–R10, and the state change is handed to
`lemma_set_slot`: that combination is yours. `lemma_set_slot` needs one case W2 lacks: `o` is the
new address, whose witness is `(s, j)` itself.

## Part 2 · `free`, with `find_page` and `lemma_clear_slot`

Statement: `free(a)` takes any `u64`. It returns `Err(())` exactly when `a` is not in `objs`, and
then nothing changes. Otherwise it returns `Ok(())` with `objs` shrunk by exactly `a`. It keeps
`wf()` and `pages`. `find_page(p)` (a milestone) returns the index of frame `p` in `pages`, or
`None` when `p` is not there. `lemma_clear_slot` says: clearing a set bit `j` of page `s` and
removing `addr(pages[s], j)` from `objs` keeps `wf()`, and that address was in `objs`.

### Finding the page

**R7 · a search loop with the invariant "no entry before `i` is `x`"** changes the **goal list**.
After the loop it holds at `i = v.len()`, and that gives `!v@.contains(x)` with no further step:
`contains` is an `exists` over the index, and the invariant's `forall` rules out every witness.
Placeholders: `v: &Vec<u32>`, `x: u32`.

| Experiment | Verifier |
|---|---|
| off R7 `forall\|k: int\| 0 <= k < i ==> v[k] != x,` | ✗ postcondition `None => !v@.contains(x),` · ✘ `!(old(v).view().index(i) == old(x))` |

### Validating an address

**R11 · `/` and `%` by a literal** change the **context** with no step: for `x == 10 * i + k` with
`0 <= k < 10`, the verifier knows `x / 10 == i` and `x % 10 == k` by itself (linear arithmetic).
By a variable divisor `m` it knows only bounds, so the same split by `m` fails. In the exercise
this is why `free`'s three `Err` returns need no proof: every object is `p * 4096 + 256 * k` with
`k < 16`, and the verifier splits that back into `p = a / 4096`, `k = (a % 4096) / 256` and
`a % 256 == 0` by itself. Placeholders: `i, k, m: int`.

| Experiment | Verifier |
|---|---|
| probe `assert((10 * i + k) / 10 == i && (10 * i + k) % 10 == k);` | ✓ known |
| probe `assert((m * i + k) / m == i);` | ✗ unknown |

### Clearing the bit

**R4 · the clear-bit assert** changes the **context**: after `e = d & !(1u32 << k)`,
`assert(!on(e, k) && forall|j: u32| j < 32u32 && j != k ==> on(e, j) == on(d, j)) by (bit_vector)
requires e == d & !(1u32 << k);` says flag `k` of `e` is off and every other flag is unchanged.
Its only `requires` is the definition of `e`: for `k >= 32` the mask is 0, `e == d`, and flag `k`
is off anyway. Placeholders: `d, k: u32`.

| Experiment | Verifier |
|---|---|
| probe `assert(!on(e, k));` | ✗ unknown |
| off R4 `assert(!on(e, k) && forall\|j: u32\| j < 32u32 && j != k ==> on(e, j) == on(d, j)) by (bit_vector) requires e == d & !(1u32 << k);` | ✗ postcondition `!on(e, k),` · ✗ postcondition `forall\|j: u32\| j < 32 && j != k ==> on(e, j) == on(d, j),` · ✘ `!(on(e, old(k)))` |

### Worked combination

**W2 · R9 + R10 in a two-state lemma, called from a `&mut self` method:** reading `i` of a
`Tally` drops to 0 (even), so its label `10 * i` leaves the tags. `w2_lemma(t, u, i)` takes the
state before (`t`) and after (`u`) and proves `u.ok()`; `w2_zero` calls it in a proof block with
`*old(self)` and `*self`, after its writes. Only the direction "a tag of `u` has a witness in `u`"
needs work: choose `t`'s witness (R9), which is not `i` because `10 * i` is no longer a tag, and
name its term in `u` (R8). The other direction is proved without help.

| Experiment | Verifier |
|---|---|
| off W2 `assert(odd(u.v[j]));` | ✗ assertion `assert forall\|n: int\| u.tags@.contains(n) <==>` · ✘ `odd(u.v.view().index(j))` |
| off W2 `w2_lemma(*old(self), *self, i as int);` | ✗ postcondition `final(self).ok(),` · ✘ `(mut_ref_future(old(self))).ok()` |

W2 has one index and no bits. `lemma_clear_slot` has two bound variables `(t, k)`, and its new
bitmap is described by bit facts (R4) rather than a fixed value; `free` around it adds the
validation (R11, R7) and the `Err` returns.

## Part 3 · `grow`

Statement: for `pages.len() < 4`, `f < 2^40` and `f` not yet in `pages`, `grow(f)` appends `f`
to `pages` with an all-zero bitmap, keeps `objs`, and keeps `wf()`. No new entry: push `f` and `0`
(`Vec::push`), state that `0u16` has no set bit (R5's counterpart), and re-prove the set-builder
with R10, choosing each member's witness in `old(self)` (R9) and naming it in the new state (R8).
The push leaves the old entries alone, so the term `bit(self.used[t], k)` for an old `t` is the
old bit.

## Traps

- **A set-builder `wf()` is never re-proved by itself.** After every change of `used` or `objs`,
  `final(self).wf()` fails until an `assert forall` (R10) or a milestone lemma re-proves its last
  clause. The other clauses (lengths, `no_duplicates`, the `< 2^40` bound) follow without help.
- **A known fact is not a witness.** `bit(w, j)` is a `requires` of `lemma_set_slot`, and
  `d.used@ == c.used@.update(s, w)` too, yet without `assert(bit(d.used[s], j));` its assert
  forall fails: the trigger term must be about the new state's field, `d.used[s]` (R8). After
  `choose`, name the term in the state you are proving (R9).
- **`trailing_zeros` of a word you only know is "not all ones" may be 16.** Prove `!w != 0` by
  `bit_vector` first (R1). Without it the next bit_vector assert reports "requires not satisfied"
  and `1u16 << j` "possible bit shift underflow/overflow".
- **The bit-vector solver sees only the assert's own `requires`**, not the `let`s, the function's
  `requires` or `trailing_zeros`'s facts (R2, R3).
- **Write the suffix on every literal in a bit_vector assert** (`0u16`, `1u16`, `16u16`,
  `0xFFFFu16`), as this topic does throughout.
- **A loop that writes `self` before returning forgets `self`** (R6). Restate `self.wf()` too: it
  bounds `pages[s] < 2^40`, so `pages[s] * 4096 + 256 * j` cannot overflow.
- **Check the alignment before anything else in `free`.** For a misaligned `a`, `a / 4096` and
  `(a % 4096) / 256` still name a real slot, but `a` is not its address: `objs.remove(a)` is then
  not the slot's removal, and `lemma_clear_slot`'s `requires` fails.
- **Test the bit in `free` as `bit`'s body**, `(w >> j) & 1 != 1`. The mask spelling
  `w & (1u16 << j) == 0` means the same, but the verifier does not see that, and the `Err` arm
  fails.
- **Always `None` or always `Err(())` does not pass.** The `None` arm demands that every slot is in
  `objs`, and the `Err` arm that `a` is not.
- **No usize trap here.** `find_page` returns a `usize` index below `pages.len()`, which is
  `used.len()` by `wf()`, so `self.used[s]` needs no assert; `a / 4096` stays a `u64`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| "this bitmap is not full" as a nonzero complement | `assert(x != 0u16) by (bit_vector) requires x == !w, w != 0xFFFFu16;` | R1 |
| the lowest free slot | `let j = x.trailing_zeros() as u16;` with `x = !w` | R1 |
| carry `trailing_zeros`'s fact to `w` | `assert(!bit(w, j)) by (bit_vector) requires x == !w, (x >> j) & 1u16 == 1u16;` | R2 |
| set bit `j` | `w \| (1u16 << j)`, then `assert(bit(y, j) && forall\|k: u16\| k < 16u16 && k != j ==> …) by (bit_vector) requires y == …, j < 16u16;` | R3 |
| clear bit `j` | `w & !(1u16 << j)`, then `assert(!bit(y, j) && forall\|k: u16\| …) by (bit_vector) requires y == …;` | R4 |
| every bit of `0xFFFF` (`lemma_full`) | `assert(forall\|k: u16\| k < 16u16 ==> bit(0xFFFFu16, k)) by (bit_vector);` | R5 |
| no bit of `0` (`grow`) | `assert(forall\|k: u16\| k < 16u16 ==> !bit(0u16, k)) by (bit_vector);` | R5 |
| a loop that writes `self` only before `return` | `invariant *self == *old(self), self.wf(), …` | R6 |
| "not in the Vec" after a search | `invariant forall\|t: int\| 0 <= t < s ==> self.pages[t] != p` | R7 |
| prove membership in a set-builder | `assert(bit(d.used[s], j));` (the trigger term) | R8 |
| name the witness of a known `exists` | `let (t, k) = choose\|t: int, k: u16\| …;` | R9 |
| re-prove a set-builder clause | `assert forall\|o: nat\| d.objs@.contains(o) <==> exists\|t: int, k: u16\| … by { if d.objs@.contains(o) { … } }` | R10 |
| split an address into page and slot | `a / 4096`, `((a % 4096) / 256) as u16` (known by itself) | R11 |
| a two-state lemma from a `&mut self` method | `proof { self.objs@ = …; lemma(*old(self), *self, s as int, j, y); }` | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
