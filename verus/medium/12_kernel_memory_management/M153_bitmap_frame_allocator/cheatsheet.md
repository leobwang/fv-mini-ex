# M153 · Bitmap frame allocator: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, loops with invariants, `u32`/`u64`, `Vec`
and its view `v@`, `spec fn`, `proof fn`; `by (bit_vector)` with `requires` and
`x.trailing_zeros()` (E108); the allocator pattern of E115: a `&mut self` method with
`old(self)`/`final(self)`, a `Ghost<Set<nat>>` field updated in `proof { }`, a `wf()` predicate, an
`Option` result specified with `match`. **New here:** `trailing_zeros` of a complement and the
nonzero fact it needs, carrying a bit fact from `!w` back to `w`, set-bit and clear-bit asserts with
a variable shift, the all-ones assert, a scan loop with an "earlier words full" invariant, a loop in
a `&mut self` method that writes `self` only before it returns, and a `Result` that detects a
double free.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M153` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | at that return, what the verifier knows does not imply that clause | the bit fact that is missing (R2, R3, R7), the all-ones fact (R4), or the loop invariant that carries it (R5) |
| postcondition not satisfied on a `match r { … }` clause | the arm for the value returned there is not proved; the tree marks the part with ✘ | `None`: R4 and R5; `Some`: R2 for freshness; `Err`: test the bit as `bit`'s body |
| bitvector assertion not satisfied | the bit-vector solver could not prove the assert from its `requires` alone | add the missing `requires`: the `let` that defines a word, or `k < 64` for a shift |
| requires not satisfied (on a clause after `by (bit_vector) requires`) | that fact is not known where the assert stands | prove it first: for `(x >> k) & 1u64 == 1u64`, the nonzero assert before `trailing_zeros` (R1) |
| possible bit shift underflow/overflow | an exec `1u64 << k` with `k < 64` not known | the nonzero assert before `trailing_zeros` (R1) |
| precondition not satisfied, pointing into `std_specs/vec.rs` or `pervasive.rs` | a read `v[i]` or `v.set(i, x)` with `i < v.len()` not known | in a loop that writes `self`: `invariant *self == *old(self)` (R6) |
| possible arithmetic underflow/overflow | an exec `+` or `*` may leave its type's range | restate `wf()` in the loop invariant: it bounds `nframes()` (R6) |

In the trees Verus writes `final(self)` as `mut_ref_future(old(self))`, `old(self)` as
`mut_ref_current(old(self))`, `v[k]` as `v.view().index(k)`, a ghost field `s.used@` as `s.used`, and
`s.contains(f)` as `s.to_iset().contains(f)`. A parameter `d` in an `ensures` appears as `old(d)`.

---

## Part 1 · `alloc`

Statement: physical memory has `nframes() = 64 * words.len()` frames (4 KiB pages), at most `2^40`.
Frame `f` is bit `f % 64` of the 64-bit word `words[f / 64]`; `bit(x, i)` is `(x >> i) & 1 == 1`,
bit `i` of the `u64` `x` with bit 0 the least significant. The ghost set `used` holds the allocated
frames, and `wf()` says it is exactly the set of frames whose bit is 1. `alloc` keeps `wf()` and
`nframes()`. It returns `Some(f)` with `f < nframes()`, `f` not in `used` before (fresh) and `used`
grown by exactly `f`; or `None` only when every frame is in `used`, and then nothing changes.

### The lowest 0 bit of a word

**R1 · `assert(x != 0u32) by (bit_vector) requires x == !d, d != 0xFFFF_FFFFu32;`** changes the
**context** before `x.trailing_zeros()`. The lowest 0 bit of `d` is the lowest 1 bit of `x = !d`, and
`trailing_zeros` finds that. Its spec gives `r < 32` only when `x != 0` is known; for `x == 0` it is
32. Outside `by (bit_vector)` the verifier knows nothing about `!`, so `d != 0xFFFF_FFFF` does not
tell it that `!d` is nonzero. Placeholders: a 32-bit flag word `d: u32`, flag `k` on when
`on(d, k)`, that is `(d >> k) & 1 == 1`.

| Experiment | Verifier |
|---|---|
| probe `assert(x != 0);` | ✗ unknown |
| off R1 `assert(x != 0u32) by (bit_vector) requires x == !d, d != 0xFFFF_FFFFu32;` | ✗ postcondition `r < 32,` |

**R2 · `assert(!on(d, r)) by (bit_vector) requires x == !d, (x >> r) & 1u32 == 1u32;`** changes the
**context**. After `r = x.trailing_zeros()`, the verifier knows bit `r` of `x` is 1: a fact about `x`
only. The assert carries it over to `d`. Both `requires` are needed: the solver sees neither the
`let` nor the `trailing_zeros` fact unless they are listed. `r < 32` is not needed: for `r >= 32`
the shift gives 0, so the second `requires` is false. Placeholders: as in R1.

| Experiment | Verifier |
|---|---|
| probe `assert((x >> r) & 1 == 1);` | ✓ known |
| probe `assert(!on(d, r));` | ✗ unknown |
| probe `assert(!on(d, r)) by (bit_vector) requires (x >> r) & 1u32 == 1u32;` | ✗ unknown |
| off R2 `assert(!on(d, r)) by (bit_vector) requires x == !d, (x >> r) & 1u32 == 1u32;` | ✗ postcondition `!on(d, r),` · ✘ `!(on(old(d), r))` |

The first probe is `trailing_zeros`'s own fact. The third shows the `requires` without `x == !d`.

### Setting the bit

**R3 · the set-bit assert** changes the **context**: after `e = d | (1u32 << k)`,
`assert(on(e, k) && forall|j: u32| j < 32u32 && j != k ==> on(e, j) == on(d, j)) by (bit_vector)
requires e == d | (1u32 << k), k < 32u32;` says flag `k` of `e` is on and every other flag of `e` is
the flag of `d`. `k < 32` is needed: in the bit-vector solver `1u32 << 32` is 0, so `e` would be `d`.
Placeholders: `d, k: u32`.

| Experiment | Verifier |
|---|---|
| probe `assert(on(e, k) && forall\|j: u32\| j < 32u32 && j != k ==> on(e, j) == on(d, j)) by (bit_vector) requires e == d \| (1u32 << k);` | ✗ unknown |
| off R3 `assert(on(e, k) && forall\|j: u32\| j < 32u32 && j != k ==> on(e, j) == on(d, j)) by (bit_vector) requires e == d \| (1u32 << k), k < 32u32;` | ✗ postcondition `on(e, k),` · ✗ postcondition `forall\|j: u32\| j < 32 && j != k ==> on(e, j) == on(d, j),` · ✘ `on(e, old(k))` |

In the exercise this fact is what keeps `wf()`: frames in other words are untouched by `set`, frames
in word `i` other than `k` keep their bit, and frame `i * 64 + k` is the one inserted into `used`.

### Every frame is taken

**R4 · the all-ones assert** changes the **context**: `assert(forall|j: u32| j < 32u32 ==>
on(0xFFFF_FFFFu32, j)) by (bit_vector);` states every flag of the constant all-ones word. It is used
wherever a word is known to equal that constant: the verifier matches `on(d, j)` with
`on(0xFFFF_FFFFu32, j)` once `d == 0xFFFF_FFFF` is known, also when `d` is a `Seq` element.
Placeholders: `d: u32` with `d == 0xFFFF_FFFF`.

| Experiment | Verifier |
|---|---|
| probe `assert(on(d, 5));` | ✗ unknown |
| off R4 `assert(forall\|j: u32\| j < 32u32 ==> on(0xFFFF_FFFFu32, j)) by (bit_vector);` | ✗ postcondition `forall\|j: u32\| j < 32 ==> on(d, j),` |

### The scan loop

**R5 · an "everything before `i` failed the test" invariant** changes the **goal list**. The loop
returns at the first word that passes the test (`v[i] != 0xFFFF_FFFF`). If it never returns, the
invariant at `i = v.len()` is the `None` clause. Placeholders: `v: &Vec<u32>`.

| Experiment | Verifier |
|---|---|
| off R5 `forall\|w: int\| 0 <= w < i ==> v[w] == 0xFFFF_FFFF,` | ✗ postcondition `None => forall\|w: int\| 0 <= w < v.len() ==> v[w] == 0xFFFF_FFFF,` · ✘ `old(v).view().index(w) == 4294967295` |
| probe `assert((i * 32 + 7) / 32 == i && (i * 32 + 7) % 32 == 7);` | ✓ known |

The probe is the frame-number arithmetic: `/` and `%` by a literal are known, so for
`f = i * 64 + k` with `k < 64` the verifier sees `f / 64 == i` and `f % 64 == k` by itself.

**R6 · `invariant *self == *old(self)`** changes the **context** inside a loop of a `&mut self`
method whose body writes `self` only right before a `return`. Verus counts `self` as modified by the
loop, so inside it, and after it, `self` is unknown, even its length. The invariant says no write
happened on the paths that go round again: every fact about `old(self)` is back, and after the loop
the "nothing changed" arm is provable. Facts from the `requires` are not known in the loop either
(loop isolation): restate them, such as `self.wf()`. Placeholders: a `Shelf` with `bins: Vec<u32>`.

| Experiment | Verifier |
|---|---|
| off R6 `*self == *old(self),` | ✗ precondition `let c = self.bins[i];` · ✗ precondition `self.bins.set(i, c - 1);` · ✗ postcondition `None => *final(self) == *old(self),` |
| probe `assert(i < self.bins.len());` | ✓ known |

### Worked combinations

**W1 · R4 + R1 + R2 + R3 and E115's ghost update:** a `Flags` value hands out the 32 flags of one
word `d`; the ghost set `marks` holds the flags handed out, and `ok()` says it is exactly the flags
that are on. When `d` is all ones, return `None`, with R4 for "every flag is in `marks`". Otherwise
the nonzero assert (R1, no marker here), `k = (!d).trailing_zeros()`, "flag `k` of `d` is off" (R2),
the set-bit assert (R3), and `marks` grows by `k`. Freshness and `ok()` afterwards need no further
assert.

| Experiment | Verifier |
|---|---|
| off W1 `assert(forall\|j: u32\| j < 32u32 ==> on(0xFFFF_FFFFu32, j)) by (bit_vector);` | ✗ postcondition `None => (forall\|k: nat\| k < 32 ==> old(self).marks@.contains(k)) && *final(self) == *old(self),` · ✘ `(mut_ref_current(old(self))).marks.to_iset().contains(k)` |
| off W1 `assert(!on(d, k)) by (bit_vector) requires x == !d, (x >> k) & 1u32 == 1u32;` | ✗ postcondition `Some(k) => k < 32 && !old(self).marks@.contains(k as nat)` · ✘ `!((mut_ref_current(old(self))).marks.to_iset().contains(k))` |
| off W1 `assert(on(e, k) && forall\|j: u32\| j < 32u32 && j != k ==> on(e, j) == on(d, j)) by (bit_vector) requires e == d \| (1u32 << k), k < 32u32;` | ✗ postcondition `final(self).ok(),` · ✘ `(mut_ref_future(old(self))).ok()` |
| off W1 `proof { self.marks@ = self.marks@.insert(k as nat); }` | ✗ postcondition `final(self).ok(),` · ✗ postcondition `match r {` · ✘ `(mut_ref_future(old(self))).ok()` |

W1 is one word. The exercise puts it inside R5's scan, with R6's invariants, 64-bit words, and
the frame number `i * 64 + k` linking the word index to `used`: that combination is yours.

## Part 2 · `free`

Statement: for `f < nframes()`, `free(f)` returns `Err(())` exactly when `f` is not in `used` (a
double free, detected: nothing changes). Otherwise it clears bit `f % 64` of `words[f / 64]`,
removes `f` from `used`, and returns `Ok(())`. Both keep `wf()` and `nframes()`.

### Clearing the bit

**R7 · the clear-bit assert** changes the **context**: after `e = d & !(1u32 << k)`,
`assert(!on(e, k) && forall|j: u32| j < 32u32 && j != k ==> on(e, j) == on(d, j)) by (bit_vector)
requires e == d & !(1u32 << k);` says flag `k` of `e` is off and every other flag is unchanged. Its
only `requires` is the definition of `e`: for `k >= 32` the mask is 0, `e == d`, and flag `k` is off
anyway. Placeholders: `d, k: u32`.

| Experiment | Verifier |
|---|---|
| probe `assert(!on(e, k));` | ✗ unknown |
| off R7 `assert(!on(e, k) && forall\|j: u32\| j < 32u32 && j != k ==> on(e, j) == on(d, j)) by (bit_vector) requires e == d & !(1u32 << k);` | ✗ postcondition `!on(e, k),` · ✗ postcondition `forall\|j: u32\| j < 32 && j != k ==> on(e, j) == on(d, j),` · ✘ `!(on(e, old(k)))` |

The `Err` arm needs no entry: test the bit exactly as `bit`'s body, `(x >> k) & 1 == 1`, and `wf()`
at entry makes the `else` branch the double-free case.

## Traps

- **`trailing_zeros` of a word you only know is "not all ones" may be 64.** Prove `!w != 0` by
  `bit_vector` first (R1). Without it the exercise reports "requires not satisfied" on the next
  bit_vector assert and "possible bit shift underflow/overflow" on `1u64 << k`.
- **The bit-vector solver sees only the assert's own `requires`**, not the `let`s, not the
  function's `requires`, not `trailing_zeros`'s facts. List each one it needs (R2, R3).
- **Write the suffix on every literal in a bit_vector assert** (`0u64`, `1u64`, `64u64`), as this
  topic does throughout.
- **A loop that writes `self` before returning forgets `self`** (R6). Without
  `*self == *old(self)` the reads `self.words[i]` are "precondition not satisfied". Restate
  `self.wf()` too: it bounds `nframes()`, so `(i as u64) * 64 + k` cannot overflow.
- **Always `None` or always `Err(())` does not pass.** The `None` arm demands that every frame is
  in `used`, and the `Err` arm that `f` is not.
- **Test the bit in `free` as `bit`'s body**, `(x >> k) & 1 == 1`. The mask spelling
  `x & (1u64 << k) != 0` means the same, but the verifier does not see that, and both arms of the
  `match r` clause fail.
- **`(f / 64) as usize` is exact** with no assert: `f < nframes()` gives `f / 64 < words.len()`, and
  a `Vec` length fits in `usize`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| "this word is not all ones" as a nonzero complement | `assert(x != 0u32) by (bit_vector) requires x == !d, …;` before `x.trailing_zeros()` | R1 |
| the lowest 0 bit of a word `d` | `let r = x.trailing_zeros();` with `x = !d` (`r < 32` once `x != 0` is known) | R1 |
| carry `trailing_zeros`'s fact from `!d` to `d` | `assert(!on(d, r)) by (bit_vector) requires x == !d, …;` | R2 |
| set bit `k` | `d \| (1u32 << k)`, then `assert(on(e, k) && forall\|j: u32\| j < 32u32 && j != k ==> …) by (bit_vector) requires e == …, …;` | R3 |
| every bit of the all-ones word | `assert(forall\|j: u32\| j < 32u32 ==> on(…, j)) by (bit_vector);` | R4 |
| "earlier words failed the test" | `invariant forall\|w: int\| 0 <= w < i ==> …` | R5 |
| a loop that writes `self` only before `return` | `invariant *self == *old(self), …` (restate the `requires` too) | R6 |
| clear bit `k` | `d & !(1u32 << k)`, then `assert(!on(e, k) && forall\|j: u32\| …) by (bit_vector) requires e == …;` | R7 |
| element number from word and bit | `i * 32 + k` (`/ 32` and `% 32` of it known) | R5 |
| record / forget an element in a ghost set | `proof { self.marks@ = self.marks@.insert(…); }` / `.remove(…)` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
