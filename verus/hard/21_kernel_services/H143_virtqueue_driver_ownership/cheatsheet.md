# H143 · virtqueue driver: driver xor device ownership: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `for` loops with invariants, `Vec` and its
view `v@`, `push`/`pop`/`set`, `spec fn`, `proof fn`, `Option`/`Result`, `&mut` parameters with
`old`/`final`, and M192's `contains` witness with `choose`. **New here:** a struct invariant you
design yourself, set views of a `Vec` (`to_set`, `filter` over `Set::range`), set sizes
(`unique_seq_to_set`, `lemma_len_subset`), set extensionality inside a spec fn, `u16` wrapping
ring indices, and validating an index that an adversarial device wrote.

## The model

| Name | Meaning |
|---|---|
| `QSZ = 8` | the queue size: descriptor ids are `0..7` |
| `desc[i]` | descriptor `i`: buffer address, length, flags (`VIRTQ_DESC_F_WRITE = 2`: the device writes into it) |
| `avail`, `avail_idx` | the avail ring and its free-running `u16` index: the driver publishes ids at `avail[slot(avail_idx)]` |
| `used`, `used_idx` | the device's used ring of `(id, len)` pairs and its index. Both are arbitrary: the device is adversarial |
| `last_used` | free-running `u16`: the next used entry the driver reads is `used[slot(last_used)]` |
| `slot(x)` | `x % QSZ`, the ring position of a free-running index; it wraps with `x` at `2^16` because `QSZ` divides `65536` |
| `free`, `num_free` | the driver's stack of free ids, and its count (Linux: the free chain through the driver-private `desc_extra[].next`, which the device cannot reach, and `vq->vq.num_free`) |
| `dev_owned[i]` | the device holds id `i` (Linux: `desc_state[i].data != NULL`) |
| `driver_owned()` | `free@.to_set()`, the set of free ids |
| `device_owned()` | `Set::<u16>::range(0, QSZ).filter(…dev_owned[i])`, the ids below `QSZ` the device holds |
| `safety()` | the two sets are disjoint, their union is `{0, …, 7}`, and `num_free` is the size of `driver_owned()` |
| `desc_frame(q, q2)` | from `q` to `q2`, `desc[i]` changes only where `q` had `i` driver-owned |
| `inv()` | yours: the facts every operation requires and ensures |

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H143` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition`, and `at this exit` at an early return) | at that return the context does not imply the clause | the lemma call or `assert` that supplies the fact, before that return |
| precondition not satisfied, pointing at a lemma call | the caller does not know the lemma's `requires` (the ✘ line names which) | an `inv` conjunct, or a test before the call |
| precondition not satisfied, pointing into `std_specs/vec.rs` or `option.rs` | a `v[i]`, `v.set(i, x)` with `i` not known `< v.len()`, or an `unwrap` of a `pop` not known non-empty | a shape or count conjunct in `inv`, or a range test first (R7) |
| assertion failed on an `assert forall` | the body was not proved for an arbitrary value | a witness `assert` inside the `by` block (R3) |
| possible arithmetic underflow/overflow | an exec `+` or `-` may leave its type | `wrapping_add` for a free-running index (R6), a bound from a lemma for a count (W2) |
| `datatype is opaque here` under a set `==` | a set equality the solver did not compare element by element | `assert(a =~= b);` first (R4) |
| note: function body check: not all errors may have been reported | Verus stopped listing errors in that function | fix the listed ones and rerun |

In the trees `v.len()` is `spec_vec_len(v)`, `v[k]` is `v.view().index(k)`, `old(self)` and
`final(self)` are `mut_ref_current(old(self))` and `mut_ref_future(old(self))`, `S + T` is
`S.union(T)`, a lemma's argument is `tmp%`, and `QSZ` is `QSZ()`.

---

## Part 1 · `inv` and the milestones

Statement: you write `inv`, the fact every operation may assume and must restore. The milestones are
four lemmas about plain `Seq`s or one `Virtq`: the free list's set size (and its bound), what a pop
and a push do to the list and its set, and `inv ⟹ safety`.

### Counting a set

**R1 · `s.unique_seq_to_set()`** changes the **context**: under its `requires s.no_duplicates()`
(no value occurs twice in `s`), it adds `s.to_set().len() == s.len()`. Verus never counts the
elements of a set by itself, so without the call even the bound `s.to_set().len() <= s.len()` is
unknown. Placeholders: `s: Seq<u32>`.

| Experiment | Verifier |
|---|---|
| probe `assert(s.to_set().len() <= s.len());` | ✗ assertion `assert(s.to_set().len() <= s.len());` |
| off R1 `s.unique_seq_to_set();` | ✗ postcondition `s.to_set().len() == s.len(),` |

**R2 · `lemma_len_subset(a, b)` with `Set::<u32>::range(lo, hi)`** changes the **context**: the
`requires a.subset_of(b)` is a goal at the call, and afterwards `a.len() <= b.len()` is known.
`Set::<u32>::range(lo, hi)` is `{lo, …, hi - 1}`; its membership and its size `hi - lo` are known
without help, and so is the subset fact here, from the entries' bound. Together: distinct numbers
below 6 are at most 6. Placeholders: `s: Seq<u32>` with distinct entries `< BAYS = 6`.

| Experiment | Verifier |
|---|---|
| probe `assert(Set::<u32>::range(0, BAYS).len() == BAYS);` | ✓ known |
| probe `assert(s.to_set().subset_of(Set::<u32>::range(0, BAYS)));` | ✓ known |
| off R2 `lemma_len_subset(s.to_set(), Set::<u32>::range(0, BAYS));` | ✗ postcondition `s.len() <= BAYS,` |

### Membership after an edit

**R3 · `let k = choose|k: int| 0 <= k < s.len() && s[k] == x;` then `assert(t[k] == x);`** changes the
**context**. `s.contains(x)` is an `exists` over indices, and `choose` names one, `k`. The goal
`t.contains(x)`, for an edited copy `t` of `s`, is an `exists` too, and Verus does not search for
its witness: the `assert` mentions `t` at `k`, which supplies it. Placeholders: `s: Seq<u32>`,
`t = s.update(0, y)`, `x` in `s` and not `s[0]`.

| Experiment | Verifier |
|---|---|
| probe `assert(k != 0);` | ✓ known |
| off R3 `assert(s.update(0, y)[k] == x);` | ✗ postcondition `s.update(0, y).contains(x),` |

**W1 · R3 on a list that loses its first entry:** `s.subrange(1, n)` keeps every entry of a distinct
`s` but `s[0]`. Only the direction "`x` in `s` and `x != s[0]` ⟹ `x` in the rest" needs help: the
witness is `k - 1`, its index in the shorter list. Distinctness, the other direction and the set
equality (an `==` written in the `ensures`) Verus proves alone. The exercise's `lemma_pop` drops
the LAST entry instead, so there the index stays `k`; `lemma_push` needs the same witness for the
old entries, plus a mention of the new last one.

| Experiment | Verifier |
|---|---|
| off W1 `assert(s.subrange(1, s.len() as int)[k - 1] == x);` | ✗ assertion `assert forall\|x: u32\| s.contains(x) && x != s[0] implies #[trigger] s.subrange(1, s.len() as int).contains(x) by {` |

### A set equality inside a spec fn

**R4 · `assert(a =~= b);`** changes the **context**: it compares two sets element by element
(extensionality), and afterwards `a == b` is known. An `==` written directly in an `ensures` gets
that comparison by itself. An `==` inside a spec fn's body, such as `safety()`'s union, does not:
the spec fn needs the `assert` first. Placeholders: `halves_cover()`, "the even and the odd
numbers below 6 make up `{0, …, 5}`".

| Experiment | Verifier |
|---|---|
| probe `assert(Set::<u32>::range(0, BAYS).filter(\|i: u32\| i % 2 == 0).contains(4));` | ✓ known |
| off R4 `assert(Set::<u32>::range(0, BAYS).filter(\|i: u32\| i % 2 == 0) + Set::<u32>::range(0, BAYS).filter(\|i: u32\| i % 2 == 1) =~= Set::<u32>::range(0, BAYS));` | ✗ postcondition `halves_cover(),` |

The probe shows that membership in a `filter` of a `range` is automatic: only the equality of whole
sets needs the step.

## Part 2 · `new`

Statement: a queue with every descriptor free. The loop is M037's push loop; the one new move is
R3's witness, which shows that each id `i < QSZ` is in `free` because `free[i] == i`. Then
`lemma_safety` gives `safety()`.

## Part 3 · `add_buf`

Statement: take a free id, hand it to the device, and publish it in the avail ring; `None` and no
change when nothing is free.

### The struct invariant

**R5 · a struct invariant `ok(&self)` in `requires old(self).ok()` and `ensures final(self).ok()`**
changes the **context** at the start (`ok()` of the old value is known) and the **goal list** at
every return (`ok()` of the new value is a goal there). Nothing else is known about the fields: here
the count `n_open` says the stack is non-empty only through the conjunct that links the two. A
conjunct that some operation needs but `ok()` lacks shows up as a failure in that operation, which
is how you find `inv`'s conjuncts. Placeholders: `Park` with `open: Vec<u32>`, `n_open: u32`.

| Experiment | Verifier |
|---|---|
| off R5 `&&& self.n_open == self.open.len()` | ✗ precondition `let b = self.open.pop().unwrap();` · ✗ postcondition `r is Some ==> final(self).open@ == old(self).open@.drop_last(),` · ✗ postcondition `return None;` |

The `None` return fails too: without the link, `n_open == 0` says nothing about the stack. A lemma
that takes the struct by value, called as `proof { lemma_safety(*self); }`, speaks about `*self` as
it is on that line. That is why the exercise calls `lemma_safety` once before any change (for the
early return) and once after the last one.

### Free-running ring indices

**R6 · `x.wrapping_add(1)`** changes the **goal list**: an exec `x + 1` adds the overflow goal
`x + 1 < 2^32`, which no bound on a free-running counter can meet. `wrapping_add` adds no goal, and
its value is `(x + 1) % 2^32`. A ring position is then `x % N`, always below `N`. Placeholders:
`x: u32`, a ring of 4 (`u16` and `QSZ = 8` in the exercise, where `% 65536` plays `% 2^32`).

| Experiment | Verifier |
|---|---|
| probe `let bad: u32 = x + 1;` | ✗ overflow `let bad: u32 = x + 1;` · ✘ `x + 1 < 4294967296` |

## Part 4 · `get_used`

Statement: read the device's next used entry, reject an id the device does not own, and take an
owned one back into the free list.

### Validating what the device wrote

**R7 · `if b >= BAYS || !flags[b as usize] { … }`**: the left test changes the **context** of the
right one. `||` evaluates its right side only when the left side is false, so the read `flags[b]`
knows `b < BAYS`. A number that comes from outside (a driver, a device) is tested in that order:
the range first, then the table. Placeholders: `flags: &Vec<bool>` of length `BAYS`, `b: u32`.

| Experiment | Verifier |
|---|---|
| probe `if !flags[b as usize] \|\| b >= BAYS { return false; }` | ✗ precondition `if !flags[b as usize] \|\| b >= BAYS { return false; }` |

### Worked combinations

**W2 · R1 + R2: a count that mirrors a distinct list can take `+ 1`.** `n == open.len()` and the
entries are distinct bay numbers below `BAYS`, so `r2_bound` gives `n <= BAYS` and `n + 1` fits.
The exercise's `num_free + 1` needs `lemma_distinct_len` the same way.

| Experiment | Verifier |
|---|---|
| off W2 `r2_bound(open@);` | ✗ overflow `n + 1` · ✘ `n + 1 < 4294967296` |

**W3 · R5 + R6 + R7: a car leaves bay `b`.** `b` comes from outside, so it is checked before use:
in range, then occupied (R7). A bad `b` changes nothing; a good one clears the flag and steps the
wrapping counter (R6). `ok()` must carry the flags' length for the read and the write (R5): that
conjunct is W3's step inside `ok()`. The exercise does the same with the used id, and adds one
more check behind the flag: a device that hands back an id it does not hold would put it in the
free list twice (a double free), and `lemma_push`'s `requires` is where that shows.

| Experiment | Verifier |
|---|---|
| off W3 `&&& self.occupied.len() == BAYS` | ✗ precondition `if b >= BAYS \|\| !self.occupied[b as usize] { return false; }` · ✗ precondition `self.occupied.set(b as usize, false);` |
| off W3 `if b >= BAYS \|\| !self.occupied[b as usize] { return false; }` | ✗ postcondition `r <==> b < BAYS && old(self).occupied@[b as int],` · ✗ precondition `self.occupied.set(b as usize, false);` · ✘ `old(b) < BAYS()` |
| probe `self.served = self.served + 1;` | ✗ overflow `self.served = self.served + 1;` · ✗ postcondition `&& final(self).served == (old(self).served + 1) % 0x1_0000_0000,` · ✘ `(mut_ref_current(self)).served + 1 < 4294967296` |

## Traps

- **`inv` is found, not guessed.** Start with what the code touches (lengths, the count) and read
  each failure: a lemma's `requires` that is not met names the next conjunct. The xor (a free id is
  never device-owned, and back) is what makes a pop and a push keep everything else.
- **Distinctness is the whole point of the free list.** Without `no_duplicates()`, `num_free` and
  the size of `driver_owned()` drift apart, and a popped id may still be free.
- **The device's id is arbitrary.** Test `id >= QSZ` before reading `dev_owned[id]` (R7), and test
  ownership before pushing: an id that is already free would be handed out twice later.
- **Call each lemma on the right state.** `lemma_pop(self.free@)` goes before the pop;
  `lemma_safety(*self)` once before any change (early returns) and once after the last one.
- **A set `==` inside `safety()` needs `=~=` first** (R4); the same `==` written in an `ensures`
  does not.
- **Free-running indices wrap.** `avail_idx + 1` and `last_used + 1` overflow at `65535`: use
  `wrapping_add` (R6). `num_free + 1` is a count, so it needs a bound instead (W2).
- **Verus stops listing errors** in a function after a few ("not all errors may have been
  reported"). `./check verus H143` prints the last 25 lines of the output and only the message and
  location of each earlier error: for the rest use `./check -v verus H143`, or
  `tools/check-file <copy>` for an experiment.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| size of a list's set | `s.unique_seq_to_set();` (needs `s.no_duplicates()`) | R1 |
| distinct ids below `N` are at most `N` | `lemma_len_subset(s.to_set(), Set::<u16>::range(0, N));` | R2 |
| `t.contains(x)` for an edited `t` | `let k = choose\|k: int\| 0 <= k < s.len() && s[k] == x; assert(t[k] == x);` | R3, W1 |
| a set `==` inside a spec fn | `assert(a + b =~= c);` before it is needed | R4 |
| a struct invariant | `requires old(self).inv()`, `ensures final(self).inv()`; each conjunct found by a failure | R5 |
| a lemma about the current state | `proof { lemma_safety(*self); }` after the last change | R5 |
| a free-running ring index | `i.wrapping_add(1)`, slot `(i % QSZ) as usize` | R6 |
| an index from the device | `if id >= QSZ \|\| !self.dev_owned[id as usize] { return Err(Errno::EIO); }` | R7, W3 |
| `count + 1` for a count of distinct ids | a bound lemma first, then `+ 1` | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
