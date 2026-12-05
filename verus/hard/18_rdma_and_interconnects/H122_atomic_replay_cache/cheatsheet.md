# H122 · Duplicate atomics answered from the responder cache: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `u64`, `Vec` and its view `v@`,
`spec fn`, `proof fn`, structs, `&mut self` with `old`/`final`, `Ghost<T>` fields. **Seen before,
repeated here** so the sheet stands alone: unfolding a recursive spec fn that peels off the last
element with one `=~=` (M037, here on a `take` prefix), and an overflow-safe comparison where each
test is checked knowing the ones on its left (E133). **New here:** `match` on an enum whose
variants have named fields, `wrapping_add`, `Vec::set` on a `Vec` of pairs, a ring of 4 slots
indexed by `% 4`, a well-formedness predicate `wf` that you write yourself and that a constructor
gives and a method keeps, and an `Option` result specified with `is` and `->`.

**The model.** InfiniBand (IB) Architecture Vol 1, RC (reliable connected) transport only. On one
RC connection the *requester* sends requests, each stamped with a **PSN** (packet sequence number),
one more than the previous request's. Real PSNs have 24 bits and wrap; here they are untruncated
counts from 0, because the wrap is not this problem's subject (M224 and H121 handle it). The
*responder* executes requests in PSN order and keeps **epsn**, the expected PSN: the next request
it will execute. IB has two 8-byte **atomic** verbs (a *verb* is an operation software posts to the
network adapter) that operate on one 64-bit word of the responder's memory and return the word as
it was before (the *original* value): **FETCH_ADD** stores word + addend mod `2^64`, and
**CMP_SWAP** stores the swap value only if the word equals the compare value. The requester
retransmits a request when it does not hear back in time, so the responder can see a request a
second time (a *duplicate*). For a WRITE that is harmless, since writing the same bytes again
changes nothing. An atomic is **not idempotent**: adding twice adds twice. So IB's transport rules
(Vol 1, chapter 9) make the responder save the original values of its most recent atomics and
answer a duplicate from the saved copy without executing it again. How many it saves is the QP
attribute `max_dest_rd_atomic` in ibverbs (QP: queue pair, one end of the connection); the model
fixes it at 4, so `cache` has 4 slots. A request that is ahead of `epsn` (out of sequence) or older
than the saved ones gets a **NAK** (negative acknowledgement); the model returns `None` for both
and leaves `mem` and `epsn` alone. The proof needs the whole history, which hardware never stores:
the ghost `ops` is the requester's stream (`ops[j]` is request `j`), `mem0` is the starting memory,
`exec_all(mem0, ops.take(j))` is the memory after requests `0 .. j - 1` ran once each in order, and
`original(mem0, ops, j)` is the word request `j` finds at its target in that run.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H122` checks that.
To try a step of the exercise on its own, copy `solution.rs` or your `problem.rs` somewhere, edit
the copy, and run `tools/check-file <copy>`.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied under `final(self).wf()` | at the return, some conjunct of your `wf` does not hold for the new fields | the step that keeps that conjunct (the `lemma_exec_all_step` call for the memory part; the `cache.set` for the ring) |
| postcondition not satisfied under `r is Some ==> r->0 == original(…)` | on a path that returns `Some`, the value is not known to be the original word | answer from the slot, and say in `wf` what each slot holds (R6, W1) |
| postcondition not satisfied under `final(self).mem@ == exec_all(…)` | the solver cannot unfold `exec_all` on the longer prefix | call `lemma_exec_all_step` (R4) |
| precondition not satisfied on a `Vec` index, `v.set(…)` or a call | the index (or the callee's `requires`) is not known to be in range | a length or range fact in `wf` (R6) |
| possible arithmetic underflow/overflow | an exec `+` or `-` on `u64` may leave its range | `wrapping_add` where the wrap is meant (R2); order the tests (R8); a length bound in `wf` |
| assertion failed | the asserted fact is not known there | the step that would supply it |
| note: function body check: not all errors may have been reported | Verus stopped listing failures for this function | harmless: fix the listed ones and rerun |
| note: automatically chose triggers for this expression | information about a `forall`, not an error | nothing |

In the trees Verus writes `old(self)`/`final(self)` of `&mut self` as
`mut_ref_current(old(self))`/`mut_ref_future(old(self))`, a by-value parameter `x` as `old(x)`,
`v.len()` as `spec_vec_len(v)` and `v[k]` as `v.view().index(k)`.

---

## Part 1 · `apply_op` (milestone)

Statement: run one request on the memory: given `target(op) < mem.len()`, the new memory is
`apply(old memory, op)` and the result is the old word at the target.

### Matching the request

**R1 · `match d { Dish::Soup { bowls } => …, Dish::Pie { slices, .. } => … }`** changes the
**context**: each arm knows which variant `d` is and that the names it binds are `d`'s fields, so a
spec fn that matches the same way (`portions` in the guide, `target` and `apply` in the exercise)
unfolds by itself there. `..` skips the fields the arm does not use. Placeholders: the guide's
`enum Dish { Soup { bowls }, Pie { shelf, slices } }` and `portions(d)`.

| Experiment | Verifier |
|---|---|
| probe `assert(portions(d) == bowls);` | ✓ known |
| probe `assert(d is Soup);` | ✗ unknown |

The second probe sits in the `Pie` arm, where `d is Soup` is false.

### Wrapping addition

**R2 · `x.wrapping_add(y)`** changes the **context** and adds no overflow goal: the result is
`x + y` when that fits in a `u64` and `x + y - 2^64` otherwise, and the solver turns that into
`(x + y) % 2^64` by itself, which is how `apply` states FETCH_ADD. A plain exec `x + y` instead
adds the goal `x + y < 2^64`, which nothing guarantees. Placeholders: `x y z: u64`.

| Experiment | Verifier |
|---|---|
| probe `z = x + y;` | ✗ overflow `z = x + y;` · ✘ `x + y < 18446744073709551616` |
| off R2 `z = x.wrapping_add(y);` | ✗ postcondition `z == (x + y) % 0x1_0000_0000_0000_0000,` |
| probe `assert(z == x + y);` | ✗ unknown |

The last probe fails because the sum may have wrapped.

### Writing a slot

**R3 · `v.set(i, (a, b))`** on a `Vec<(u64, u64)>` changes the **context**: afterwards `v@` is the
old `v@` with entry `i` replaced, the same length, and every other entry unchanged. `v[i].1` reads
the second half of entry `i`. A value read **before** the `set` is the old entry, and after the
`set` the old entry is gone, so read what you need first. In the exercise this matters twice:
`apply_op` returns the word as it was before its write, and `handle` saves a pair in `cache`.
Placeholders: `v: &mut Vec<(u64, u64)>`, `i: usize`, `a b prev: u64`.

| Experiment | Verifier |
|---|---|
| off R3 `v.set(i, (a, b));` | ✗ postcondition `final(v)@ == old(v)@.update(i as int, (a, b)),` · ✘ `(mut_ref_future(old(v))).view() =~= (mut_ref_current(old(v))).view().update(old(i), (old(a), old(b)))` |
| probe `assert(v[i as int].0 == a);` | ✓ known |
| probe `assert(prev == v[i as int].1);` | ✗ unknown |

## Part 2 · `lemma_exec_all_step` (milestone)

Statement: running the first `j + 1` requests is running the first `j` and then applying request
`j`: `exec_all(m0, ops.take(j + 1)) == apply(exec_all(m0, ops.take(j)), ops[j])`.

**R4 · `assert(s.take(j + 1).drop_last() =~= s.take(j));`** changes the **context**. `exec_all`
(like `served` in the guide) peels off the last element, so unfolding it on `s.take(j + 1)` needs
"the first `j + 1` elements without the last one are the first `j`". The verifier does not see that
by itself: `=~=` makes it compare the two sequences element by element (extensionality), and
afterwards the unfolding works. That the last element of `s.take(j + 1)` is `s[j]` it already
knows. Placeholders: `s: Seq<Dish>`, `j: int` with `0 <= j < s.len()`.

| Experiment | Verifier |
|---|---|
| probe `assert(s.take(j + 1).last() == s[j]);` | ✓ known |
| off R4 `assert(s.take(j + 1).drop_last() =~= s.take(j));` | ✗ postcondition `served(s.take(j + 1)) == served(s.take(j)) + portions(s[j]),` |

## Part 3 · `wf`

Statement: write the body of `wf` (the stub is `true`). It is the invariant that `new` must give and
`handle` must keep, so it must hold for a fresh responder over any stream that `new`'s `requires`
allows, and it must be strong enough for `handle` to prove its `ensures`.

### The ring of saved results

**R5 · `% K` by a literal `K` as a ring index** changes the **context**: the solver knows
`x == K * (x / K) + x % K` and `0 <= x % K < K`, so it decides by itself which of a few consecutive
numbers share a slot. Of the last 3 numbers before `n`, the two nearest have slots other than
`n % 3`; `n - 3` has `n`'s slot. So writing slot `n % 3` overwrites exactly the entry of `n - 3`,
the one that leaves the window, and keeps the other two. In the exercise `K` is 4: saving request
`psn`'s pair in slot `psn % 4` evicts request `psn - 4`. Placeholders: `n: int` with `n >= 3`.

| Experiment | Verifier |
|---|---|
| probe `assert((n - 1) % 3 != n % 3 && (n - 2) % 3 != n % 3);` | ✓ known |
| probe `assert((n - 3) % 3 != n % 3);` | ✗ unknown |

The second probe is false: `n - 3` and `n` share a slot.

### The invariant

**R6 · a well-formedness predicate `wf()`** that the constructor gives (`ensures b.wf()`) and every
method keeps (`requires old(self).wf()`, `ensures final(self).wf()`) changes the **context** of
each method: at its start the method knows `wf` of the old value, and that is **all** it knows
about the fields. So `wf` must say everything a method needs: lengths for every index and `set`,
facts the constructor's `requires` gave about fields that never change, and what each slot of a
ring holds. A ring's content is a `forall` over the window, guarded by `0 <= j` so that the first
few calls, when fewer than `K` entries exist, ask nothing. Its `#[trigger]` marks the slot read as
the term whose occurrences instantiate the `forall` (ANNOTATION_EFFECTS, "Quantifiers and
triggers"). Placeholders: the guide's `struct Board { slots: Vec<u64>, count: u64, log:
Ghost<Seq<u64>> }`, a board over a kitchen's pass that shows the portions of the last 3 orders;
`log` holds every order's portions and order `j` sits in slot `j % 3`.

| Experiment | Verifier |
|---|---|
| off R6 `&&& self.slots.len() == 3` | ✗ postcondition `final(self).wf(),` · ✗ precondition `self.slots.set(s, x);` · ✗ precondition `Some(self.slots[(j % 3) as usize])` · ✘ `(mut_ref_future(old(self))).wf()` |
| off R6 `&&& forall\|j: int\| self.count - 3 <= j < self.count && 0 <= j ==> #[trigger] self.slots@[j % 3] == self.log@[j]` | ✗ postcondition `r is Some ==> r->0 == self.log@[j as int],` · ✘ `r.0 == old(self).log.index(old(j))` |

Without the length, `set` and the read in `w1_recall` are not known to be in range, and `r6_post`
cannot show the ring part of `wf` for the new value. Without the `forall`, `w1_recall` does not
know what its slot holds.

## Part 4 · `new`

Statement: from a memory `mem` and a ghost stream `ops` whose length fits in a `u64` and whose
targets all lie inside `mem`, build a responder with `epsn == 0`, `mem` and `mem0` both equal to the
given memory, `ops` the given stream, 4 cache slots, and `wf`. No entry of its own: with the right
`wf` it is one struct literal. At `epsn == 0`, `exec_all(mem0, ops.take(0))` is `mem0` after one
unfolding (the prefix is empty), and the ring's window holds no `j >= 0`. `Ghost(mem@)` may come
after `mem` has moved into the struct: ghost code reads the parameter's value.

## Part 5 · `handle`

Statement: for `op == ops[psn]`, keep `wf` (and `ops`, `mem0`, 4 cache slots). Return `Some`
exactly when `epsn - 4 <= psn <= epsn`, and then the value is `original(mem0, ops, psn)`. `epsn`
grows by one exactly when `psn == epsn`. `mem@` is always the run of the first `epsn` requests, and
is unchanged unless `psn == epsn`. So a duplicate inside the window is answered without running it
again, and anything else leaves `mem` and `epsn` alone. The ensures say nothing direct about
`cache` on those paths: it is constrained only through your `wf`.

### The result

**R7 · `ensures r is Some <==> P, r is Some ==> r->0 == e`** on an `Option` result changes the
**goal list**: every return proves both clauses for the value it returns. `r is Some` tests the
variant and `r->0` reads the value inside. The `<==>` rules out "always `None`", which would
satisfy the second clause alone. Placeholders: `v: &Vec<u64>`, `i: u64`.

| Experiment | Verifier |
|---|---|
| probe `return None;` | ✗ postcondition `r is Some <==> i < v.len(),` · ✘ `r is Some == (old(i) < spec_vec_len(old(v)))` |

### The window test

**R8 · `t < n && n - t <= 3`** asks "is `t` one of the last 3 numbers before `n`?" in exec `u64`
code. Each test is checked knowing the ones on its left, so `n - t` cannot underflow once `t < n`
has passed. `t + 3 >= n` can overflow, and `n - t` on its own can underflow. Placeholders:
`t n: u64`.

| Experiment | Verifier |
|---|---|
| probe `let bad = t + 3 >= n;` | ✗ overflow `let bad = t + 3 >= n;` · ✘ `t + 3 < 18446744073709551616` |
| probe `let bad = n - t <= 3;` | ✗ overflow `let bad = n - t <= 3;` · ✘ `0 <= n - t` |

### Worked combination

**W1 · R6 + R7 + R8:** a waiter asks the board again for order `j`. If `j` is one of the last 3
orders (R8's test), answer from slot `j % 3`, whose content R6's `wf` gives; otherwise answer
`None`. Nothing is written: the instance of the ring `forall` at `j` is all the proof there is.

| Experiment | Verifier |
|---|---|
| probe `assert(self.slots@[(j % 3) as int] == self.log@[j as int]);` | ✓ known |

`handle`'s duplicate case is W1 with 4 slots and a pair in each slot. Its new-request case adds what
the board's `r6_post` does (write the slot of the newest entry, count one more) plus the memory:
`lemma_exec_all_step` (R4) and `apply_op` (R1, R2, R3).

## Traps

- **`wf` is all `handle` knows.** Facts that only `new`'s `requires` stated (the stream's length
  bound, every target inside the memory) are gone by the time `handle` runs, unless `wf` restates
  them. The ghost fields never change, so restating them is all it takes.
- **`epsn + 1` can overflow** unless `wf` bounds the stream: `psn == epsn < ops.len() <= u64::MAX`
  leaves room for one more.
- **Do not run a duplicate again.** FETCH_ADD would add twice and CMP_SWAP might now see a
  different word. The spec says `mem` is unchanged on every path except `psn == epsn`.
- **Answer a duplicate from the slot, not from memory.** The word may have changed since request
  `psn` ran; the slot holds the value it returned then.
- **Read the old word before the write** in `apply_op` (R3): after `mem.set` the old value is gone.
- **`v + addend` overflows.** FETCH_ADD wraps: `v.wrapping_add(addend)` (R2).
- **Order the window tests** (R8): `psn < self.epsn && self.epsn - psn <= 4`. The other order, or
  `psn + 4 >= self.epsn`, gives "possible arithmetic underflow/overflow".
- **Guard the ring with `0 <= j`.** Before 4 requests have run, `epsn - 4` is negative, and a
  negative `j` has no slot that `new` could have filled.
- **`exec_all` does not unfold by itself on `ops.take(psn + 1)`** (R4). Call
  `lemma_exec_all_step`; it is about ghost values only, so it may come before or after the write.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| act on each kind of request | `match op { AtomicOp::FetchAdd { idx, addend } => …, AtomicOp::CmpSwap { idx, compare, swap } => … }` | R1 |
| add mod `2^64` | `v.wrapping_add(a)` | R2 |
| replace one pair in a `Vec` | `v.set(i, (a, b));` (read the old entry first) | R3 |
| the second half of a pair | `v[i].1` | R3 |
| unfold a last-element spec fn on a `take` prefix | `assert(s.take(j + 1).drop_last() =~= s.take(j));` | R4 |
| which slot an entry evicts | `n % K` is the slot of `n - K`; nearer entries keep theirs | R5 |
| a ring's content in `wf` | `forall\|j: int\| n - K <= j < n && 0 <= j ==> #[trigger] r@[j % K] == …` | R6 |
| what a method may assume | only `wf` (and its own `requires`): put every needed fact in `wf` | R6 |
| specify an `Option` result | `r is Some <==> P, r is Some ==> r->0 == e` | R7 |
| "one of the last `K` before `n`" in `u64` | `t < n && n - t <= K` | R8 |
| answer from the ring | `Some(r[(t % K) as usize])` after R8's test | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
