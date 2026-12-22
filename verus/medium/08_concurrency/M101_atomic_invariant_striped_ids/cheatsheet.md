# M101 · Striped ID allocator on a raw atomic: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, structs, `u64`, `spec fn`, `proof { }`
blocks, `Seq` (`push`, `last`). From M086: `Tracked<T>` and `Ghost<T>` in results and patterns, and
`let tracked`. From E075: `open_atomic_invariant!` around one atomic operation on a `PAtomicU64`.
From M095: a ghost set with its authority `GhostSetAuth<T>` and its one-element receipts
`GhostSingleton<T>`. **New here:** making the atomic and its invariant yourself
(`AtomicInvariant::new`), an invariant whose content has several parts, and moving tracked values
into and out of an `open_atomic_invariant!` block.

**Terms.** A **stripe** is one of several counters that share the work of a single one, so that
threads do not all wait for the same memory cell. The exercise calls it a **lane**. An
`AtomicInvariant<K, V, P>`, the **box**, is a ghost object that threads share. It has a **constant**
of type `K`, fixed when the box is made, and a **content** of type `V`, which a thread may change
while it is inside the box. `P` gives the rule `P::inv(constant, content)`, which holds whenever no
thread is inside. The memory model is sequentially consistent: all threads see one common order of
the atomic operations.

**Three numbers, three words.** The **lane** is 0 to 3. The **value** is what the atomic holds, and it
is the next id. The **index** `n` of an id is its position in the lane, counted from 0: the id with
index `n` is `id_at(lane, n)`, which is `lane + 4 * n`, wrapped at `2^64`.

**What the box of a lane holds.** The content `LaneState` has four parts, and `inv` ties them
together:

| Part | Kind | What `inv` says about it |
|---|---|---|
| `perm: PermissionU64` | tracked | it belongs to the atomic `k.atomic`, whose value is `id_at(k.lane, next)`, the next id |
| `issued: GhostSetAuth<nat>` | tracked | its id is `k.issued`, and it has exactly the indexes below `next` |
| `spent: GhostSubset<int>` | tracked | its id is `k.spent`, and it has exactly `next` tickets |
| `next: nat` | ghost | the index of the next id, so also how many ids the lane has handed out |

**What a receipt buys.** `r.0 % 4 == lane` alone would also hold for an allocator that returns the
same id every time. So `alloc_id` also returns a receipt for the index `n` of its id, and
`r.0 == id_at(lane, n)`. The ghost set gives only one receipt for each `n`. Two receipts of one lane
therefore have different indexes, and `repeats_are_far_apart` shows that their ids can be equal only
if these indexes are at least `2^62` apart (the atomic has wrapped around in between).

**What a ticket buys.** Receipts alone leave a gap. Your ghost code could use up `2^62` indexes in one
call, and then the value may stay as it is, because the id with index `n + 2^62` is the id with index
`n`. So the box counts tickets, and `next` is that count. `alloc_id` gets one ticket and cannot make
another: only the authority of the ticket set can, and `new_lane` gives that **desk** to the caller.
So each call moves `next` by exactly one, and the value by 4. An `int` in a ticket is only its name,
chosen by the owner of the desk. It says nothing about the index.

**Operations** used here, with the facts they add. `@` on a `Tracked<X>` gives the `X` inside, and `@`
on a receipt or ticket gives its element. So for the result `r` of `alloc_id`, `r.1@` is the receipt
and `r.1@@` is its index `n`. For the result of `new_lane`, `r.1@` is the desk and `r.1@@` the set of
the tickets made so far.

| Call | Needs | Gives |
|---|---|---|
| `PAtomicU64::new(x)` | | the atomic `at` and `Tracked(perm)`, with `perm.view().patomic == at.id()` and `perm.view().value == x` |
| `at.load(Tracked(&perm))` | `perm` is for `at` | the value |
| `at.swap(Tracked(&mut perm), v)` | the same | the old value; `perm` has `v` |
| `at.fetch_add_wrapping(Tracked(&mut perm), d)` | the same | the old value; `perm` has old + `d`, minus `2^64` if that is too large |
| `AtomicInvariant::new(k, v, ns)` (proof) | `P::inv(k, v)` | a box with constant `k` and namespace `ns` |
| `GhostSetAuth::new(Set::empty())` (proof) | | a pair: the authority `auth` of a new empty set, and a `GhostSubset` `sub` that owns all its elements, so none yet; `sub.id() == auth.id()` |
| `auth.insert(x)` (proof) | `x` is not in `auth@` | the receipt `s` for `x`: `s@ == x`, `s.id() == auth.id()`; `auth@` now has `x` |
| `sub.combine_singleton(t)` (proof) | `t.id() == sub.id()` | `sub@` now has `t@`, which it did not have before; `t` is used up |

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M101` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| precondition not satisfied at `AtomicInvariant::new(..)`, pointing into `invariant.rs` | `P::inv(k, v)` is not known for the constant and the content you give | make the parts fit each other (R2, W1); put `assert(P::inv(k, v));` just above to see which part fails |
| Cannot show invariant holds at end of block (pointing at the whole block) | the changed content does not satisfy `P::inv` | change every part in the same block (R3); put `proof { assert(P::inv(k, st)); }` last in the block to see which part fails |
| `trait function (note: expand-errors is currently limited …)` under one of these | the tree does not open `inv` here | the `assert` from the two rows above |
| precondition not satisfied at `insert(..)` | the index is not known to be new to the set (did you insert the id, or the ticket's name?) | insert the index that `inv` keeps out of the set (R5) |
| precondition not satisfied at `fetch_add(..)` | this version must not wrap, and nothing bounds the value | `fetch_add_wrapping` |
| postcondition not satisfied on the clause about `r.0` | the id and the receipt are not known to have the same index `n` | insert the old `next`, before it moves (R5) |
| postcondition not satisfied on the clause about `r.1@.id()` (`new_lane`) | the desk and `spent` in the constant are from different ghost sets | both halves of one `GhostSetAuth::new` (W1) |
| postcondition not satisfied on `r.0.wf()`, tree `r.0.inv.namespace() == 101 ✘` | the box has another namespace | the last argument of `AtomicInvariant::new` (R2) |
| open_atomic_invariant cannot contain more than one atomic operation | another thread may run between two atomic operations, so a block may have only one | use the result of that one operation (R3) |
| E0381 ``used binding `receipt` isn't initialized`` | the block does not assign the variable that you declared before it | assign it in the block's `proof { }` (R4) |
| E0425 ``cannot find value `receipt` in this scope`` | it is declared inside the block | declare it before the block (R4) |
| E0382 ``use of moved value: `t` `` | one ticket is used twice | one `combine_singleton` per call (R6) |
| E0308 ``expected `GhostSingleton<int>`, found `GhostSingleton<nat>` `` | a receipt where a ticket belongs | spend `t`, return the receipt (R5, R6) |
| `cannot mutate exec-mode place in proof-code` | the receipt is declared with a plain `let` | `let tracked receipt;` (R4) |
| E0308 `mismatched types` at `st.next = st.next + 1;` | ghost code outside `proof { }` | put the ghost steps into `proof { }` (R3) |
| E0308 `mismatched types` at the open macro, `s.inv` or `s.inv@` | the macro needs a reference to the box itself | `s.inv.borrow()` (R3) |
| E0308 `mismatched types` at `LaneKey { .. }`, `LaneState { .. }` or `AtomicInvariant::new(..)` | a `u64` where an `int` is needed; or a tracked value made with a plain `let` | `lane as int`; `let tracked` (W1) |
| ``cannot call function `…::new` with mode proof`` | a ghost set made with a plain `let` | `let tracked (issued, _) = …` (W1) |
| ``cannot call function `…::combine_singleton` with mode proof`` | ghost code outside `proof { }` | put it into `proof { }` (R3) |
| `The Verus types 'nat' and 'int' can only be used in ghost code` | the constant is made with a plain `let` | `let ghost k = …` (R2) |
| `expression has mode spec, expected mode proof` at `AtomicInvariant::new` | the content is a `let ghost` | `let tracked st = …` (W1) |

---

## Part 1 · `new_lane`

Statement: given `lane < 4`, return a `Lane` and its ticket desk. The `Lane` satisfies `wf()` (its box is
about its own atomic, its lane is 0 to 3, its namespace is 101), and its constant has this `lane`. The
desk is the authority of the lane's ticket set, still empty. The other parts of the constant and the
content are your choice, as far as `inv` allows.

### The atomic and its permission

**R1 · `let (at, Tracked(perm)) = PAtomicU64::new(x);`** changes the **context**: `at` is a new atomic
that holds `x`, and `perm` is its one permission, with `perm.view().patomic == at.id()` and
`perm.view().value == x`. The pattern `Tracked(perm)` takes the permission out of its wrapper. There
is no step to toggle. Placeholders: `x: u64`.

| Experiment | Verifier |
|---|---|
| probe `assert(perm.view().patomic == at.id() && perm.view().value == x);` | ✓ known |
| probe `let (at, _) = PAtomicU64::new(x);` | ✗ postcondition `r.1@.view().patomic == r.0.id(),` · ✘ `r.1.view().patomic == r.0.id()` |

The second probe makes another atomic with the same value and keeps the old `perm`: the permission
is for the first atomic only.

### Making the box

**R2 · `let tracked inv = AtomicInvariant::new(k, v, ns);`** moves the content `v` into a new box. It
adds the **goal** `P::inv(k, v)`; then the **context** has `inv.constant() == k`. Verus takes `P` from
the type that `inv` must have, here the type of the struct field. `k` is ghost, so it may hold
`int`s and ids. The namespace `ns` is an `int` that matters only when one box is opened inside
another. The exercise fixes it in `wf()`. Placeholders: `Gauge`, a value that is at most a cap; `k = (at.id(), 100)`.

| Experiment | Verifier |
|---|---|
| off R2 `if y > 100 { y = 100; }` | ✗ precondition `let tracked inv = AtomicInvariant::new(k, perm, 7);` |
| probe `let ghost k = (at.id(), 200int);` | ✗ postcondition `g.inv@.constant() == (g.at.id(), 100int),` · ✘ `g.inv.constant().1 =~= 100` |
| probe `assert(GaugePred::inv(k, perm));` | ✓ known |

With the cap 200 the box can still be made, since `y <= 100 <= 200`. But the constant is part of what
the caller relies on, and the `ensures` asks for 100.

### Worked combination

**W1 · R1 + R2 + R5, with a content of several parts:** make the atomic, a ghost set and a receipt
from it, then the content with `let tracked st = PrizeState { p: perm, gift };`. The constant names
the parts by their ids. `GhostSetAuth::new` gives two halves with the same id: the authority, and a
`GhostSubset` that owns the elements the set starts with. Placeholders: `Prize`, a flag with a gift for the first thread that sets it.

| Experiment | Verifier |
|---|---|
| probe `assert(_all.id() == auth.id() && _all@.len() == 0);` | ✓ known |
| off W1 `proof { gift = Some(auth.insert(7)); }` | ✗ precondition `let tracked inv = AtomicInvariant::new(k, st, 7);` |
| probe `let tracked (auth, _) = GhostSetAuth::<int>::new(Set::empty());` | ✗ precondition `let tracked inv = AtomicInvariant::new(k, st, 7);` |
| probe `assert(PrizePred::inv(k, st));` | ✓ known |

The third row makes a second ghost set, and its id goes into the constant. The gift is a receipt of
the first set, so `inv` is false.

The exercise has two ghost sets. Of the set of indexes you need only the authority, for the box. Of the
set of tickets you need both halves: the box gets the `GhostSubset`, and the caller the authority.

## Part 2 · `alloc_id`

Statement: given a `Lane` with `wf()` and one ticket of it, take the next id. The result is the id, and
a receipt for its index `n`: `r.0 == id_at(lane, n)`, and the receipt belongs to this lane's set.
Other threads may take ids at the same time.

### One step for all parts

**R3 · `open_atomic_invariant!(x.inv.borrow() => st => { … })`** with several parts in the content.
Inside the block the **context** has `P::inv(k, st)` for the content `st`, which is yours to change.
At the end of the block `P::inv(k, st)` is a **goal** for the changed `st`. The block has one atomic
operation, on `&mut st.p`; the other parts follow in `proof { }`, where a ghost field is assigned
with `=`. Other threads see the block as one step. After it nothing is known about the atomic's
value, only about what you carried out. Placeholders: `Latest`, an atomic and the ghost list `log` of
everything written to it, with `st.p.view().value == st.log.last()`.

| Experiment | Verifier |
|---|---|
| off R3 `old = x.at.swap(Tracked(&mut st.p), v);` | ✗ assertion `assert(LatestPred::inv(x.inv@.constant(), st));` · ✗ postcondition `r.0 == r.1@.last(),` · ✘ `st.p.view().value == st.log.last()` |
| probe `assert(st.p.view().value == st.log.last());` | ✗ assertion `assert(st.p.view().value == st.log.last());` |
| off R3 `before = st.log;` | ✗ postcondition `r.0 == r.1@.last(),` · ✘ `r.0 == r.1.last()` |
| off R3 `st.log = st.log.push(v);` | ✗ assertion `assert(LatestPred::inv(x.inv@.constant(), st));` · ✘ `st.p.view().value == st.log.last()` |
| probe `let again = x.at.load(Tracked(&st.p));` | ✗ Verus refuses the block: "open_atomic_invariant cannot contain more than one atomic operation" |

The first probe sits between the swap and the ghost code: there the rule is broken, which is allowed
inside the block. The guide's last line in the block, `assert(LatestPred::inv(…));`, only repeats the
goal. Without it the same mistakes give "Cannot show invariant holds at end of block", with no
hint about the part that fails. The tree of the `assert` marks that part.

### Taking the receipt out

**R4 · a tracked value leaves the block** through a variable declared before it: `let tracked got;` (or
with a start value), assigned in the block's `proof { }`. The **context** keeps what was known about it.
A tracked value cannot be copied, so afterwards the content no longer has it, and the **goal** at the
end of the block must hold without it. Placeholders: `Prize`, whose rule needs the gift only while
the flag is 0; `opt.tracked_take()` moves the value out of an `Option` that is `Some`, leaving `None`.

| Experiment | Verifier |
|---|---|
| probe `assert(st.gift is Some);` | ✓ known |
| off R4 `got = Some(st.gift.tracked_take());` | ✗ postcondition `r.0 ==> r.1@ is Some && r.1@->0.id() == x.inv@.constant().1,` · ✘ `r.1 is Some` |
| probe `assert(was == 0 ==> st.gift is None);` | ✓ known |

In `alloc_id` the receipt does not come out of the content: `insert` (R5) makes it in the block. It
leaves the block in the same way.

### A receipt for a new index

**R5 · `let tracked s = used.insert(top);`** changes the **context**: `used@` now has `top`, and `s` is
the only receipt for it. It adds the **goal** that `top` is not in `used@` yet. A rule for the whole
set, "exactly the numbers below `top`", supplies that; after the insert the same rule holds for
`top + 1`. Placeholders: `used: &mut GhostSetAuth<int>`, numbers from 10 up.

| Experiment | Verifier |
|---|---|
| off R5 `forall\|x: int\| #[trigger] old(used)@.contains(x) <==> 10 <= x < top,` | ✗ precondition `let tracked s = used.insert(top);` · ✗ postcondition `forall\|x: int\| #[trigger] final(used)@.contains(x) <==> 10 <= x < top + 1,` |
| probe `assert(!used@.contains(top));` | ✓ known |
| probe `let tracked twice = used.insert(top);` | ✗ precondition `let tracked twice = used.insert(top);` |

In the exercise `inv` has the rule, `st.issued` is the authority, and `st.next` plays the part of
`top`. So `st.next` must move up in the same block.

### Spending the ticket

**R6 · `pot.combine_singleton(coin);`** moves a tracked `coin` into the `pot`, a `GhostSubset`, which
owns any number of elements of one ghost set. It adds the **goal** `pot.id() == coin.id()`. Then the
**context** knows that `pot@` has `coin@`, and that it was not there before: nobody else can own that
element. So `pot@.len()` goes up by exactly one. Placeholders: `pot`, `coin`, with `nat` elements.

| Experiment | Verifier |
|---|---|
| probe `assert(!pot@.contains(coin@));` | ✗ unknown |
| off R6 `pot.combine_singleton(coin);` | ✗ postcondition `final(pot)@.len() == old(pot)@.len() + 1,` |
| probe `assert(!old(pot)@.contains(coin@) && pot@.contains(coin@));` | ✓ known |
| probe `pot.combine_singleton(coin);` | ✗ Verus refuses the second use: "use of moved value: `coin`" |

The first probe stands before the step: two pieces of one set are known to differ only after a call
says so. The last one stands after it: the coin is gone, so one coin counts once. In the exercise the
pot is `st.spent` and the coin is your ticket. `next` is the length of the pot, so it moves up by one
in the same block.

## Traps

- **All parts change in one block.** The add in one block and the ghost code in a second one fails
  in both: between the two blocks another thread could take the same id (R3).
- **Insert first, then move `next`.** After `st.next = st.next + 1;`, inserting `st.next` gives a
  receipt for the next caller's index: the clause about `r.0` fails, and so does the rule for the
  set (R5).
- **The result of `fetch_add_wrapping` is the old value.** It is your id. The new value of the atomic
  is the next caller's id.
- **Insert the index, not the id.** `st.issued` has indexes. The id is already in the result (R5).
- **Wrapping keeps the lane.** `2^64` is a multiple of 4, so `id % 4` stays the same when the value
  wraps, and `id_at` wraps in the same way. No proof step is needed.
- **A plain load fails, whatever the ghost code does.** The value stays, so `next` may move only by a
  multiple of `2^62`. You have one ticket, so it moves by one or not at all. If it does not move, no
  new index is free for the receipt. An add of 8 fails in the same way: it needs two tickets.
- **The new atomic starts at `lane`, not at 0.** The value must be `id_at(lane, 0)` when `next` is 0
  (R2).
- **The constant is fixed.** It cannot follow the atomic. What changes (`next`, the sets) belongs in
  the content.
- **`two_lanes` returns `None` if a thread fails.** `join` gives `Err` then, and nothing is known.
  Your functions have no such excuse: neither returns an `Option`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a new atomic and its permission | `let (at, Tracked(perm)) = PAtomicU64::new(x);` | R1 |
| a new empty ghost set | `let tracked (auth, all) = GhostSetAuth::<int>::new(Set::empty());` (`_` for a half you do not need) | W1 |
| a constant for the box | `let ghost k = …;` with `at.id()`, `auth.id()`, `x as int` | R2, W1 |
| a content with several parts | `let tracked st = PrizeState { p: perm, gift };` | W1 |
| make the box | `let tracked inv = AtomicInvariant::new(k, st, 7);` (goal: `P::inv(k, st)`) | R2 |
| store the box in a struct | `Tracked(inv)` | R2 |
| open the box of a struct | `open_atomic_invariant!(x.inv.borrow() => st => { … });` | R3 |
| change the value | one operation, e.g. `old = x.at.swap(Tracked(&mut st.p), v);` | R3 |
| change a ghost field | `proof { st.log = st.log.push(v); }` in the same block | R3 |
| see which part of the rule fails | `proof { assert(P::inv(k, st)); }` at the end of the block; `assert(P::inv(k, st));` before `new` | R3, R2 |
| take a tracked value out of the block | `let tracked got;` before it, `proof { got = …; }` in it, `Tracked(got)` after it | R4 |
| a receipt for a new index | `s = used.insert(top);` (goal: `top` is not in the set) | R5 |
| use up a ticket | `proof { pot.combine_singleton(coin); }` (`pot@.len()` goes up by one) | R6 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
