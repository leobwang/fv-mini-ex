# H050 · N threads, one counter: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `for` loops with invariants, `Vec`, `Seq`,
recursive `spec fn`, `proof fn`, `proof { }` blocks. From E073: a ghost variable is two tracked halves
with the same `id()`, `GhostVarAuth<T>` (the authority) and `GhostVar<T>`; `agree` says that their
values are equal, and `update` changes both. From E074: `spawn`, `h.predicate(v)`, `join`. From E076:
`struct_with_invariants!` and `atomic_with_ghost!`. M102 is this problem with two threads: do it
first. **New here:** a tracked `Map` of ghost variables stored with an atomic, `forall`s with two
triggers, inductions over all entries of a map, and a loop that starts threads.

**Terms.** A thread's **contribution** is a ghost variable that holds what this thread has added so
far. Nobody else can change it, because an `update` needs both halves and the thread has one of
them. The **authorities** of all contributions are in the map `g`, stored with the atomic, and the
invariant `tally` relates them to the value `v` of `count`. `@` on a `Tracked<X>` gives the `X`
inside, and `@` on a half gives its value, so `out@@` is the value of the returned half. A `Loc` is
the type of `id()`. An `Arc<X>` is a shared pointer to one `X`. `c.clone()` copies only the pointer,
so the clone refers to the same `X`. That is why `d.ids@` and `c.ids@` agree for a clone `d` of `c`,
and why all threads add to the same `count`. The memory model is sequentially consistent: all threads
see one common order of the atomic operations, and each operation is one step.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H050` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| precondition not satisfied, with the error on the borrow or the remove alone: `g.tracked_borrow_mut(i)` | the key is not known to be in the map | the invariant says so for every `i` below `n` (R3, R6), or a loop invariant does (R1) |
| the same, with the error on the whole expression `g.tracked_borrow_mut(i).update(..)` or `… .agree(..)` | the two halves are not known to have the same id | the invariant says which id entry `i` has (R2, R6); probe `assert(g[i].id() == f.id());` |
| precondition not satisfied on `atomic_with_ghost!`, ✘ on `… + operand <= 18446744073709551615` | the `fetch_add` may overflow | a fact in the ghost block that bounds `next` (R7) |
| Cannot show invariant holds at end of block | the invariant is not known for the new value and the new `g` | the tree marks the part: a sum (R4), or a `contains_key` (R3) |
| postcondition not satisfied on a recursive sum, or on a clause about all `i` | the fact needs induction, and the verifier does not do induction by itself | a `proof fn` that calls itself at `n - 1` (R4, R5) |
| invariant not satisfied at end of loop body, on a `forall` about `hs[j].predicate(t)` | the new handle promises too little, or it is not known where it was pushed | the closure's `ensures`, the length of `hs` (R8) |
| unable to prove post-condition of closure | the closure's body does not do what its own `ensures` says | the body (R8) |
| E0308 mismatched types on the field `count` of the struct, ``expected `AtomicU64<(Ghost<...>, u64), …>` `` | the constant `k` given to `AtomicU64::new` has another type than the fields after `with` | `Ghost((Ghost(ids), n))`: the first part is a `Ghost`, and `n` is not cast to `int` (R9) |
| ``cannot borrow `f` as mutable, as it is not declared as mutable`` | the parameter pattern `Tracked(f)` is not mutable | `let tracked mut mine = f;` (R6) |
| `The Verus types 'nat' and 'int' can only be used in ghost code` | a ghost step in an exec loop, outside `proof { }` | wrap it in `proof { }` (W1) |
| `borrowed data escapes outside of function` on `spawn` | the closure's body uses `c`, a reference that the thread may not keep | clone the `Arc` first and use the clone (R8) |
| E0597 `` `d` does not live long enough `` | the closure has no `move` | `move \|\|` (R8) |

In the trees, `m.dom().to_iset().contains(i)` is `m.contains_key(i)`, `m.index(i)` is `m[i]`,
`x.view()` is `x@`, `mut_ref_current(old(m))` is `old(m)` and `mut_ref_future(old(m))` is `final(m)`.

---

## Part 1 · `tally`

Statement: write the predicate that is always true of the value `v` of `count`, the map `g` of the
stored authorities, the ids and the number of threads `n`. It must be strong enough for
`tally_is_total` (Part 2), `start` must establish it (inside `wf()`), and `inc` must keep it.

### Quantifiers over a map

**R3 · `#[trigger]` and `#![trigger …]`** decide when a `forall` in the **context** is used: only when
a term of the trigger's shape is mentioned. A `forall` over a map's entries says that the key is
there and that the entry is such and such, and later steps mention sometimes `m.contains_key(i)` and
sometimes `m[i]`. `#![trigger m[i]] #![trigger m.contains_key(i)]` at the start of the body gives
two separate triggers, and either mention is enough. Placeholders: `m: Map<int, int>`, `n: int`; the
first fn has only the trigger `m.contains_key(i)`, the second has both.

| Experiment | Verifier |
|---|---|
| probe `assert(m[0] < 6);` | ✗ unknown |
| off R3 `assert(m.contains_key(0));` | ✗ postcondition `m[0] <= 5,` |
| probe `assert(m[0] <= 5);` | ✓ known |
| probe `assert(m.contains_key(1));` | ✓ known |

The first probe asks in the fn with one trigger, before the assert that mentions the key.

## Part 2 · `tally_is_total`, the milestones and `sum_of_ones`

Statement: four inductions on `n`. `tally_is_total` gives `count` its meaning: from `tally` and all `n`
halves it follows that `v` is the sum of their values. The two milestones are for `inc` (and one also
for `start`): how the sum over `g` changes with one entry, and that `tally` keeps `v` at most `n`.
`sum_of_ones` says that `n` halves of value 1 have the sum `n`.

### Induction on the number of entries

**R4 · a recursive call in a `proof fn`** changes the **context**: it adds the statement for `n - 1`.
The verifier unfolds a recursive spec fn only one level, so it cannot prove a fact about
`evens(m, n)` for a general `n` alone. `decreases n` is needed, and the call sits under `if n > 0`.
Placeholders: `evens(m, n)` counts the even values among `m[0], …, m[n - 1]`.

| Experiment | Verifier |
|---|---|
| off R4 `r4_bound(m, n - 1);` | ✗ postcondition `evens(m, n) <= n,` |
| off R4 `r4_same(m, k, x, n - 1);` | ✗ postcondition `evens(m.insert(k, x), n) == evens(m, n),` |
| probe `assert(n > 1 ==> evens(m.insert(k, x), n - 1) == evens(m, n - 1));` | ✗ unknown |

The second lemma says that an entry outside `0..n` does not matter. The verifier does not see that
either. `lemma_sum_update` states both at once: a change at `i` inside the range counts, and a change
outside does not.

### Comparing all pairs of halves

**R5 · a recursive `agree`** changes the **context**. `agree` compares one authority with one half.
`m.tracked_borrow(i)` lends an entry out of a tracked map (**goal**: `m.contains_key(i)`). The proof fn
compares the last pair and calls itself for the others. Placeholders: `auths`, `halves` are the maps of
authorities and halves, every `auths[i]@` is at most `v`.

| Experiment | Verifier |
|---|---|
| probe `assert(halves[n - 1]@ <= v);` | ✗ unknown |
| off R5 `auths.tracked_borrow(n - 1).agree(halves.tracked_borrow(n - 1));` | ✗ postcondition `forall\|i: int\| 0 <= i < n ==> (#[trigger] halves[i])@ <= v,` |
| off R5 `r5_below(auths, halves, v, n - 1);` | ✗ postcondition `forall\|i: int\| 0 <= i < n ==> (#[trigger] halves[i])@ <= v,` |

In the guide the bound `v` is the same for `n - 1`. In `tally_is_total` and `tally_at_most_n` it is
not: `tally` is an equation about `v`, so the recursive call needs the count without the last thread.

## Part 3 · `start`

Statement: given `n`, return the counter with `count == 0`, `n` authorities in its map, and the map of
the `n` halves, each with the value 0 and with the id that `ids` gives for its thread.

### Putting entries into a tracked map

**R1 · `tracked_insert`, `tracked_remove`** change the **context**: insert moves a tracked value into the
map under a key, and remove moves it out (**goal**: the key is there). The other entries stay. Keys
are `int`, so write `i as int` for an exec `i`. Placeholders: `a`, `b` are tracked maps of halves.

| Experiment | Verifier |
|---|---|
| off R1 `b.tracked_insert(i, a.tracked_remove(i));` | ✗ postcondition `final(b).contains_key(i),` · ✗ postcondition `final(b)[i] == old(a)[i],` · ✗ postcondition `!final(a).contains_key(i),` |
| probe `let tracked again = a.tracked_remove(i);` | ✗ precondition `let tracked again = a.tracked_remove(i);` |
| probe `assert(forall\|j: int\| j != i && old(a).contains_key(j) ==> a.contains_key(j) && a[j] == old(a)[j]);` | ✓ known |

### Worked combination

**W1 · R1 + R3 in a loop:** make `n` ghost variables, keep their authorities in a map `g` and their ids
in a ghost `Seq` named `log`. The invariant is the ensures with `i` for `n`, plus `log.len() == i`,
which says where the next id lands. `Map::tracked_empty()` makes an empty tracked map.

| Experiment | Verifier |
|---|---|
| off W1 `log = log.push(a.id());` | ✗ invariant maintained `log.len() == i,` · ✗ invariant maintained `0 <= j < i ==> g.contains_key(j) && g[j].id() == log[j] && g[j]@,` |
| off W1 `g.tracked_insert(i as int, a);` | ✗ invariant maintained `0 <= j < i ==> g.contains_key(j) && g[j].id() == log[j] && g[j]@,` |

The exercise keeps the second halves too, in a second map, and has a sum in its invariant. That the
insert at key `i` leaves the sum over `0..i` alone is R4's second lemma again.

### Building the atomic

**R9 · `AtomicU64::new(Ghost(k), v, Tracked(g))`** has the **goal** that the struct's invariant holds for
the first value `v` and the ghost state `g`, which moves in. `k` is the constant: the fields listed
after `with` in the invariant, in that order and with their types. `with (ids, n)`, where `ids` is a
`Ghost<Seq<Loc>>` field and `n` a `u32` field, gives `k = (Ghost(ids), n)`. **Context** afterwards: the
atomic is well formed and has the constant `k`. Then build the struct with the same `ids` and `n`.
Placeholders: a `Peak` (see R6) with one player.

| Experiment | Verifier |
|---|---|
| off R9 `proof { g.tracked_insert(0, a); }` | ✗ precondition `let top = AtomicU64::new(Ghost((Ghost(ids), 1u32)), 0, Tracked(g));` |
| probe `assert(top.well_formed() && top.constant() == (Ghost(ids), 1u32));` | ✓ known |

## Part 4 · `inc`

Statement: the thread with number `i` hands in its half `f` with value 0 and gets it back with value 1.
`count` must go up by 1 in the same atomic step.

### One entry of the map

**R2 · `m.tracked_borrow_mut(i)`** changes the **context**: entry `i` is changed in place, and the new
map is the old one with only this entry replaced. **Goal**: the key is there. With `.update(f, x)` on
it, both halves of variable `i` become `x` (**goal**: equal ids). Taking the entry out, changing it and
putting it back (R1) works too. Placeholders: `m: Map<int, GhostVarAuth<int>>`, `f: GhostVar<int>`.

| Experiment | Verifier |
|---|---|
| off R2 `m.tracked_borrow_mut(i).update(f, 9);` | ✗ postcondition `final(m)[i]@ == 9,` · ✗ postcondition `final(f)@ == 9,` |
| probe `assert(*m == old(m).insert(i, m[i]));` | ✓ known |
| probe `assert(m[i].id() == old(m)[i].id());` | ✓ known |

### Inside the atomic block

**R6 · `atomic_with_ghost!(&p.top => op; update prev -> next; ghost g => { … })`** changes the
**context** and then the **goal list**. At the start of the ghost block the invariant is known for
`prev` and `g`. At its end the invariant for `next` and the changed `g` must be proved. Only entry `i`
changes, so the facts about the other entries carry over. Placeholders: a `Peak` has a shared number
`top` and `n` players; `g[i]@` is player `i`'s best score, never above `top`.

| Experiment | Verifier |
|---|---|
| off R6 `g.tracked_borrow_mut(i as int).update(&mut best, x as int);` | ✗ postcondition `out@@ == x,` · ✘ `out.view() == old(x)` |
| probe `assert(next >= prev && next >= x);` | ✓ known |
| probe `assert(g[i as int]@ == f@);` | ✗ unknown |
| probe `assert(g[0]@ <= next);` | ✓ known |

The third probe stands before the update: the authority's value is not tied to `f@` until `agree` or
`update` is called. The invariant of `Peak` limits every entry by itself, so it survives a change
of one entry without a lemma. A sum over all entries does not: `inc` needs R4.

**R7 · the precondition of `fetch_add`** changes the **goal list**: `prev + 2` must fit in the type. It
is checked after the ghost block, so a lemma called there counts, also one about `next` and the
new `g`. In this block `prev` and `next` are `int`s. Placeholders: the shared number is `twice(g@)`
with `g@ <= 10`, and `twice` is recursive.

| Experiment | Verifier |
|---|---|
| probe `assert(next == twice(g@));` | ✓ known |
| probe `assert(prev + 2 <= u64::MAX);` | ✗ unknown |
| off R7 `lemma_twice(g@);` | ✗ precondition `atomic_with_ghost!(&p.w => fetch_add(2); update prev -> next; ghost g => {` · ✘ `operand <= 18446744073709551615` |

## Part 5 · `spawn_all`

Statement: given all `n` halves with value 0, start `n` threads and return their handles. Any value
that the `j`-th handle's thread returns is the half with id `ids[j]` and has the value 1.

### Starting threads in a loop

**R8 · `hs.push(spawn(move || -> (t: T) ensures P(t) { … }))`** changes the **context** by one fact,
`h.predicate(t) ==> P(t)`, for the new handle. The invariant collects these facts: a `forall` over all
handles so far with the trigger `hs[j].predicate(t)`, and the length, which says where the next one
lands. The closure takes over its own clone `d` of the `Arc`. Placeholders: `v: &Arc<Vec<u32>>`,
thread `j` returns `v[j]`.

| Experiment | Verifier |
|---|---|
| off R8 `hs.len() == i,` | ✗ invariant maintained `forall\|j: int, t: u32\| 0 <= j < i` · ✗ postcondition `hs.len() == v.len(),` |
| off R8 `forall\|j: int, t: u32\| 0 <= j < i && #[trigger] hs[j].predicate(t) ==> t == v[j],` | ✗ postcondition `forall\|j: int, t: u32\| 0 <= j < v.len()` · ✘ `t == old(v).view().index(j)` |
| off R8 `ensures t == d[i as int],` | ✗ invariant maintained `forall\|j: int, t: u32\| 0 <= j < i` |
| probe `assert(forall\|t: u32\| #[trigger] h.predicate(t) ==> t == v[i as int]);` | ✓ known |

The fn's `requires` are not known inside the loop: restate `c.wf()`.

### Worked combination

**W2 · R1 + R6 + R8:** give one thread a half out of a map. `let tracked f = rest.tracked_remove(i as int);`
takes it out. The `move` closure mentions it as `Tracked(f)`, so it moves into the thread like any
other captured value. The closure's result is the changed half, and its `ensures` says which
variable that half belongs to and its value. Placeholders: `Peak` and `r6_record` from R6.

| Experiment | Verifier |
|---|---|
| off W2 `t@.id() == q.ids@[i as int],` | ✗ postcondition `h.predicate(t) ==> t@.id() == p.ids@[i as int] && t@@ == x,` · ✘ `t.id() == old(p).ids.index(old(i))` |
| off W2 `t@@ == x,` | ✗ postcondition `h.predicate(t) ==> t@.id() == p.ids@[i as int] && t@@ == x,` · ✘ `t.view() == old(x)` |
| probe `assert(f.id() == q.ids@[i as int]);` | ✓ known |

## Part 6 · `read_total`

Statement: given a shared borrow of all `n` halves, with any values, return the count, and prove that
it is the sum of their values.

### Worked combination

**W3 · R5 + R6:** load the shared number, and in the ghost block call a lemma that compares every
authority with its half. `returning r` names the loaded value. Pass the maps as `&g` and `fs`.

| Experiment | Verifier |
|---|---|
| off W3 `r5_below(&g, fs, r as int, p.n as int);` | ✗ postcondition `forall\|i: int\| 0 <= i < p.n ==> (#[trigger] fs[i])@ <= r,` |

The load cannot give a stale answer here. Whoever holds all `n` halves knows that no other thread can
change a contribution, and every `inc` must change one.

## Traps

- **A limit on the total alone does not work.** `v <= n` in `tally` is true at every moment, but
  `inc` cannot prove it again after its add. From `v <= n` and its own 0 it does not follow that
  `v <= n - 1`: for all it knows, another contribution is 2. Limit every contribution, and get
  `v <= n` by induction.
- **A `forall` over a map with one trigger** can be right and still useless: the borrow of `g[i]` needs
  the key, and the sum mentions only `g[i]` (R3). Use both triggers, as `holds` does.
- **Do not fix the exact set of keys.** With `g.contains_key(i) <==> 0 <= i < n` in `tally`, the
  recursive calls of `tally_is_total` and `tally_at_most_n` fail: for `n - 1` the map has one key too
  many. "Every `i` below `n` is there" is enough.
- **Copy the map before you change it.** `lemma_sum_update` needs the old and the new map, so
  `let ghost before = g;` comes first in the ghost block.
- **The lemma call in `start` looks as if it says nothing**: the sum over `0..i` does not change. But
  the verifier compares the sums of two different maps, and that needs the induction (R4).
- **`load` and then `store(v + 1)` loses updates**: another thread may add in between. The invariant
  fails at the end of the `store` block. Use one `fetch_add`.
- **Which thread does the work is not checked.** Calling `inc` before each `spawn`, and letting the
  closure hand back the finished half, verifies too. Then nothing runs in parallel.
- **A returned half must be the old one.** A fresh ghost variable with the value 1 has another id, and
  `out@.id() == f.id()` fails.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| an empty tracked map; an empty ghost list | `let tracked mut m: Map<int, T> = Map::tracked_empty();`, `let ghost mut s: Seq<Loc> = Seq::empty();` | W1 |
| put an entry in, take one out | `m.tracked_insert(i as int, x);`, `m.tracked_remove(i as int)` | R1 |
| the atomic, with its ghost state | `AtomicU64::new(Ghost((Ghost(ids), n)), 0, Tracked(g))` | R9 |
| look at an entry, change one in place | `m.tracked_borrow(i)`, `m.tracked_borrow_mut(i).update(&mut f, x)` | R5, R2 |
| a `forall` over a map that can be used | `forall\|i: int\| #![trigger m[i]] #![trigger m.contains_key(i)] 0 <= i < n ==> …` | R3 |
| a fact about a recursive sum | `if n > 0 { lemma(m, n - 1); }` with `decreases n` | R4 |
| compare all authorities with all halves | agree on entry `n - 1`, then the recursive call | R5 |
| the old and the new value in the block | `fetch_add(1); update prev -> next; ghost g => { … }` | R6 |
| the loaded value in the block | `load(); returning r; ghost g => { … }` | W3 |
| the add cannot overflow | a lemma about `next` in the ghost block | R7 |
| a promise for every handle | `forall\|j: int, t: T\| 0 <= j < i && #[trigger] hs[j].predicate(t) ==> …`, `hs.len() == i` | R8 |
| a thread that owns a half | `let tracked f = …;` before a `move` closure that uses `Tracked(f)` | W2 |
| share the counter with a new thread | `let d = c.clone();` before a `move` closure that uses `d` | R8 |
