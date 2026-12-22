# H053 · Arc-style refcount: the last dropper reclaims: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there (and **Wn**
is **wn_…**). Toggle its step or one of its probes, save, and watch the same result appear. Generic
annotations are in [`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `spec fn`, `proof fn`, `Option`, `u64`. From
M104: a reference count as ghost state, with `impl ResourceAlgebra`, `Resource` pieces, `alloc`,
`split`, `join`, `update`, `validate`. From E101 and M102: `struct_with_invariants!` and
`atomic_with_ghost!`, an atomic whose ghost state is a pair. From topic 07: `PPtr` and its
permission `PointsTo`. The entries explain again what this problem uses. **New here:** receipts,
which prove that somebody else has the memory; an atomic that owns the permission of a heap cell and
gives it to exactly one thread; a ghost invariant and a `valid` that you design together.

**Terms.** A **reference count** is the number of live handles of a shared object; Rust's `Arc` keeps
it in an atomic integer. To **reclaim** is to take the value out and free its memory. Freeing twice,
or reading after the free (**use after free**), are the bugs that the count must prevent. A
`Resource<P>` is a tracked (uncopyable, proof-only) piece of ghost state with a value `r.value()` at
a location `r.loc()` (a `Loc`). `op(a, b)` is what the holders of `a` and `b` have together, and
`valid(x)` says whether `x` can exist; all pieces at one location, op-ed together, are valid. The
**authority** is the one piece that knows the count. A **receipt** is a piece that a dropper gets,
and that says "I was not the last one". A **frame** of a piece `a` is anything that the other
holders may have next to it. The memory model is sequentially consistent: every atomic operation is
one step, and all threads see the same order of these steps.

**Why receipts.** Nothing in the type `Result` says that a drop returns `Ok` when it should: a
function that always answers `Err` would satisfy "if `Ok(v)`, then `v` is the payload". So `Err` must
carry a receipt, and `t` receipts for `t` handles cannot exist.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H053` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied, pointing into `resource/algebra.rs`, "at the end of the function body" of `valid_op`; the tree shows `old(a).valid()` | your `valid` accepts a combination but refuses a part of it | "at most" in place of "exactly", and no demand on a field that a piece does not know (R1) |
| precondition not satisfied at `r.update(new)`, pointing into `resource/pcm.rs`; the tree shows `frame_preserving_update` | some piece of another holder fits next to `r.value()` but not next to `new` | join first the piece that is used up; look for a missing limit in `valid`, or a case where the step is really wrong (R3) |
| precondition not satisfied at `r.split(left, right)` | `r.value()` is not `op(left, right)` | the tree marks the field that differs |
| postcondition not satisfied on `false`, or on a bound such as `v >= 1` | the pieces are there, but nobody asked what their being valid means | `validate` (R2), or `validate_2` for borrowed pieces (R4) |
| precondition not satisfied on the whole `atomic_with_ghost!`, with ✘ on `0 <= … - operand` | `fetch_sub` might go below 0 | show in the ghost block that the old value is at least 1 (R7) |
| Cannot show invariant holds at end of block | the invariant is not known for the new value and for `g` as the block left it | put the new authority back, and keep the permission in `g` while the invariant asks for it (R6, R7) |
| precondition not satisfied on `AtomicU64::new(..)`, pointing into `atomic_ghost.rs` | the invariant does not hold for the starting values | the first value, or the ghost state given with it (R8) |
| precondition not satisfied on `x.tracked_unwrap()`, pointing into `std_specs/option.rs` | `x` may be `None` on this path | the ghost block must fill `x` under the same condition that the exec `if` tests (R6) |
| precondition not satisfied on `p.into_inner(..)` | the permission is not known to be for `p`, or not known to hold a value | the invariant must say so (R5, R6) |
| E0382 `use of moved value` or `borrow of moved value`, with the name of the variable | a tracked value was already used up | do what needs it earlier, or work with the piece you got for it (R3, R5, R8) |
| E0382 `use of partially moved value`, on the `g` of `ghost g` | a tracked value was taken out of `g` and not replaced | assign the new piece: `g.0 = …;` (W1) |
| E0308 `mismatched types` around `n - 1` | `n - 1` is an `int` | `(n - 1) as nat` |

In the trees `x@` is `x.view()`, `old(n)` is the parameter `n`, `x.0` is the content of `Some(..)`,
and `tmp%` is an argument computed before the call.

---

## Part 1 · `valid`

Statement: write the body of `valid` for the frozen carrier `RcP`. A piece is `Bad`, or
`Ok { count, live, receipts, total }`: it knows the count or not, has some handles and some receipts,
and knows the number of handles made or not. `op` and `unit` are given, and the law proofs may stay
empty.

**R1 · a conjunct of `valid` over fields that a piece may not know** changes the **goal list** and the
**context**. The law `valid_op`, "a part of a valid piece is valid", is a goal about it. And wherever
a piece is validated (R2, R4), your `valid` is the fact that becomes known. Write
`f matches Some(x) ==> …` for each field that the conjunct needs: then it says nothing about a piece
that does not know the field. `A ==> B ==> C` reads `A ==> (B ==> C)`. Then ask what each *kind* of
piece can be refused. Placeholders: `Hall`, a concert hall with `s` seats, of which two always stay
free. The desk's piece `desk(n, s)` knows that `n` people are inside, and `ticket(k, s)` is `k`
tickets with the number of seats printed on them. `must_know` and `all_here` are drafts of one
conjunct.

| Experiment | Verifier |
|---|---|
| probe `assert(ticket(4, 6).valid());` | ✓ known |
| probe `assert(!ticket(5, 6).valid());` | ✓ known |
| probe `assert(!Hall::op(ticket(2, 6), ticket(3, 6)).valid());` | ✓ known |
| probe `assert(!Hall::op(desk(3, 9), ticket(4, 9)).valid());` | ✓ known |
| probe `assert(must_know(Hall::op(Hall::At { count: Some(3), tickets: 0, seats: None }, ticket(1, 9))));` | ✓ known |
| probe `assert(must_know(Hall::At { count: Some(3), tickets: 0, seats: None }));` | ✗ unknown |
| probe `assert(all_here(Hall::op(desk(3, 9), ticket(3, 9))) && !all_here(desk(3, 9)));` | ✓ known |

Tickets alone can be refused, without any desk: five tickets for a hall of six seats cannot exist.
The last three rows are two counterexamples to `valid_op`. `must_know` demands that a piece with a
count also knows the seats. It accepts a combination in which the ticket brings that knowledge, and
refuses the part without the ticket. Nobody ever holds such a part, but the law speaks about all
values of the type. `all_here` asks for exactly as many tickets as people, and refuses the desk once
the tickets are in other hands.

## Part 2 · `someone_was_last`

Statement: one piece with `t >= 1` receipts for `t` handles is a contradiction: prove `false`.

**R2 · `x.join(y)`, then `.validate()`** changes the **context**. The joined piece has the value
`op(x.value(), y.value())`, and `validate` says that this value is valid. When your `valid` refuses
it, the known fact is false, and every goal follows: these pieces cannot all exist. `join` needs equal
locations. Placeholders: `x` with 2 tickets and `y` with 3, for a hall of 6 seats.

| Experiment | Verifier |
|---|---|
| off R2 `both.validate();` | ✗ postcondition `false,` |
| probe `x.validate(); y.validate(); assert(false);` | ✗ assertion `x.validate(); y.validate(); assert(false);` |
| probe `assert(both.value() == ticket(5, 6));` | ✓ known |

In the exercise the receipts arrive already joined. The given `three_owners` joins them.

## Part 3 · `stored`

Statement: `stored(v, total, a, ptr, payload, perm)` is the part of the box's invariant that you
write. `v` is the value of the atomic, `a` the value of the authority in `g.0`, and `perm` is `g.1`:
the permission of `ptr`, or `None`. It must be strong enough for `handle_keeps_memory`, hold in a new
box, and be kept by `drop_ref`.

**R6 · an atomic that owns a permission** changes the **goal list** and the **context**. Its ghost
state is an `Option<PointsTo<u32>>`, and the invariant says for which values of the atomic it is
there: `v == … ==> (g matches Some(p) && …)`. In the ghost block, `tracked_swap(&mut mine, &mut g);`
exchanges the values of the two variables, so the permission leaves the atomic and `None` stays
there. That is allowed only in a step after which the invariant no longer asks for it. So exactly one
thread gets it: the one whose operation made the condition false. That thread learns it from the
value the operation *returns*, and then `mine.tracked_unwrap()` gives the permission. The other
threads return through `Err`, where a tracked payload is wrapped as `Tracked(..)`. Placeholders:
`l: &Locker` with the atomic `taken` (0: the box is still full) and the address `ptr`; `t`, a ticket
that a late caller gets back.

| Experiment | Verifier |
|---|---|
| off R6 `tracked_swap(&mut mine, &mut g);` | ✗ precondition `Ok(l.ptr.into_inner(Tracked(mine.tracked_unwrap())))` · ✗ precondition `Ok(l.ptr.into_inner(Tracked(mine.tracked_unwrap())))` |
| probe `atomic_with_ghost!(&l.taken => load(); ghost g => { tracked_swap(&mut mine, &mut g); });` | ✗ unknown: Verus says *Cannot show invariant holds at end of block* |
| probe `let x = l.ptr.into_inner(Tracked(mine.tracked_unwrap()));` | ✗ unknown |

The second row takes the permission without changing the atomic: the locker would still say "full".
The third row is on the path of a late caller, whose `mine` may be `None`.

## Part 4 · `handle_keeps_memory`

Statement: the authority `a` of a box, borrowed as a tracked `&mut`, and one handle `h`, borrowed as
a tracked `&`, are at one location, and `stored` holds. Prove that the count is at least 1, that the
permission is there, for `ptr`, with the payload in it, and that `a` is unchanged. This is "no use
after free".

**R4 · `d.validate_2(t)`** (`d` a tracked `&mut`, `t` a tracked `&`) changes the **context**: it adds
`op(d.value(), t.value()).valid()`, as `join` and `validate` would, but both pieces are still there
afterwards, and `d` is unchanged. So a ticket can prove something about the count before it is used
up. Placeholders: `d` holding `desk(n, s)`, `t` holding `ticket(1, s)`.

| Experiment | Verifier |
|---|---|
| off R4 `d.validate_2(t);` | ✗ postcondition `n >= 1,` · ✘ `old(n) >= 1` |
| probe `d.validate(); assert(n >= 1);` | ✗ assertion `d.validate(); assert(n >= 1);` |

## Part 5 · the milestones `start_count`, `not_last`, `last`

Statement: the ghost steps of the exec functions. `start_count(n)` makes `auth(n, n)` and `live(n)` at
one location. `not_last` turns `auth(n, t)` and a handle into `auth(n - 1, t)` and a receipt, for
`n >= 2`. `last` turns `auth(1, t)` and a handle into `auth(0, t)`.

**R3 · `d.update(new)`** changes the **goal**: every piece that fits next to `d.value()` must still fit
next to `new` (a *frame-preserving update*). The verifier proves that from the bodies of `op` and
`valid`, so a step that is fine in itself can fail because `valid` says too little about the
combination before it. Then `d` is gone, and a piece holding `new` is at the same location;
`split(left, right)` cuts it in two. Pieces that belong together start as one `Resource::alloc(v)`
and are split, because two `alloc`s give two locations. Placeholders: `r3_sell` lets one more person
in, `r3_leave` lets one out.

| Experiment | Verifier |
|---|---|
| off R3 `n + 3 <= s,` | ✗ precondition `let tracked both = d.update(Hall::At { count: Some(n + 1), tickets: 1, seats: Some(s) });` |
| probe `let tracked lower = d.update(desk((n - 1) as nat, s));` | ✗ precondition `let tracked lower = d.update(desk((n - 1) as nat, s));` |
| probe `let tracked forged = d.update(Hall::At { count: Some(n), tickets: 1, seats: Some(s) });` | ✗ precondition `let tracked forged = d.update(Hall::At { count: Some(n), tickets: 1, seats: Some(s) });` |

The first row is a step that would break a limit: with `n + 2 == s` the hall is full. The second
lowers the count while somebody else may hold a ticket for every person inside; after `d.join(t)` the
same update passes. The third makes a ticket for nobody.

## Part 6 · `new`

Statement: put `x` on the heap and return a box whose invariant holds, with payload `x` and total `n`,
together with one piece that holds all `n >= 1` handles.

**R5 · `PPtr::new(x)` and `p.into_inner(Tracked(perm))`** change the **context** and the **goal**.
`new` allocates and returns the address `p` and its permission `perm`, a tracked `PointsTo`.
`into_inner` moves the value out, frees the memory and consumes `perm`. Its **goals**: `perm` is for
this address, and the memory holds a value. The address can be copied freely and the permission
cannot, so whoever holds `perm` is the only one who can read or free, and only once. Placeholders:
`p: PPtr<u32>`, `perm`.

| Experiment | Verifier |
|---|---|
| off R5 `perm.pptr() == p,` | ✗ precondition `p.into_inner(Tracked(perm))` · ✘ `perm.addr() == p.0` |
| off R5 `perm.is_init(),` | ✗ precondition `p.into_inner(Tracked(perm))` · ✘ `perm.mem_contents() is Init` |
| probe `let look = *p.borrow(Tracked(&perm)); assert(look == perm.value());` | ✓ known |
| probe `let early = p.into_inner(Tracked(perm));` | ✗ unknown |
| probe `assert(perm.pptr() == p && perm.is_init() && perm.value() == x);` | ✓ known |

The fourth row frees twice: E0382, "use of moved value". The third reads and does not free. Verus
accepts a program that stops there: the memory leaks, which is not a safety error.

**R8 · `AtomicU64::new(Ghost(k), v, Tracked(g))`** has the **goal** that the invariant holds for the
first value `v` and the ghost state `g`. `k` is the tuple of the fields listed after `with`, in that
order and with their types: a `Ghost` field stays a `Ghost`. `g` moves into the atomic. A spec
expression such as `g.loc()` may still mention it afterwards, but no proof fn can use it any more.
Placeholders: `Door`, whose atomic `people` owns the desk's piece `desk(v, seats)`.

| Experiment | Verifier |
|---|---|
| off R8 `s >= 2,` | ✗ precondition `let tracked g = Resource::alloc(desk(0, seats));` |
| probe `let bad = Door { people: AtomicU64::new(Ghost((Ghost(seats), Ghost(loc))), 1, Tracked(g)), seats: Ghost(seats), loc: Ghost(loc) }; return bad;` | ✗ unknown |
| probe `let ghost late = g.loc();` | ✓ known |
| probe `proof { g.validate(); }` | ✗ unknown |

The first row is `alloc`'s own goal, `v.valid()`: a hall with fewer than two seats cannot exist. The
second starts the atomic at 1 with a desk that counts 0 people. The last one is E0382, "borrow of
moved value": the piece is in the atomic now.

## Part 7 · `drop_ref`

Statement: consume one handle. Return `Ok(v)`, where `v` is the payload, after freeing the memory; or
`Err(t)`, where `t` holds one receipt `dropped(1, total)` at the box's location.

**R7 · `fetch_sub(1)` with `update prev -> next;`** has a **goal** and changes the **context**. The
goal is that the old value is at least 1. It is checked with what the ghost block has established,
so the block may prove it from a token that the caller hands in. `prev` and `next` name the values
before and after the operation, as `int`s, inside the block. At the end of the block the invariant
must hold for `next`. Placeholders: `d: &Door` (R8), and `t`, the ticket of somebody who leaves.

| Experiment | Verifier |
|---|---|
| off R7 `r4_somebody_inside(&mut g, &t, prev as nat, d.seats@);` | ✗ precondition `atomic_with_ghost!(&d.people => fetch_sub(1); update prev -> next; ghost g => {` · ✘ `0 <= (mut_ref_current(tmp%)).view().value - operand` |
| probe `assert(next == prev - 1 && next >= 0);` | ✓ known |
| probe `atomic_with_ghost!(&d.people => fetch_sub(1); update prev -> next; ghost g => { r4_somebody_inside(&mut g, &t, prev as nat, d.seats@); });` | ✗ unknown: Verus says *Cannot show invariant holds at end of block* |

The last row lowers the atomic and leaves the desk's count as it was.

### Worked combinations

**W1 · R6 + R7:** one atomic that owns a pair: `g.0` is the desk's piece, and `g.1` the permission of a
box with a lamp, which is there while 5 or more people are inside. Whoever takes the number from 5 to
4 takes the lamp. An ordinary `if` on `prev` works in the ghost block, and `g.0` and `g.1` are changed
one at a time: a value taken out of `g.0` must be replaced by `g.0 = …;`. After the block, the value
that `fetch_sub` returned is the exec twin of `prev`, and the verifier knows that they are equal.
`w1_open_room` makes such an atomic (R8), with one tracked pair: `Tracked((d, Some(lamp)))`. It starts
with 5 people inside, so the invariant asks for the lamp from the start.

| Experiment | Verifier |
|---|---|
| probe `let dark = AtomicU64::new(Ghost((ptr, Ghost(s), Ghost(loc))), 5, Tracked((d, None))); return Room { people: dark, ptr, seats: Ghost(s), loc: Ghost(loc) };` | ✗ unknown |
| off W1 `r4_somebody_inside(&mut g.0, &t, prev as nat, m.seats@);` | ✗ precondition `let was = atomic_with_ghost!(&m.people => fetch_sub(1); update prev -> next; ghost g => {` · ✘ `0 <= (mut_ref_current(tmp%)).view().value - operand` |
| off W1 `tracked_swap(&mut mine, &mut g.1);` | ✗ precondition `Some(m.ptr.into_inner(Tracked(mine.tracked_unwrap())))` · ✗ precondition `Some(m.ptr.into_inner(Tracked(mine.tracked_unwrap())))` |
| probe `let now = m.people.load(); if now == 4 { let x = m.ptr.into_inner(Tracked(mine.tracked_unwrap())); }` | ✗ unknown |

The first row starts the room with 5 people and no lamp: "precondition not satisfied" on
`AtomicU64::new`. The last row decides by a second look at the atomic. Another person may have left in
between, or come in: a `load` says nothing about who took the number from 5 to 4.

**W2 · R3 + R7:** a piece that is *made* in the ghost block leaves it through a tracked `Option`. Two
friends hold one piece with two tickets; one leaves, and the other gets a piece with one ticket back.
`let tracked (out, stay) = …;` names both halves of a tracked pair, whether it comes from `split` or
from a proof fn of your own that returns `(tracked out: (A, B))`. Both names exist only until the end
of the block. `mine = Some(stay);` changes the **context** after it: `mine` is known to be filled, and
with what. (`tracked_swap` is for a value that the atomic already owned; here an assignment is
enough.) Placeholders: `d: &Door` (R8), and `t`, a piece with two tickets.

| Experiment | Verifier |
|---|---|
| off W2 `mine = Some(stay);` | ✗ precondition `Tracked(mine.tracked_unwrap())` · ✗ postcondition `r@.loc() == d.loc@,` |
| probe `assert(mine matches Some(p) && p.value() == ticket(1, d.seats@));` | ✓ known |
| probe `return Tracked(stay);` | ✗ unknown |

The last row is outside the block: E0425, "cannot find value `stay` in this scope".

In the exercise the condition is another one, and both branches use up the handle: one gives the
permission (W1), the other a receipt (W2).

## Traps

- **Decide by the value that `fetch_sub` returned.** A `load` before or after it is a second step, and
  another thread may drop its handle in between. Then two threads would free the memory, or none. The
  verifier reports it on both `tracked_unwrap` calls (W1).
- **The last dropper cannot have a receipt.** If you ask for one, the update fails, and rightly: the
  other `t - 1` receipts may all be out (R3).
- **The errors of a wrong `valid` or `stored` appear elsewhere.** They are only definitions. If a proof
  fn looks right and still fails, look at them again.
- **"Exactly" breaks `valid_op`**, and so does a conjunct that demands a field (R1).
- **Do not ask for the permission at every value.** At count 0 it is gone, and `drop_ref` cannot
  restore the invariant ("Cannot show invariant holds at end of block").
- **`tracked_swap` needs its import**, `use vstd::modes::tracked_swap;`. `perm = g.1;` moves the
  permission out and leaves a hole in `g`: E0382, "use of partially moved value".
- **`g` exists only in the ghost block.** What must survive goes into a `let tracked mut x = None;`
  declared before the block (W1, W2).
- **A leak verifies.** `Ok(*self.ptr.borrow(Tracked(&p)))` returns the right value and never frees.
  A handle can also be thrown away without `drop_ref`: the count then stays too high, as with
  `mem::forget`. Neither is a safety error, and no checkpoint catches them.
- **Verus proves this for sequentially consistent atomics.** The real `Arc` uses weaker orderings
  (`Release` for the subtraction, and an `Acquire` fence before the free). That they suffice is not
  proved here.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a limit only for pieces that know two fields | `&&& f matches Some(x) ==> g matches Some(y) ==> …` | R1 |
| a limit the law `valid_op` accepts | "at most", never "exactly" | R1 |
| show that some pieces cannot all exist | `let tracked both = x.join(y); both.validate();` | R2 |
| learn from two borrowed pieces | `a.validate_2(h);` (`a: &mut`, `h: &`, same `loc()`) | R4 |
| use up one piece and make another | `join`, then `update` to the whole new combination, then `split` | R3 |
| two pieces at one new location | one `Resource::alloc(v)`, then `split` | R3 |
| a heap cell and its permission | `let (ptr, Tracked(perm)) = PPtr::new(x);` | R5 |
| take the value out and free the memory | `ptr.into_inner(Tracked(perm))` | R5 |
| say when the atomic owns the permission | `cond(v) ==> (perm matches Some(p) && p.pptr() == ptr && p.is_init() && …)` | R6 |
| take the permission out of the atomic | `let tracked mut mine: Option<PointsTo<u32>> = None;`, in the block `tracked_swap(&mut mine, &mut g);` | R6 |
| use it after the block | `mine.tracked_unwrap()`, under an `if` on the returned value | R6 |
| return a tracked value in a `Result` | `Err(Tracked(t))` | R6 |
| make an atomic with ghost state | `AtomicU64::new(Ghost((field1, field2)), v, Tracked(g))` | R8 |
| subtract and prove that the count was not 0 | `atomic_with_ghost!(&d.people => fetch_sub(1); update prev -> next; ghost g => { … })`, with the proof first in the block | R7 |
| make an atomic that owns a pair | `AtomicU64::new(Ghost(k), v, Tracked((d, Some(lamp))))` | W1 |
| name both halves of a tracked pair | `let tracked (x, y) = p.split(a, b);`, or a proof fn that returns a pair | W2 |
| hand out a piece made in the ghost block | `mine = Some(stay);`, after the block `mine.tracked_unwrap()` | W2 |
| change one half of a stored pair | `g.0 = f(g.0, t, …);` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
