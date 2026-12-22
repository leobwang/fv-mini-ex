# M099 · Linearizable transfer under one big lock: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `&mut` parameters with `old`/`final`,
structs, `u32`/`u64`, `spec fn`, `proof { }` blocks, `Seq` (`push`, `last`), modules with closed spec
fns, traits with spec fns. From E073: a ghost variable is two tracked halves with the same `id()`,
`GhostVarAuth<T>` (the authority) and `GhostVar<T>`; `agree` says that their values are equal, and
`update` changes both. From M086: `Tracked<T>` in parameters, results and patterns. From M092: an
authority in a `Tracked` field, read with `.borrow()` and changed with `.borrow_mut()`. **New here:**
the vstd `RwLock` and its predicate, taking it for writing and for reading, an authority stored
inside a lock, and an append-only history that lets a spec say "in one step".

**Terms.** A **lock** lets one thread at a time work on shared data; an `RwLock` (reader-writer
lock) also lets several readers in together. The **critical section** is the code between acquire
and release. An operation is **linearizable** if the whole call takes effect at one instant
between its call and its return, so callers can treat it as a single step. That instant is its
**linearization point**. In a successful `transfer` it is the `append` inside the critical section.
The memory model is sequentially consistent: all threads see one common order of the lock operations.

**Why a history.** Suppose the ghost state were a plain ghost variable holding the current pair, and
the ensures compared its value before and after the call. A `transfer` that moves half of the money,
releases the lock, takes it again and moves the rest would satisfy that spec, although another
thread can see the state in between. So the ghost state here is a **history**: a list of pairs that
only grows, one pair per `append`. The predicate `inv` says that the stored balances are its last
pair, so every state that another thread can find in the lock is in the list. The ensures of
`transfer` say that the list grew by exactly one pair, so there was no state in between. Every
`append` needs both halves, so nobody can change the balances without `view`: this is the spec for a
single client, the owner of `view`. Other threads may still take the lock and read.

**Operations.** The exercise's module `history` has the halves `HistoryAuth` and `History` (of pairs);
the guide's module `trail` has `TrailAuth` and `Trail` (of single ints). Both offer the same three
proof fns. In each module the fields are private, so nothing else can change a list:

| Proof fn | Needs | Gives |
|---|---|---|
| `HistoryAuth::start(x)` | | a pair of halves `(auth, view)` with the same new id, both with value `seq![x]` |
| `auth.agree(view)` | equal ids | `auth@ == view@` |
| `auth.append(view, x)` | equal ids, both halves as `&mut` | both values are the old list with `x` pushed; ids unchanged; the old values were equal |

`@` on a `Tracked<X>` gives the `X` inside, and `@` on a half gives its list, so `v.auth@@` is the
stored list and `view@` the caller's. `now()` is the last item: `view.now()` is the pair of current
balances. `id()` returns a `Loc`, vstd's name for one ghost resource.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M099` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| precondition not satisfied at `RwLock::new(..)` or at `h.release_write(v)`, pointing into `rwlock.rs` | the lock's predicate `inv` is not known for the value you store | make the exec numbers and the ghost value match (R5); at `new`, choose the predicate value to fit (R1) |
| `trait function (note: expand-errors is currently limited …)` under that error | the tree does not open `inv` here, so it does not say which part fails | write `assert(l.pred().inv(v));` just above: its tree marks each part (R5) |
| postcondition not satisfied on a clause about `view@`, `view.now()` or `old(view).now()` | the ghost half was not changed, was changed twice, or nothing relates it to the exec numbers | one `append` (R5), or `agree` (R4) |
| possible arithmetic underflow/overflow in the critical section | the fact that bounds the operation is not known | it comes from `inv` (known since the acquire) and from the `if` you are in (R2) |
| precondition not satisfied at `agree` or `append` | the two halves are not known to have the same id | the fn's `requires` and `inv` together give it (R4) |
| ``cannot call function `…::agree` with mode proof`` | a proof fn called as a plain statement | wrap it in `proof { }` |
| `expression has mode spec, expected mode proof`, `cannot take mutable borrow of ghost-mode place` | `v.auth@.agree(..)`, `v.auth@.append(..)`: `@` gives a spec copy | `.borrow()` (R4), `.borrow_mut()` (R5) |
| E0505 `cannot move out of h because it is borrowed` | a reference from `h.borrow()` is still used after `h.release_read()` | copy the numbers out first (R3) |
| E0594 / E0596 `… as v is not declared as mutable` | the acquired value is bound without `mut` | `let (mut v, h) = l.acquire_write();` (R2) |
| E0308 `expected int, found u64` on `v.a - amt` and `v.b + amt` | `append` is called outside `proof { }`, and in exec code these are `u64`s | wrap the call in `proof { }`, where they are `int`s; no cast is needed (R5) |
| E0308 `expected int, found u64` on a plain `v.a` or `a` | a `u64` where the ghost value needs an `int` | `v.a as int` |
| `The Verus types 'nat' and 'int' can only be used in ghost code` | `as int` in exec code, for example in an `append` outside `proof { }` | wrap the call in `proof { }` (R5) |

In the trees, for a `&mut` parameter `mut_ref_current(old(f))` is `old(f)` and
`mut_ref_future(old(f))` is `final(f)`. `f.view()` is `f@`.

---

## Part 1 · `open_bank`

Statement: given opening balances with `a + b <= u64::MAX`, return a lock that stores them and the
caller's half `view` of a fresh history. The lock's `total` is `a + b`, its `id` is the id of `view`,
and `view@` is the list with one item, the pair of balances.

### Making a lock

**R1 · `RwLock::new(v, Ghost(p))`** moves `v` into a new lock whose predicate value is `p`. It adds
the **goal** `p.inv(v)`; then the **context** has `l.pred() == p`. The type `P` of `p` implements
`RwLockPredicate<V>`, that is, one `spec fn inv(self, v: V) -> bool`. `p` is ghost, so it may hold
`int`s and ids, and it never changes afterwards. Placeholders: `y: u32`, `p = AtMost { max: 100 }`
with `inv(self, v) = v <= self.max`.

| Experiment | Verifier |
|---|---|
| off R1 `if y > 100 { y = 100; }` | ✗ precondition `RwLock::new(y, Ghost(AtMost { max: 100 }))` |

### Worked combination

**W1 · R1 + a fresh trail:** the authority goes into the lock, and the id that both halves
share goes into the predicate value, so a later call can check that a half belongs to this lock.
Ghost code may still mention `tr.id()` after `tr` has moved into the `Meter`.

| Experiment | Verifier |
|---|---|
| probe `let tracked (_, f) = TrailAuth::start(7);` | ✗ postcondition `r.0.pred().id == r.1@.id(),` · ✘ `r.0.pred().id == r.1.id()` |
| probe `let tracked (tr, _) = TrailAuth::start(8);` | ✗ postcondition `r.0.pred().id == r.1@.id(),` · ✗ precondition `(RwLock::new(m, Ghost(MeterInv { id: tr.id() })), Tracked(f))` |

Both probes take one half from another pair. The second one also has the wrong value: the authority
says 8 and the exec number is 7, so `inv` fails too.

## Part 2 · `balances`

Statement: given the lock and a shared borrow of `view` (its id is the lock's `id`), return the two
exec balances, and prove that they are `view.now()`, the last pair of the history.

### Reading under the lock

**R3 · `acquire_read`, `h.borrow()`, `release_read`** take the lock for reading: other readers may
hold it too, but no writer. `h.borrow()` gives a `&V`, and the **context** gets
`l.pred().inv(*h.borrow())`. Two reads through the same handle see the same value. After a release
and another acquire, the value may be a different one. The reference cannot outlive the handle, so
copy what you need before `release_read`. There is no step to toggle. Placeholders:
`l: &RwLock<u32, AtMost>`, `v = h.borrow()`.

| Experiment | Verifier |
|---|---|
| probe `assert(*v <= l.pred().max);` | ✓ known |
| probe `let h = l.acquire_read(); let r = (r.0, *h.borrow()); h.release_read();` | ✗ postcondition `r.0 == r.1,` · ✘ `r.0 == r.1` |

### Tying the exec value to the caller's half

**R4 · `proof { m.tr.borrow().agree(f); }`** changes the **context**: it adds `m.tr@@ == f@`. Before
it, `inv` ties the stored number to the stored authority, but nothing ties the authority to the
caller's half. After it, `f.now()` says what the lock really stores. Its **goal** (equal ids) follows
from `inv` (`m.tr@.id() == l.pred().id`) and the fn's `requires` (`f.id() == l.pred().id`).
Placeholders: `m: &Meter` with the exec field `ticks`, `f: &Trail` (tracked).

| Experiment | Verifier |
|---|---|
| probe `assert(m.ticks == f.now());` | ✗ unknown |
| off R4 `proof { m.tr.borrow().agree(f); }` | ✗ postcondition `z == (f.now() == 0),` · ✘ `old(f).now() == 0` |

## Part 3 · `transfer`

Statement: given the lock, an amount and `view` as a tracked `&mut`, move `amt` from `a` to `b` if `a`
has enough. The result says whether it did, in terms of `old(view).now()`. On success `view@` gets
exactly one new pair, the new balances; otherwise it keeps its value. The id of `view` never changes.

### Writing under the lock

**R2 · `let (mut v, h) = l.acquire_write();` … `h.release_write(v);`** The acquire waits for the lock,
then moves the stored value out to you. The **context** gets `l.pred().inv(v)` and nothing else
about `v`: another thread may have changed it since you last looked. In the critical section `v` is
yours alone, and `inv` may be false for a while. `release_write` adds the **goal** `l.pred().inv(v)`
for the value you put back. The facts in `inv` also justify exec arithmetic: `v <= 100` is why
`v + 1` cannot overflow. Placeholders: `l: &RwLock<u32, AtMost>` with `l.pred().max == 100`.

| Experiment | Verifier |
|---|---|
| probe `assert(v <= 100);` | ✓ known |
| probe `let bad: u32 = v + 4_294_967_200;` | ✗ overflow `let bad: u32 = v + 4_294_967_200;` · ✘ `v + 4294967200 < 4294967296` |
| probe `assert(v <= l.pred().max);` | ✗ assertion `assert(v <= l.pred().max);` |
| off R2 `if v > 100 { v = 0; }` | ✗ precondition `h.release_write(v);` |
| probe `let (w, h2) = l.acquire_write(); assert(w == v);` | ✗ assertion `let (w, h2) = l.acquire_write(); assert(w == v);` |

The third probe sits just after `v = v + 1`, where `v` may be 101. The last one sits after the
release: `w` satisfies `inv`, but it need not be the `v` you put back.

### Changing both halves at one instant

**R5 · `proof { m.tr.borrow_mut().append(f, x); }`** in the critical section changes the **context**:
both halves now hold the old list with `x` pushed, and their ids are unchanged. It also adds that
the halves agreed *before* the call. The exec field must follow, since `release_write` has the
**goal** `inv(m)`, and `inv` compares the two. `f` came in as `Tracked<&mut Trail>`, so it is already a
`&mut`: pass it as it is. Placeholders: `m: Meter` (owned, bound with `mut`), `x = 0`.

| Experiment | Verifier |
|---|---|
| off R5 `proof { m.tr.borrow_mut().append(f, 0); }` | ✗ precondition `h.release_write(m);` · ✗ postcondition `final(f)@ == old(f)@.push(0),` |
| probe `assert(l.pred().inv(m));` | ✗ assertion `assert(l.pred().inv(m));` · ✘ `m.tr.now() == m.ticks` |
| off R5 `m.ticks = 0;` | ✗ precondition `h.release_write(m);` |
| probe `proof { m.tr.borrow_mut().append(f, 0); }` | ✗ postcondition `final(f)@ == old(f)@.push(0),` |

The first probe sits between the append and the exec write. This is the way to look inside a failing
`release_write`: put `assert(l.pred().inv(m));` just above it, and the tree marks the part of `inv`
that fails, which the error at `release_write` does not. (When `inv` has a single part, as in
`AtMost`, the tree prints it without a mark.) The second probe appends 0 a second time. `inv` still
holds, since the last item is 0, but the list grew by two items, and the postcondition allows one.

### Worked combination

**W2 · R2 + R5:** empty the counter and return what it held. The result is about `old(f).now()`, the
value before the call. No `agree` is needed, because `append` says that the halves agreed before it.

| Experiment | Verifier |
|---|---|
| probe `assert(r == f.now());` | ✗ unknown |
| probe `assert(r == old(f).now());` | ✓ known |
| off W2 `proof { m.tr.borrow_mut().append(f, 0); }` | ✗ postcondition `final(f)@ == old(f)@.push(0),` · ✗ postcondition `r == old(f).now(),` · ✗ precondition `h.release_write(m);` |
| off W2 `m.ticks = 0;` | ✗ precondition `h.release_write(m);` |

`w2_drain` appends on its only path. `transfer` has a path that changes nothing, and its result must
be right there too: on that path only `agree` (R4) relates the exec number to `old(view).now()`.

## Traps

- **Verus does not check the release.** A `transfer` that appends to `view` and returns without
  `release_write` verifies, even if it never writes the exec balances, and the next `acquire_*` then
  waits forever. The type system does not catch it either: a handle may be dropped. Check by eye
  that every path releases.
- **A verified spec holds only if the call returns.** Taking the lock again while you hold it waits
  forever, so everything after the second acquire is never reached, and the verifier may even
  prove `false` there. Release before you take the lock again.
- **One `transfer`, one append.** Two critical sections with an append in each give the history two new
  pairs, and the ensures fail. Leaving out one of the appends does not hide the step: `release_write`
  needs the stored balances to be the last pair (R5).
- **Two read sections can see two states.** Without a half of the ghost state, nothing says that the
  value is still the same after a release and a new acquire (R3). In `balances` the borrow of `view`
  does say it, since nobody can append while you hold it, but only through an `agree` in *each*
  section. One section with one `agree` is simpler.
- **The caller's half says nothing by itself.** `inv` speaks about the stored authority. Without `agree`
  or `append`, `view.now()` and `v.a` are unrelated (R4).
- **The new pair is computed from the values at that point.** After `v.a = v.a - amt;`, the
  expression `v.a - amt` subtracts twice. Append first with `v.a - amt`, or last with `v.a as int`.
- **`v.b + amt` needs no check at run time.** `amt <= v.a` (from the `if`) and
  `v.a + v.b == total <= u64::MAX` (from `inv`) bound it. Without `total <= u64::MAX` in the
  predicate it could overflow.
- **`old(view)` in the ensures is the half at the call.** Only the owner of `view` can change the
  balances, so `old(view).now()` is still what the lock stores when you get it, even if you had to wait.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a lock around `v` with predicate value `p` | `RwLock::new(v, Ghost(p))` (goal: `p.inv(v)`) | R1 |
| the lock and the caller's half together | `let tracked (tr, f) = TrailAuth::start(x);`, `tr` into the lock, `tr.id()` into `p` | W1 |
| take the lock for writing | `let (mut v, h) = l.acquire_write();` (known: `l.pred().inv(v)`) | R2 |
| put a value back and unlock | `h.release_write(v);` (goal: `l.pred().inv(v)`) | R2 |
| see which part of `inv` fails | `assert(l.pred().inv(v));` just above the release | R5 |
| read under the lock | `let h = l.acquire_read(); let v = h.borrow(); … h.release_read();` | R3 |
| relate the exec value to the caller's half | `proof { v.tr.borrow().agree(f); }` | R4 |
| add one state to the history | `proof { v.tr.borrow_mut().append(f, x); }`, then write the exec fields to match | R5 |
| say "in one step" in a spec | `final(f)@ == old(f)@.push(x)` on an append-only list | R5 |
| relate the result to the old ghost value | `append`'s ensures on a path that appends; `agree` on a path that does not | W2, R4 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
