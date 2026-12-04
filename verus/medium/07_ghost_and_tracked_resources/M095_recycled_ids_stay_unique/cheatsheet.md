# M095 · Recycled IDs stay unique: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `&mut` parameters with `old`/`final`,
structs, `Vec` and its view `v@`, `Seq` with `s[i]`, `s.last()`, `s.drop_last()` and `s.push(x)`,
`spec fn`, `proof fn`, `proof { }` blocks, `match` on an `Option`, quantifiers with `#[trigger]`.
From M086 and M087: tracked values, `let tracked`, `Tracked<T>` fields and `Tracked(..)` in
parameters and results, `.borrow_mut()` on a `Tracked` field, and an exec field kept in step with
tracked state by a predicate. From E099: a ghost resource has an **authority** and **pieces**,
linked by an id of type `Loc` and by `agree`. **New here:** the ghost *set* resource of
`vstd::resource::set` (`GhostSetAuth`, `GhostSingleton`) and its proof fns `new`, `insert`,
`agree`, `delete_singleton` and `disjoint`; `.borrow()` to lend a `Tracked` field read-only, and
`.borrow_mut()` on a `Tracked` local declared `mut`; a predicate `wf` that you design yourself,
stated by membership and by index.

**The model.** Import the two types by name:
`use vstd::resource::set::{GhostSetAuth, GhostSingleton};` (and `use vstd::resource::Loc;` for the
id type). Both are tracked: proof-only, never copied, and they cannot be built from nothing.

| Spec | Meaning |
|---|---|
| `auth@` for `auth: GhostSetAuth<T>` | the whole set, a `Set<T>`. In the exercise `auth` sits in a `Tracked` field, so the set is `pool.auth@@`: the first `@` opens the `Tracked`, the second is the authority's view |
| `s@` for `s: GhostSingleton<T>` | the one value `s` stands for. Whoever holds `s` owns that value's membership |
| `auth.id()`, `s.id()` | a `Loc`: which set the piece belongs to. `s.id() == auth.id()` says "`s` is a piece of this set" |
| `s@.id()`, `s@@` for `s: Tracked<GhostSingleton<T>>` | the same two things for a token wrapped in a `Tracked`, as `acquire` returns it: the first `@` opens the `Tracked` |

`view` and `id` are closed: what is known about them comes only from the `ensures` of the proof
fns below. The resource keeps one promise: each value in `auth@` is owned by **at most one** piece
(a singleton, or a `GhostSubset` of several values), and no piece exists for a value outside it. A
piece can be dropped, which leaves its value in `auth@` with no owner at all (Traps); what can
never happen is two pieces for one value. `insert` refuses a value already in the
set (R4), `agree` lets a singleton show its value is in the set (R5), and `disjoint` shows that two
singletons of one set differ (R7). In the exercise this is the uniqueness: an id handed out comes
with its singleton, so it cannot be handed out again until the singleton is given back.

**Terms.** `next` is the lowest id never handed out. `free` is the stack of ids given back; `pop`
takes its last entry. An id is **held** when it is in `auth@@`. Your `wf()` says how `next`,
`free` and `auth@@` fit together; the frozen `ensures` fix every result, so the choice of `wf` is
yours as long as `new_pool` can establish it and each function keeps it.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M095` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| precondition not satisfied at `….insert(x)` (and into `resource/impls/set.rs`) | `x` is not known to be outside the set: the set version of a missing `if contains_key` | a `wf` fact that rules it out: held ids below `next` (R1), free ids not held |
| postcondition not satisfied on `final(pool).wf()` | one of your `wf` facts is not known at the return; the tree marks which (`✘`) | the ghost step that supplies it (`agree`, `delete_singleton`, the `next` update), or a stronger `wf` (R2) |
| postcondition not satisfied on `p.wf()` in `new_pool` | the authority's set is unknown, as for `GhostSetAuth::dummy()` | `GhostSetAuth::new(Set::empty())` (R3) |
| postcondition not satisfied on the `match r` clause of `acquire_unique`, tree `!(x == old(held).view()) ✘` | nothing says the new id differs from `held@` | `s.borrow_mut().disjoint(held);` in a `proof { }` block (R7, W3) |
| E0596 `cannot borrow s as mutable, as it is not declared as mutable` | `s.borrow_mut()` on a `Tracked` local bound without `mut` | bind it as `mut s` (in a `match` arm: `Some((x, mut s))`) |
| E0532 `expected tuple struct or tuple variant, found struct Tracked` | a `Tracked(..)` pattern in a `match` arm, as in `Some((x, Tracked(mut s)))`. It works in parameters and `let`, not in a `match` | bind the whole `Tracked` (`mut s`) and lend it with `s.borrow_mut()` |
| `cannot take mutable borrow of ghost-mode place` | `pool.auth@.insert(x)`: `@` gives a spec copy of the authority, which cannot change. Mode errors come before verification: there is no `verification results` line | `pool.auth.borrow_mut().insert(x)` |
| ``cannot call function `…::insert` with mode proof`` | `let s = pool.auth.borrow_mut().insert(x);`: a proof fn in a plain exec statement | `let tracked s = …;`, or a `proof { }` block |
| `expression has mode spec, expected mode proof` | `s.agree(&pool.auth@)`: `agree` needs the tracked authority, and `@` is a spec copy | `s.agree(pool.auth.borrow())` (W2) |
| E0507 `cannot move out of pool.auth which is behind a mutable reference` | `let Tracked(a) = pool.auth;` in a function that only borrows the pool | change it in place: `.borrow_mut()` / `.borrow()` |
| E0507 `cannot move out of a shared reference` (or `of a mutable reference`) | `let Tracked(a) = &pool.auth;` (or `&mut pool.auth`): rustc's "consider borrowing here" help for the error above. A `Tracked(a)` pattern still moves; its further `clone` help does not apply | `.borrow_mut()` / `.borrow()`, not a pattern |
| E0382 `borrow of moved value: s` | `s.agree(..)` after `delete_singleton(s)`: the delete consumed `s` | agree first, then delete (W2) |
| E0277 `the trait bound Set<u64>: SpecEq<Option<Set<u64>>> is not satisfied` | `auth@@ == Set::new(..)` in `wf`: `Set::new` returns an `Option<Set<_>>` in this vstd | state the set by membership: `forall\|x\| #[trigger] … .contains(x) ==> …` (R1) |

In the trees `a@.contains(x)` for an authority `a` is printed as `a.view().to_iset().contains(x)`,
and the view of a `Tracked` is dropped: `pool.auth@@` prints as `pool.auth.view()` and `t@@` as
`t.view()`. `v@[i]` is printed as `v.view().index(i)`, `mut_ref_current(old(p))` is `old(p)` and `mut_ref_future(old(p))` is
`final(p)`, and a by-value parameter `t` is `old(t)`.

---

## Part 1 · `wf`

Statement: write the body of `wf()`. `acquire` and `release` assume it and must return it, and
`new_pool` must establish it. It ties three things: `next`, the stack `free`, and the set of held
ids `auth@@`. What it has to provide is what `insert` needs (R4): the id about to be handed out,
popped or `next`, is not held.

### A set described by membership

**R1 · `forall|x| #[trigger] a@.contains(x) ==> x < n`** in a `requires` (or in `wf`) changes
the **context**: every member is below `n`, so `n` itself is known not to be a member, which is
what `insert` (R4) asks. The trigger is the `contains` term, so the fact fires wherever
`a@.contains(e)` appears, including inside `insert`'s precondition. Describe a set this way, or by
index over a `Vec`; `Set::new(..)` returns an `Option` in this vstd (E0277 in the table above).
Placeholders: `a: GhostSetAuth<u32>` (tracked, `&mut`), `n: u32`.

| Experiment | Verifier |
|---|---|
| off R1 `forall\|x: u32\| #[trigger] old(a)@.contains(x) ==> x < n,` | ✗ precondition `a.insert(n)` |
| probe `assert(!a@.contains(n));` | ✓ known |

### No repeats in a stack

**R2 · `s.no_duplicates()`** changes the **context**: entries at different indices differ. So
after the last entry is dropped (a pop), no remaining entry equals it. Without it the popped value
may still sit lower in the stack, and once it is handed out it would be both held and free.
Placeholders: `s: Seq<u32>` with `s.len() > 0`.

| Experiment | Verifier |
|---|---|
| off R2 `s.no_duplicates(),` | ✗ postcondition `forall\|i: int\| 0 <= i < s.len() - 1 ==> s.drop_last()[i] != s.last()` |
| probe `assert(s.drop_last().len() == s.len() - 1);` | ✓ known |

The exercise's `wf` has one R1 fact about `auth@@`, one fact per index of `free` (a bound by
`next`, and "not in `auth@@`"), and one R2 fact.

## Part 2 · `new_pool`

Statement: a pool with `next == 0`, an empty `free`, and `wf()`.

**R3 · `let tracked (a, _all) = GhostSetAuth::new(s);`** changes the **context**: `a` is a new
authority with `a@ == s`, and `_all` is a `GhostSubset` of all of `s` with the same id (unused
here, so dropped). `let tracked` is proof code that may stand in an exec body. The element type
is inferred from where `a` goes (the struct field); `GhostSetAuth::<u64>::new(..)` spells it out.
`GhostSetAuth::dummy()` also gives an authority, but nothing is known about its set. Placeholders: the guide's `Raffle`,
whose `ok()` bounds every member by `sold`.

| Experiment | Verifier |
|---|---|
| probe `assert(a@ == Set::<u32>::empty());` | ✓ known |
| probe `let tracked a = GhostSetAuth::<u32>::dummy();` | ✗ postcondition `r.ok()` · ✘ `r.ok()` |

## Part 3 · `acquire`

Statement: on a `wf()` pool, pop an id off `free` if there is one, otherwise take `next` and raise
it. Return the id with a singleton of the pool's set standing for it. Return `None` exactly when
`free` is empty and `next == u64::MAX`, and then leave `free` and `next` as they are. The pool
stays `wf()` and keeps its id.

**R4 · `let tracked t = a.insert(v);`** (`a: &mut GhostSetAuth`) changes the **context**:
afterwards `final(a)@ == old(a)@.insert(v)`, `t@ == v` and `t.id() == a.id()`. Its `requires`,
`!old(a)@.contains(v)`, is a **goal** at the call: the same value never gets two singletons. On a
`Tracked` field behind `&mut`, write `pool.auth.borrow_mut().insert(v)` on the right of a
`let tracked`. Placeholders: `a` (tracked, `&mut`), `v: u32`.

| Experiment | Verifier |
|---|---|
| off R4 `!old(a)@.contains(v),` | ✗ precondition `let tracked t = a.insert(v);` |
| probe `assert(a@.contains(v));` | ✓ known |
| probe `let tracked t2 = a.insert(v);` | ✗ precondition `let tracked t2 = a.insert(v);` |

The second probe inserts `v` again: after the first insert it is in the set.

### Worked combination

**W1 · R1 + R4 through a field:** sell the next raffle ticket. `ok()` bounds every number out by
`sold` (R1), so `sold` is fresh. Insert it through `r.stubs.borrow_mut()` (R4), then raise `sold`
so that `ok()` holds again.

| Experiment | Verifier |
|---|---|
| off W1 `r.sold = r.sold + 1;` | ✗ postcondition `final(r).ok()` · ✘ `(mut_ref_future(old(r))).ok()` |

The exercise's `next` branch is W1. Its pop branch inserts the popped id instead, which your `wf`
must show is not held; R2 then keeps the rest of `free` apart from it.

## Part 4 · `release`

Statement: given a `wf()` pool, an id, and the singleton `s` for it (`s@ == id`, same pool id),
push the id onto `free` and leave `next` alone. The pool must stay `wf()`. There is no run-time
check: holding `s` is the proof that `id` is held.

**R5 · `t.agree(a);`** (`t: &GhostSingleton`, `a: &GhostSetAuth`) changes the **context**:
afterwards `a@.contains(t@)`. Its one `requires`, `t.id() == a.id()`, is a **goal**. Before the
call nothing ties `t@` to `a@`, even with the ids equal. `agree` only reads the authority, so lend
a `Tracked` field with `.borrow()`. Placeholders: `a`, `t` (tracked, by reference), `n: u32` with
every member of `a@` below `n`.

| Experiment | Verifier |
|---|---|
| probe `assert(a@.contains(t@));` | ✗ unknown |
| off R5 `t.agree(a);` | ✗ postcondition `t@ < n` |

The probe sits before the call: membership is not known until `agree` says so.

**R6 · `a.delete_singleton(t);`** (`a: &mut GhostSetAuth`, `t` moved in) changes the **context**:
afterwards `final(a)@ == old(a)@.remove(t@)`, and `t` is gone. Its `requires` is
`t.id() == a.id()`. Placeholders: `a` (tracked, `&mut`), `t` (tracked, owned).

| Experiment | Verifier |
|---|---|
| off R6 `a.delete_singleton(t);` | ✗ postcondition `!final(a)@.contains(t@)` · ✘ `!((mut_ref_future(old(a))).view().to_iset().contains(old(t).view()))` |

Without the step `t` is simply dropped: Verus allows that, and the value stays in the set.

### Worked combination

**W2 · R5 + R6 through a field:** take a raffle stub back and report its number. In one
`proof { }` block: `agree` with `r.stubs.borrow()` (read-only), then `delete_singleton` with
`r.stubs.borrow_mut()`. The order is forced: the delete consumes `t`.

| Experiment | Verifier |
|---|---|
| off W2 `t.agree(r.stubs.borrow());` | ✗ postcondition `n@ < old(r).sold` · ✘ `n < (mut_ref_current(old(r))).sold` |
| off W2 `r.stubs.borrow_mut().delete_singleton(t);` | ✗ postcondition `!final(r).stubs@@.contains(n@)` · ✘ `!((mut_ref_future(old(r))).stubs.view().to_iset().contains(n))` |

The exercise is W2 followed by the push, on the one field `pool.auth`. What `agree` buys there is
different: the id is held, so by your `wf` it is below `next` and not in `free`, which keeps
`free` without repeats (R2) after the push.

## Part 5 · `acquire_unique`

Statement: on a `wf()` pool, while someone still holds a token `held` of the pool (lent to you by
reference, same id), acquire an id as `acquire` does and show it is not `held@`. `None` only when
the pool is exhausted. This is the title at the level of the pool: a recycled id never collides
with one still held.

**R7 · `s.disjoint(t);`** (`s: &mut GhostSingleton`, `t: &GhostSingleton`, same id) changes the
**context**: afterwards `s@ != t@`, with `s`'s value and id unchanged. Two singletons of one set
never stand for one value. Placeholders: `s` (tracked, `&mut`), `t` (tracked, by reference) with
`t@ == 7`.

| Experiment | Verifier |
|---|---|
| probe `assert(s@ != 7);` | ✗ unknown |
| off R7 `s.disjoint(t);` | ✗ postcondition `final(s)@ != 7` |

### Worked combination

**W3 · R7 on a token returned in a `Tracked`:** sell a raffle ticket (W1) while someone holds a
stub `held`, and show the new ticket's number is not `held@`. `w1_sell`'s `ensures` say nothing
about `held`. The new stub `t` is a `Tracked<GhostSingleton<u32>>` in an exec variable, and
`disjoint` wants it by `&mut`: declare it `let mut t`, and lend it with `t.borrow_mut()` in a
`proof { }` block (`t@` is a spec copy and cannot be lent).

| Experiment | Verifier |
|---|---|
| off W3 `t.borrow_mut().disjoint(held);` | ✗ postcondition `t@@ != held@` · ✘ `!(t.view() == old(held).view())` |

The exercise is `acquire` followed by W3 inside the `Some` arm of a `match` on its result. A
`Tracked(..)` pattern is not allowed in a `match` arm (E0532 in the table above): bind the whole
`Tracked` as `mut s`. There is a second way, through your `wf` instead of `disjoint`: before the
call, `held.agree(pool.auth.borrow())` (R5) puts `held@` in `auth@@`, and your `wf` then keeps it
off `free` and below `next`, so neither candidate `acquire` can return equals it.

## Traps

- **Holding the singleton is not enough.** Even with the ids equal, `auth@@` says nothing about
  `s@` until `s.agree(..)` (R5). In `release` that one call is what rules out "already free".
- **A dropped singleton is not an error.** Forgetting `delete_singleton` leaves the id in
  `auth@@` and also in `free`; only `wf` notices (R6).
- **`@` is a spec copy.** `pool.auth@.insert(x)` is a mode error ("cannot take mutable borrow of
  ghost-mode place"), and `s.agree(&pool.auth@)` is "expression has mode spec, expected mode
  proof". Lend the field: `.borrow_mut()` to change it, `.borrow()` to read it.
- **Behind `&mut`, the authority cannot be moved out.** `let Tracked(a) = pool.auth;` is E0507,
  and rustc's suggested `&pool.auth` is E0507 again ("cannot move out of a shared reference").
- **Proof fns need proof code.** `let s = pool.auth.borrow_mut().insert(x);` is "cannot call
  function … with mode proof": write `let tracked s = …;`.
- **No `Set::new` in `wf`.** It returns an `Option` here (E0277). State the set by membership (R1).
- **State `free` facts by index, not with `Seq::contains`.** `free@.contains(x)` is an `exists`.
  A `wf` built on `auth@@.contains(x) <==> x < next && !free@.contains(x)` (plus a bound and
  `no_duplicates`) leaves `final(pool).wf()` unproved in both `acquire` and `release`, with
  `!(… free.view().contains(x)) ✘` in the tree. `forall|i: int| 0 <= i < free.len() ==> …free@[i]…`
  needs no extra step.
- **`free` needs no repeats** (R2). Without it the pop branch of `acquire` cannot show the
  remaining stack misses the id it just handed out.
- **No `Tracked(..)` pattern in a `match` arm.** `Some((x, Tracked(mut s)))` is E0532. Bind
  `Some((x, mut s))` and use `s.borrow_mut()` in a `proof { }` block; without `mut`, E0596.
- **`next` must move past the id it hands out.** Forgetting `pool.next = pool.next + 1;` fails
  `wf` (the held id is not below `next`) and the frozen `next` clause.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| import the ghost set pieces | `use vstd::resource::set::{GhostSetAuth, GhostSingleton};` | |
| the set of an authority in a `Tracked` field | `pool.auth@@` | |
| "every member is below `n`" | `forall\|x: u64\| #[trigger] a@.contains(x) ==> x < n` | R1 |
| "no value twice in a stack" | `v@.no_duplicates()` | R2 |
| a new, empty authority | `let tracked (a, _all) = GhostSetAuth::<u64>::new(Set::empty());` | R3 |
| hand out value `v` with its singleton | `let tracked s = pool.auth.borrow_mut().insert(v);` (needs `v` not in the set) | R4 |
| learn that a singleton's value is in the set | `s.agree(pool.auth.borrow());` | R5 |
| take a singleton back | `pool.auth.borrow_mut().delete_singleton(s);` (after any `agree`) | R6 |
| two singletons of one set differ | `a.disjoint(b);` (`a` by `&mut`, `b` by `&`) | R7 |
| the same, for a token in a `Tracked` local | `let mut t = …;` then `proof { t.borrow_mut().disjoint(held); }` | W3 |
| return a value with its singleton | `Some((x, Tracked(s)))` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
