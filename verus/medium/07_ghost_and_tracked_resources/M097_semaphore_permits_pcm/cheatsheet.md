# M097 · Semaphore permits as a resource algebra: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `&mut` parameters with `old`/`final`,
structs, `u32`/`u64`, `spec fn`, `proof fn`, `proof { }` blocks in exec code. From M087: tracked
values, `let tracked`, `Tracked<T>` fields changed through `.borrow_mut()`, and an exec number that
must follow a tracked amount (`wf`). From M095: a `Loc` as the id that ties a ghost token to its
owner. **New here:** `vstd::resource::pcm::Resource<P>` over a resource algebra you can read
(`ResourceAlgebra` + `PCM`): `split`, `join`, `validate`, and `extract` to move a Resource out of
a `Tracked` field; a proof fn whose `ensures` is `false`.

**Terms.** A **resource algebra** (RA) is a type of ghost values with an operation `op(a, b)`
(here: add the counts), a predicate `valid` (here: count `<= 3`), and, for a **PCM** (partial
commutative monoid: an RA with a unit), a `unit()` with `op(a, unit()) == a` (here: count 0).
`op` must be associative and commutative, and `valid(op(a, b))` must imply `valid(a)`; those laws
are the trait's proof fns, given here with empty bodies (they prove by themselves). A
**`Resource<P>`** is a tracked piece of ghost state: `r.value()` is its value in `P`, and
`r.loc()` (a `Loc`) says which ghost variable it is a piece of. vstd's one rule: **all pieces at
one loc together op to a valid value.** No vstd function makes a piece with count > 0 at an
existing loc from nothing: `Resource::create_unit(loc)` makes a piece at any loc, but only the unit
(count 0); `update` needs a frame-preserving change, and none raises a count here; and
`Resource::alloc(v)` ensures only `out.value() == v`, so its loc is one nothing is known about (vstd's
model makes it fresh, but the verifier is never told so). A piece with count 1 at the pool's loc is
therefore a permit that really came out of the pool. `value()` and `loc()` are uninterpreted:
everything known about them comes from the `ensures` of the Resource proof fns.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M097` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| precondition not satisfied at `all.split(..)` (`note: failed precondition` in `resource/pcm.rs`) | the split's `requires`, `all.value() == Tix::op(left, right)`, is not known. In `acquire` this is the missing `avail == 0` guard: with `avail == 0` there is no `left` | return `None` first when `avail == 0` (R1) |
| precondition not satisfied at `x.join(y)` | the two pieces are not known to share a loc | the `requires` that ties `p.loc()` to the pool's loc is what makes it true (R3) |
| possible arithmetic underflow/overflow on `pool.avail + 1` | nothing bounds `avail`: `wf()` only says it equals the pool's count | `validate` the joined Resource (R4) |
| postcondition not satisfied on `final(pool).avail <= 3` | no validate, or a validate of the pool's Resource before the join (that gives `avail <= 3`, not `avail + 1 <= 3`), or `p` was not joined (then `wf()` fails too) | join `p` first (R3), then validate the joined Resource (R4) |
| possible arithmetic underflow/overflow on `pool.avail - 1` | `avail` may be 0 | the `avail == 0` guard |
| postcondition not satisfied on `final(pool).wf()` | the pool's count and `avail` disagree at the return; the clause that fails with it says why. With `final(pool).loc() == old(pool).loc()`: after `extract` no Resource was put back (the field holds one nothing is known about). With the `match r` clause (`acquire`): `avail` was not decremented. With `final(pool).avail <= 3` (`release`): `p` was not joined (and, if nothing was validated, also an overflow on `pool.avail + 1`) | `pool.permits = Tracked(..);` (R2); the `avail` update; the join (R3) |
| postcondition not satisfied on `false` | the facts in hand are not contradictory yet: not all four pieces were joined, or the joined piece was not validated | join all four (R3), then `validate` (R4) |
| `cannot take mutable borrow of ghost-mode place` | `pool.permits@.extract()`: `@` gives a spec copy, not the tracked Resource. Mode errors come before verification: there is no `verification results` line | `pool.permits.borrow_mut().extract()` (R2) |
| E0507 ``cannot move out of `pool.permits` which is behind a mutable reference`` | `let Tracked(all) = pool.permits;` on a borrowed pool | `extract` (R2) |
| E0507 `cannot move out of a shared reference` (or `of a mutable reference`) at `let Tracked(all) = &pool.permits;` | rustc's "consider borrowing here" help for the error above: the `Tracked(all)` pattern still moves the Resource out (and the `clone` help does not apply: a tracked value is never copied) | `extract` (R2), not a pattern |
| E0507 `cannot move out of a mutable reference` at `pool.permits.borrow_mut().split(..)` or `.join(p)` | `split` and `join` take the Resource by value, and `borrow_mut()` only lends it | `extract` it first, into a `let tracked` (R2) |
| ``cannot call function `…::validate` with mode proof`` | `back.validate();` written as a plain exec statement | `proof { back.validate(); }` |
| E0308 `mismatched types` (`expected nat, found int`) at `Tix { n: pool.avail - 1 }` | in ghost code `pool.avail - 1` is an `int` | `Tix { n: (pool.avail - 1) as nat }` |
| `The Verus types 'nat' and 'int' can only be used in ghost code` | `let (rest, one) = all.split(..)` without `tracked`: the line is exec code | `let tracked (rest, one) = …` |
| `datatype is opaque here` under a failed `loc() == …` | a `Loc` compared field by field; not a separate error | the missing put-back (R2) |

In the trees, for a `&mut` parameter `mut_ref_current(old(pool))` is `old(pool)` and
`mut_ref_future(old(pool))` is `final(pool)`. A failed `match r { … }` postcondition can show every
line of its tree as ✔: look at the line the error points to.

---

## Part 1 · `acquire`

Statement: the pool is `wf()` (its Resource's count equals `avail`). If `avail` is 0, return `None`
and change nothing. Otherwise hand out a permit: a Resource with count 1 at the pool's loc, and
`avail` drops by 1. Either way the pool stays `wf()` and keeps its loc. `acquire` cannot make the
permit: it must come out of the pool's Resource.

### Splitting a Resource

**R1 · `r.split(a, b)`** on a Resource `r` held by value changes the **context**: `r` is gone, and
there are two Resources at `r`'s loc, with values `a` and `b`. Its `requires`,
`r.value() == op(a, b)`, is a **goal** at the call, which the known facts about `r` must make true.
`op` is an `open spec fn`, so the verifier unfolds it by itself (first probe). For a count, splitting
off 1 needs a count of at least 1: with count 0, `(s - 1) as nat` is not `s - 1` and the split's
`requires` fails. Placeholders: `r: Resource<Seats>` (tracked), `Seats { s }` with valid `s <= 4`.

| Experiment | Verifier |
|---|---|
| probe `assert(Seats::op(Seats { s: 2 }, Seats { s: 1 }) == Seats { s: 3 });` | ✓ known |
| probe `assert(r.value() == Seats::op(Seats { s: (r.value().s - 1) as nat }, Seats { s: 1 }));` | ✓ known |
| off R1 `r.value().s >= 1,` | ✗ precondition `r.split(Seats { s: (r.value().s - 1) as nat }, Seats { s: 1 })` · ✗ postcondition `out.0.value().s + 1 == r.value().s` |

### Out of the field and back

**R2 · `let tracked all = t.seats.borrow_mut().extract();`** changes the **context**: the Resource
moves out of the `Tracked` field into `all`, owned here, with the same value and loc, so it can be
split (R1) or joined (R3), which take it by value. The field is left holding a Resource about which
nothing is known, so `ok()` (`wf()` in the exercise) is false there (second probe). The assignment
`t.seats = Tracked(x);` puts a Resource back, and afterwards `t.seats@` is `x`. `let tracked …` is
proof code that may stand directly in an exec body (M087). Placeholders: `t: &mut Table` with
`free: u32` and `seats: Tracked<Resource<Seats>>`.

| Experiment | Verifier |
|---|---|
| probe `assert(all.value().s == t.free);` | ✓ known |
| probe `assert(t.ok());` | ✗ assertion `assert(t.ok());` |
| off R2 `t.seats = Tracked(all);` | ✗ postcondition `final(t).ok()` · ✗ postcondition `final(t).at() == old(t).at()` · ✘ `(mut_ref_future(old(t))).ok()` |

### Worked combination

**W1 · R2 + R1:** seat a party of two. The table's Resource comes out of its field (R2), two seats
are split off (R1), the rest goes back into the field (R2), and `free` follows. `free >= 2` is in the
`requires`, so the split's `requires` holds.

| Experiment | Verifier |
|---|---|
| off W1 `t.seats = Tracked(rest);` | ✗ postcondition `final(t).ok()` · ✗ postcondition `final(t).at() == old(t).at()` |
| off W1 `t.free = t.free - 2;` | ✗ postcondition `final(t).ok()` · ✗ postcondition `final(t).free == old(t).free - 2` |

The exercise is W1 with one permit instead of two, and with the guard: nothing in `acquire`'s
`requires` says `avail >= 1`, so it must return `None` first when `avail == 0`.

## Part 2 · `release`

Statement: the pool is `wf()`, and `p` is a Resource with count 1 at the pool's loc. Take it back:
the pool stays `wf()`, keeps its loc, and `avail` grows by 1 and stays `<= 3`, with no run-time
check that `avail` is below 3.

### Joining Resources

**R3 · `a.join(b)`** on two Resources held by value changes the **context**: both are gone, and one
Resource at `a`'s loc has value `op(a.value(), b.value())`. Its `requires`, `a.loc() == b.loc()`, is
a **goal** at the call: pieces of different ghost variables never join. Joining does not tell you
the result is valid (probe): that is R4. Placeholders: `a b: Resource<Seats>` (tracked).

| Experiment | Verifier |
|---|---|
| off R3 `a.loc() == b.loc(),` | ✗ precondition `let tracked c = a.join(b);` |
| probe `assert(c.value().s <= 4);` | ✗ assertion `assert(c.value().s <= 4);` |

### Validity gives the bound

**R4 · `r.validate()`** changes the **context**: `r.value().valid()` becomes known (for Seats,
`s <= 4`). It takes `r` by reference, so `r` is still there afterwards; on a field, write
`t.seats.borrow().validate()`, and in exec code put it in `proof { }`. This is the only source of
a bound: `ok()` says the count equals `free`, not that it is small. And since `join` needs one loc,
validating a joined piece bounds the sum of all the pieces that went in (second experiment).
Placeholders: `t: &Table`, `a b: Resource<Seats>` (tracked).

| Experiment | Verifier |
|---|---|
| probe `assert(t.free <= 4);` | ✗ assertion `assert(t.free <= 4);` |
| off R4 `proof { t.seats.borrow().validate(); }` | ✗ overflow `t.free + 1` · ✘ `t.free + 1 < 4294967296` |
| off R4 `c.validate();` | ✗ postcondition `a.value().s + b.value().s <= 4` |

### Worked combination

**W2 · R2 + R3 + R4:** a party of two leaves. Their seats join the table's Resource (R2, R3), and
validating the joined Resource bounds the count (R4), so `free + 2` cannot overflow, with no
run-time check. Then the Resource goes back into the field (R2).

| Experiment | Verifier |
|---|---|
| off W2 `proof { back.validate(); }` | ✗ overflow `t.free = t.free + 2;` · ✘ `(mut_ref_current(t)).free + 2 < 4294967296` |

The exercise is W2 with one permit, plus the clause `final(pool).avail <= 3`. That clause is why
the order matters: validating the pool's Resource *before* the join gives `avail <= 3`, enough
for `avail + 1` not to overflow a `u64`, but it does not rule out `avail == 3`. Validating the
piece with the permit joined in gives `avail + 1 <= 3`: a returned permit can never overfill the
pool.

## Part 3 · `no_fourth`

Statement: four Resources at one loc, each with count 1, cannot all exist: the `ensures` is
`false`. A proof fn with `ensures false` verifies exactly when its `requires` (and what can be
derived from the tracked arguments) are contradictory; a caller could then never hold the four.
Here nothing new is needed: join the four one after another (R3, each join needs the equal locs
from the `requires`), then `validate` the result (R4): its count is 4, and valid says `<= 3`.
`r4_together` is the two-piece version, with a bound instead of `false`.

## Traps

- **`split` and `join` take a Resource by value.** On a field, `pool.permits.borrow_mut().split(..)`
  is E0507 "cannot move out of a mutable reference". `extract` it into a `let tracked` first, and
  put a Resource back with `pool.permits = Tracked(..);` (R2).
- **`@` is a copy for specs.** `pool.permits@.extract()` is a mode error ("cannot take mutable
  borrow of ghost-mode place").
- **A `Tracked(..)` pattern always moves.** `let Tracked(all) = pool.permits;` is E0507, and rustc's
  suggested `&pool.permits` is E0507 again ("cannot move out of a shared reference").
- **`extract` leaves the field unknown.** Until a Resource is assigned back, `wf()` and the loc
  clause fail at the return.
- **The guard comes first.** Without `if pool.avail == 0 { return None; }`, the split's `requires`
  fails and `pool.avail - 1` may underflow.
- **No bound without `validate`.** `wf()` ties `avail` to the count, not the count to 3. In `release`,
  validate the *joined* Resource (R4): validating the pool's alone gives `avail <= 3`, and the
  postcondition `final(pool).avail <= 3` needs `avail + 1 <= 3`.
- **Ghost arithmetic is on `int`.** `Tix { n: (pool.avail - 1) as nat }`; without `as nat` it is
  E0308.
- **Permits can be dropped.** A tracked value may go unused, so a lost permit is never an error; it
  just never comes back. What the RA guarantees is the other direction: never more than 3 out.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| split a Resource you own | `let tracked (a, b) = r.split(Tix { n: … }, Tix { n: 1 });` (requires `r.value() == Tix::op(…, …)`) | R1 |
| move a Resource out of a `Tracked` field of `&mut s` | `let tracked r = s.f.borrow_mut().extract();` | R2 |
| put one back | `s.f = Tracked(r);` | R2 |
| join two pieces at one loc | `let tracked c = a.join(b);` (requires `a.loc() == b.loc()`) | R3 |
| learn that a piece is valid | `proof { r.validate(); }`, on a field `proof { s.f.borrow().validate(); }` | R4 |
| prove that some pieces cannot coexist | join them, validate, and let `valid` contradict the count | R3, R4 |
| a new Resource (at a loc nothing is known about) | `Resource::alloc(v)` (requires `v.valid()`), as in `new_pool` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
