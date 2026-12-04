# M093 · Per-key ownership of a table: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `&mut` parameters with `old`/`final`,
structs, `Vec` and `v@`, `spec fn`, `proof fn`, `proof { }` blocks, `map!` literals. From E099: the
authority `GhostMapAuth`, the points-to `GhostPointsTo`, their ids, and `agree`. From M086: tracked
values, `let tracked`, `Tracked<T>`, modules with `closed spec fn`, lending a tracked value as
`Tracked(&k)`. From M087: `.borrow_mut()` on a `Tracked` field, and an exec field kept in step
with a tracked one (`wf`). **New here:** making a ghost map (`GhostMapAuth::new`); the
**submap** `GhostSubmap`, which owns a set of keys; taking one key's points-to out of a submap
(`split_points_to`) and giving it back (`combine_points_to`); changing an entry together with the
authority (`update`); and a points-to as the proof that an index is in bounds.

**Terms.** A ghost map (`vstd::resource::map`) is split into tracked (proof-only, never copied)
pieces that share one id (a `Loc`):

| Piece | Spec | What holding it means |
|---|---|---|
| `auth: GhostMapAuth<K, V>` | `auth@`, the whole `Map<K, V>` | you see every entry, but may change one only together with its owner |
| `s: GhostSubmap<K, V>` | `s@`, a `Map<K, V>` | you own the keys of `s@`: nobody else holds them |
| `pt: GhostPointsTo<K, V>` | `pt.key()`, `pt.value()` | you own one key, holding that value |

In a struct the authority sits in a `Tracked` field: `self.auth@` unwraps the field (the
`GhostMapAuth`), so `self.auth@@` is the map. The ✔/✘ trees print it as `self.auth.view()`, with
one `view`.

Ownership is **per key**: two pieces of one map never own the same key. That is the **frame**:
whatever is done with the points-to of key 0, the points-to of key 1 that you kept is unchanged,
and its value is still the table's value at key 1.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M093` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| precondition not satisfied at `self.vals[k]` (pointing into `std_specs/vec.rs`) or at `self.vals.set(k, v)` (into `pervasive.rs`) | `k < 4` is not known: no `requires` bounds `k` | `pt.agree(self.auth.borrow())` first (R2): with `wf()` it gives the bound |
| postcondition not satisfied on `final(self).wf()`, ✘ `….auth.view().index(k) == ….vals.view().index(k)` | the authority and `vals` disagree at `k`: one was changed and not the other | the missing `update` (R3) or `vals.set` |
| postcondition not satisfied on `final(sub)@ == old(sub)@.insert(0, 7)`, ✘ `… =~= …` with "datatype is opaque here" | a points-to was not given back (or key 0 was not set to 7). The note is part of how a failed map `==` prints, not a separate error | `combine_points_to` for each one (R5) |
| precondition not satisfied at `split_points_to` (into `resource/impls/map.rs`) | the key is not in the submap: it was never there, or it was already split off | split each key once (R4) |
| precondition not satisfied at `t.get(..)` on `pt.key() == k as nat` (at `t.set(..)`: `old(pt).key() == k as nat`) | the points-to lent is for another key | lend the points-to of that key |
| ``cannot call function `…value` with mode spec`` | `pt.value()` used as an exec value. It is spec | read the exec `vals` (after R2) |
| expression has mode spec, expected mode proof | `pt.agree(&self.auth@)`: `@` is a spec copy, agree wants the tracked authority | `self.auth.borrow()` (R2) |
| cannot take mutable borrow of ghost-mode place | `pt.update(&mut self.auth@, v)`: a spec copy cannot be changed. Mode errors come before verification: there is no `verification results` line | `self.auth.borrow_mut()` (R3, W1) |
| E0507 ``cannot move out of `self.auth` which is behind a mutable reference`` | `let Tracked(a) = self.auth;` in `set`: that would leave the table without its authority | `.borrow_mut()`, not a pattern |
| E0507 `cannot move out of a shared reference` (or `of a mutable reference`) | `let Tracked(a) = &self.auth;` (or `&mut self.auth`): rustc's "consider borrowing here" help for the error above. The pattern `Tracked(a)` still moves; the further `clone` help does not apply to a tracked value | `.borrow_mut()` |
| E0616 ``field `vals` of struct `table::Table` is private`` | `t.vals` outside module `table` | `t.get(..)` / `t.set(..)` with a points-to |
| E0308 `mismatched types` … ``expected `&mut GhostPointsTo<nat, u64>` `` | `Tracked(p0)` passed where set wants a `&mut` (or get a `&`) | `Tracked(&mut p0)` for set, `Tracked(&p1)` for get |
| `banned for this problem: pub` (from `./check`) | your code wrote `pub` or `impl` outside the frozen regions | write helpers without `pub`; inside `table` they are private to it |

In the trees, for a `&mut` parameter `mut_ref_current(old(s))` is `old(s)` and
`mut_ref_future(old(s))` is `final(s)`; `m.contains_key(k)` prints as `m.dom().to_iset().contains(k)`;
`self.auth@@` (the map in the `Tracked` field) prints as `self.auth.view()`.

---

## Part 1 · `new`

Statement: return a `wf()` Table with four entries, all 0, and a submap with the table's id that
owns all four keys (its map is `0 => 0, 1 => 0, 2 => 0, 3 => 0`). `new` sits inside `table`, so
`wf()` and `id()` unfold there and the `Table { … }` literal is allowed.

### Making a ghost map

**R1 · `let tracked (book, tickets) = GhostMapAuth::new(m);`** changes the **context**: it makes a
fresh ghost map as two pieces with the same id, the authority (`book@ == m`) and a submap owning
every key of `m` (`tickets@ == m`). It is a proof fn, so it sits on the right of a `let tracked`,
which may stand directly in an exec body. There is no step to toggle: without the call there are
no pieces. Placeholders: `book` (authority), `tickets` (submap), the map
`map![0nat => 5u32, 1nat => 0u32, 2nat => 2u32]`.

| Experiment | Verifier |
|---|---|
| probe `assert(tickets@ == book@);` | ✓ known |
| probe `assert(tickets.id() == book.id());` | ✓ known |
| probe `assert(book@.contains_key(3));` | ✗ assertion `assert(book@.contains_key(3));` |

The authority goes into the struct as `book: Tracked(book)`, the submap out as `Tracked(tickets)`.
`ok()` (`wf()` in the exercise) then holds with no further step: the `map!` literal and the
`vec!` literal agree entry by entry.

## Part 2 · `get`

Statement: given a `wf()` table, an index `k: usize`, and a borrowed points-to `pt` of this table's
map (`pt.id() == self.id()`) for key `k`, return the table's value at `k`, which must be
`pt.value()`. There is no `k < 4` in `requires`.

### A points-to gives the bound and the value

**R2 · `proof { t.agree(l.book.borrow()); }`** changes the **context**: `t.key()` is a key of
`book@` holding `t.value()`. With `ok(l)` (`wf()`), whose domain is exactly the lockers 0 to 2, that
is also the bound `i < 3`, and `coats[i] == t.value()`. `l.book.borrow()` lends the authority inside the
`Tracked` field as `&GhostMapAuth`, which is what `agree` takes; `&l.book@` would be a spec copy.
Placeholders: `l: &Lockers`, `i: usize`, `t: &GhostPointsTo<nat, u32>` with `t.key() == i`.

| Experiment | Verifier |
|---|---|
| probe `assert(i < 3);` | ✗ assertion `assert(i < 3);` |
| off R2 `proof { t.agree(l.book.borrow()); }` | ✗ postcondition `r == (t.value() > 0)` · ✗ precondition `l.coats[i] > 0` |
| probe `assert(l.coats@[i as int] == t.value());` | ✓ known |

The probe `i < 3` sits before the step. Without the step the index `coats[i]` is not known to be
in bounds (the precondition, pointing into `std_specs/vec.rs`), and the value read is not known to
be the ticket's.

## Part 3 · `set`

Statement: given a `wf()` table and a `&mut` points-to `pt` for key `k` of its map, write `v` at
`k`. Afterwards the table is `wf()` with the same id, and `pt` has the same id and key and holds
`v`.

### Changing an entry with its owner

**R3 · `t.update(a, v);`** (a proof fn of the points-to, with the authority as `&mut`) changes
the **context** for both pieces at once: afterwards `t.value() == v` with the same key and id, and
`a@` is the old map with `t.key()` now holding `v` (vstd states it as
`old(a)@.union_prefer_right(map![t.key() => v])`, which equals `old(a)@.insert(t.key(), v)`). Its
one `requires`, a **goal** at the call, is `t.id() == a.id()`. Only the holder of the points-to
can change that entry, and only together with the authority. Placeholders:
`a: &mut GhostMapAuth<nat, u32>`, `t: &mut GhostPointsTo<nat, u32>`.

| Experiment | Verifier |
|---|---|
| off R3 `t.update(a, 0);` | ✗ postcondition `final(a)@ == old(a)@.insert(old(t).key(), 0)` · ✗ postcondition `final(t).value() == 0` · ✘ `(mut_ref_future(old(t))).value() == 0` |
| probe `assert(final(t).key() == old(t).key());` | ✓ known |

### Worked combination

**W1 · R2 + R3 through a `Tracked` field:** add `n` coats to locker `i`. `agree` (R2) gives the
bound and the current count; `update` (R3) gets the authority from `l.book.borrow_mut()` (as in
M087); then the exec count follows with `l.coats.set(i, c)`, so `ok()` holds again.

| Experiment | Verifier |
|---|---|
| off W1 `proof { t.update(l.book.borrow_mut(), c); }` | ✗ postcondition `ok(final(l))` · ✗ postcondition `final(t).value() == old(t).value() + n` · ✘ `(mut_ref_future(old(l))).book.view().index(i) == (mut_ref_future(old(l))).coats.view().index(i)` |

The exercise's `set` is shorter: the new value is given, so nothing is read first.

## Part 4 · `two_writers`

Statement: outside `table`, with a `wf()` table `t` and a `&mut` submap `sub` of its map that owns
keys 0 and 1, set key 0 to 7 and return the value of key 1. Afterwards the table is `wf()` with
the same id, `sub` holds everything it held before, with key 0 now 7
(`final(sub)@ == old(sub)@.insert(0, 7)`), and the result is `old(sub)@[1]`. Here `t.vals` and
`t.auth` are private: `get` and `set`, each shown a points-to, are the only way in.

### Taking one key out of a submap

**R4 · `let tracked t = s.split_points_to(k);`** on a `&mut GhostSubmap` changes the **context**:
`t` is the points-to of key `k`, with `s`'s id and holding `old(s)@[k]`, and `s` no longer owns `k`
(`s@ == old(s)@.remove(k)`). Its `requires`, a **goal**, is `s@.contains_key(k)`: a key is split
off once. There is no step to toggle: without the call there is no points-to. Placeholders:
`s: &mut GhostSubmap<nat, u32>`, key 2.

| Experiment | Verifier |
|---|---|
| probe `assert(t.value() == old(s)@[2]);` | ✓ known |
| probe `let tracked u = s.split_points_to(2);` | ✗ precondition `let tracked u = s.split_points_to(2);` |

### Giving it back

**R5 · `s.combine_points_to(t);`** changes the **context**: `t` goes back into `s`, so
`s@ == old(s)@.insert(t.key(), t.value())`, and `t` is used up. After the call you also know that
the key was not in `old(s)` (the probe sits after the step). Its `requires`, a **goal**, is `s.id() == t.id()`. Dropping `t` instead is no
error by itself (Verus lets a tracked value be dropped); the `ensures` that wants it back is what
fails. Placeholders: `s: &mut GhostSubmap<nat, u32>`, `t: GhostPointsTo<nat, u32>` (owned).

| Experiment | Verifier |
|---|---|
| off R5 `s.combine_points_to(t);` | ✗ postcondition `final(s)@ == old(s)@.insert(t.key(), t.value())` |
| probe `assert(!old(s)@.contains_key(t.key()));` | ✓ known |

### Worked combination

**W2 · R4 + R3 + R5 in proof code:** empty locker 2 of a bundle `s`: take its points-to out (R4),
update it together with the authority (R3), put it back (R5).

| Experiment | Verifier |
|---|---|
| probe `assert(s@.contains_key(2));` | ✗ assertion `assert(s@.contains_key(2));` |
| off W2 `s.combine_points_to(t);` | ✗ postcondition `final(s)@ == old(s)@.insert(2, 0)` · ✘ `(mut_ref_future(old(s))).view() =~= (mut_ref_current(old(s))).view().insert(2, 0)` |

The exercise is R4 twice (keys 0 and 1, both on the borrowed `sub`), then two exec calls in place
of R3: `t.set(0, Tracked(&mut p0), 7)` lends `p0` and `t.get(1, Tracked(&p1))` lends `p1`, then R5
twice on `sub` in one `proof { }` block. Nothing is needed between the set and the get: `set` was
never given `p1`, so `p1.value()` is still `old(sub)@[1]` (the frame).

## Traps

- **No bound on `k`, on purpose.** `get` and `set` have no `k < 4`: the points-to is the bound.
  Call `agree` (R2) before indexing `vals`, or the index is a precondition failure.
- **`@` is a spec copy, not the tracked authority.** `pt.agree(&self.auth@)` is "expression has
  mode spec, expected mode proof", and `pt.update(&mut self.auth@, v)` is "cannot take mutable
  borrow of ghost-mode place". Lend the field with `self.auth.borrow()` /
  `self.auth.borrow_mut()`.
- **Behind `&mut self`, the authority cannot be moved out.** `let Tracked(a) = self.auth;` is
  E0507, and rustc's suggested fix `&self.auth` is E0507 again ("cannot move out of a shared
  reference"): a `Tracked(a)` pattern always moves. Use `.borrow_mut()`.
- **`pt.value()` is spec.** Returning it from `get` is "cannot call function … with mode spec":
  the exec value comes from `vals`, and agree says it is the same number.
- **Tracked pieces can be dropped.** Forgetting to give `p0` or `p1` back is not an error by
  itself; the `final(sub)@` clause is what fails (R5).
- **A key leaves a submap once.** Splitting key 0 twice fails at the second `split_points_to`.
- **Lend, do not give.** set takes `Tracked(&mut p0)` and get `Tracked(&p1)`; `Tracked(p0)` is
  E0308. A lent points-to is still yours afterwards, so it can be combined back.
- **`let tracked mut p0`, `let tracked p1`.** `p0` is lent as `&mut`, so write `mut` (without it
  Verus happens to accept `Tracked(&mut p0)` in an exec body, but Rust would require it). `p1` is
  only lent as `&p1` and needs no `mut`.
- **No snapshot needed.** `sub` is a `&mut` parameter, so `old(sub)@` names its map at entry even
  after the splits.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| import the ghost map pieces | `use vstd::resource::map::{GhostMapAuth, GhostPointsTo, GhostSubmap};` | |
| a new ghost map: authority + submap of everything | `let tracked (auth, sub) = GhostMapAuth::new(m);` | R1 |
| the bound and the value from a points-to | `proof { pt.agree(self.auth.borrow()); }` | R2 |
| change one entry and the authority together | `proof { pt.update(self.auth.borrow_mut(), v); }` (`pt.update(a, v)` in proof code) | R3, W1 |
| take key `k`'s points-to out of a submap | `let tracked mut p = sub.split_points_to(k);` (`mut` if lent as `&mut`) | R4 |
| give it back | `proof { sub.combine_points_to(p); }` | R5, W2 |
| lend a points-to to an exec fn | `Tracked(&mut p)` (changed), `Tracked(&p)` (read) | |
| what a whole submap or authority holds | `sub@`, `auth@` (a `Map`); one entry: `pt.key()`, `pt.value()` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
