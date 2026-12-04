# M090 · Slot arena with per-slot permissions: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `&mut` parameters with `old`/`final`,
structs, `Vec` and its view `v@`, `spec fn`, `proof { }` blocks in exec code, the spec type
`Map<K, V>` (`contains_key`, `m[k]`, `insert`). E098 (*Bump a PCell through its permission*): a
cell and its permission `PointsTo`, the id link `p.id() == c.id()`, `read`/`write` with
`Tracked(..)`. E071 and E097: `tracked_remove`/`tracked_insert` on a tracked map, and a permission
dropped silently when it is not put back. M087: `.borrow_mut()` on a `Tracked` field behind
`&mut`. **New here:** cells that may be empty (`vstd::cell::pcell_maybe_uninit`: `PCell::empty`,
`put`, `take`, `is_init`, `value()`); a tracked map of permissions kept in a struct beside a
`Vec` of cells; a shared borrow of one permission out of that map (`tracked_borrow`); and writing
the well-formedness predicate `wf()` that links the two.

**The model.** Each slot is a cell, and the right to use it is a separate tracked permission (a
proof-only value that is moved or borrowed, never copied). The arena keeps both: the cells in an
exec `Vec`, the permissions in a tracked map keyed by slot index.

| Spec | Meaning |
|---|---|
| `self.cells@[k].id()`, `p.id()` | the cell's identity, and the identity of the cell permission `p` is for (`CellId`) |
| `p.is_init()`, `p.is_uninit()` | the cell holds a value / is empty |
| `p.value()` | the value in a full cell: a `u64` itself (pcell's `value()` in E098 returned `&u64`) |
| `self.perms@` | the tracked map inside the `Tracked` field, as a spec `Map<nat, PointsTo<u64>>` |
| `self@` (the frozen `view`) | `Map::new(perms@.dom(), …)`: the same keys as `perms@`, each `Some(value)` or `None` |
| `o->Some_0` | the value inside an `Option` known to be `Some` |

`id()` and the cell contents are `closed` in vstd: everything known about them comes from the
`ensures` of `PCell::empty`, `put`, `take` and `read`, and each of those needs the permission's
id to equal the cell's. `wf()` is yours to write. It is safe to leave to you because `new` (given)
must satisfy it and every `ensures` you are judged by is about `self@`.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M090` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| precondition not satisfied at `self.cells[i]…`, pointing into `std_specs/vec.rs` | `i` is not known to be an index into `cells` | `wf()` must bound every key of `perms` (R2) |
| precondition not satisfied at a `put`/`take`/`read` call, pointing into `pcell_maybe_uninit.rs`, tree `….id() == ….id() ✘` | the permission is not known to be this cell's | `wf()` must give the id link for every key (R2) |
| the same, tree `…mem_contents() == Uninit ✘` / `…mem_contents() is Init ✘` | `put` on a cell not known to be empty, `take`/`read` on one not known to be full | the `requires` about `self@[i]` gives it; read before you put back (R1) |
| precondition not satisfied at a `tracked_remove(k)` / `tracked_borrow(k)` | `k` is not known to be a key of the map | use a key the `requires` give (R3, R4) |
| postcondition not satisfied on `final(self)@ == old(self)@.insert(…)` only | a permission was taken out and not put back (dropped silently), or put back at the wrong key | the missing `tracked_insert` (R3) |
| postcondition not satisfied on `!old(self)@.contains_key(r as nat)` | the new index is not known to be fresh | `wf()` must bound every key below `cells.len()` (R2) |
| postcondition not satisfied on `final(self).wf()` | `wf()` is not kept: a key with no cell, or a cell that is not its permission's | push the new cell before you insert its permission (W1) |
| postcondition not satisfied on `r == old(self).cells.len()` or `final(self).cells.len() == old(self).cells.len() + 1` (or `== old(self).cells.len()` in `put`/`take`) | the index is not the old length (read after the push), or a cell too many or too few was pushed | read the length before the one push (W1) |
| `cannot take mutable borrow of ghost-mode place` | `self.perms@.tracked_insert(..)`: `@` is a spec copy of the map, which cannot change. Mode errors come before verification: there is no `verification results` line | `self.perms.borrow_mut().tracked_insert(..)` in proof code (R3) |
| `expression has mode spec, expected mode proof` | `let tracked p = self.perms@.tracked_borrow(..)`: a borrow from the spec copy | `self.perms.borrow().tracked_borrow(..)` (R4) |
| ``cannot call function `…::tracked_insert` with mode proof`` | a tracked-map call written as a plain exec statement | put it in `proof { }` (R3) |
| The Verus types 'nat' and 'int' can only be used in ghost code | the same mistake, caught earlier: `i as nat` in exec code | the same fix: the call goes in `proof { }` |
| E0507 `cannot move out of self.perms which is behind a mutable reference` | `let Tracked(m) = self.perms;` would leave the arena without its map | change the map in place with `.borrow_mut()` (R3) |
| E0507 `cannot move out of a shared reference` (or `of a mutable reference`) | `let Tracked(m) = &self.perms;` (or `&mut self.perms`), rustc's "consider borrowing here" help for the error above; or `*self.perms.borrow().tracked_borrow(k)`. A `Tracked(..)` pattern or a `*` still moves the value out; the `clone`/`Copy` help lines do not apply to a tracked value | `.borrow_mut()` (R3), `tracked_remove` to move a permission out, `tracked_borrow` without `*` to look at one (R4) |
| E0596 `cannot borrow self.perms as mutable, as it is behind a & reference` | `.borrow_mut()` in `get`, whose `self` is shared | `.borrow()` (R4) |
| E0308 `mismatched types` at a `read(Tracked(p))` | `p` is a `PointsTo`, not a reference: `*` in front of `tracked_borrow`, or `tracked_remove` on a shared map | `let tracked p = self.perms.borrow().tracked_borrow(k);` (R4) |
| E0614 `type u64 cannot be dereferenced` | `*p.value()`: this cell flavor's `value()` is the `u64` itself | `p.value()` |

The ✔/✘ trees print these names:

| The tree shows | It means |
|---|---|
| `mut_ref_current(old(self))`, `mut_ref_future(old(self))` | `old(self)` and `final(self)` |
| `….view()` | `@` |
| `m.dom().to_iset().contains(k)` | `m.contains_key(k)` |
| `old(i)`, `old(v)` for a by-value parameter | `i`, `v` as passed in |
| `….mem_contents() is Init`, `== Uninit` | `is_init()`, `is_uninit()` (the tree unfolds them) |
| `tmp%` | the cell or permission passed to the call |
| `A =~= B ✘` followed by `datatype is opaque here` | a failed `==` between maps, compared key by key; the note is not a separate error |

---

## Part 1 · `wf`

Statement: write the body of `wf()`. Each function below has it in its `requires` and `ensures`, so
it must say enough for all four to use the cells, and `new` (given: no cells, no permissions) and
every function must keep it true.

### What every cell call needs

**R1 · a maybe-uninit cell** changes the **context** through its permission `p`. `PCell::empty()`
makes an empty cell and its permission (`p.is_uninit()`, `p.id() == c.id()`).
`c.put(Tracked(&mut p), v)` needs the id link and an **empty** cell; afterwards `p.is_init()` and
`p.value() == v`. `c.take(Tracked(&mut p))` needs the id link and a **full** cell, returns
`p.value()` and leaves the cell empty. `c.read(Tracked(p))` (with `p` shared) needs the same and
returns `p.value()`, changing nothing. Placeholders: a local cell `c`, its permission `p`, a coat
tag `v: u64`.

| Experiment | Verifier |
|---|---|
| probe `assert(p.is_uninit());` | ✓ known |
| probe `let x = c.take(Tracked(&mut p));` | ✗ precondition `let x = c.take(Tracked(&mut p));` · ✘ `(mut_ref_current(tmp%)).mem_contents() is Init` |
| off R1 `c.put(Tracked(&mut p), v);` | ✗ postcondition `r == v,` · ✗ precondition `let r = c.take(Tracked(&mut p));` |
| probe `c.put(Tracked(&mut p), v);` | ✗ precondition `c.put(Tracked(&mut p), v);` · ✘ `(mut_ref_current(tmp%)).mem_contents() == Uninit` |
| probe `assert(p.value() == v);` | ✓ known |
| probe `assert(p.is_init());` | ✗ assertion `assert(p.is_init());` |

The second `put` probe fills a cell that is already full. The last probe comes after the `take`,
which leaves the cell empty.

### The per-key facts

**R2 · what a well-formedness predicate must say, key by key,** changes the **context** of every
function that has it in `requires`, and adds it as a **goal** wherever an `ensures` names it. To use
the permission for ticket `t` on its hook, two facts are goals: the exec index is in range, and the
permission is that hook's (the id link). `r2_peek_loose` has them as two separate `requires`.
The guide's `ok()` states both for every key of the map with one `forall`, triggered on
`self.tickets@.contains_key(t)`: any line that mentions a key gets its two facts. Because the bound
is stated for every key, a number above it is known **not** to be a key: that is how a fresh index
is proved fresh. Placeholders: the coat check `Coats { hooks, tickets }`, whose tickets are numbered
from 1 (ticket `t` is for `hooks[t - 1]`; the arena's slots are numbered from 0).

| Experiment | Verifier |
|---|---|
| off R2 `1 <= t <= hooks.len(),` | ✗ precondition `hooks[t - 1].read(Tracked(p))` · ✗ overflow `hooks[t - 1].read(Tracked(p))` |
| off R2 `p.id() == hooks@[t - 1].id(),` | ✗ precondition `hooks[t - 1].read(Tracked(p))` · ✘ `tmp%.id() == p.id()` |
| probe `assert(1 <= t <= self.hooks.len());` | ✓ known |
| probe `assert(self.tickets@[t as nat].id() == self.hooks@[t - 1].id());` | ✓ known |
| probe `assert(!self.tickets@.contains_key((self.hooks.len() + 1) as nat));` | ✓ known |
| probe `assert(!self.tickets@.contains_key(0));` | ✓ known |

Without the bound, `t - 1` may underflow (the overflow row) and the index may be out of range (the
precondition row, pointing into `std_specs/vec.rs`). The four probes are in `r2_what_ok_gives`,
under `ok()` and `t` being a key.

The exercise's `wf()` is R2's `ok()` for the arena: one `forall` over the keys of `perms`, with the
bound and the id link for slot index `k` (no offset).

## Part 2 · `alloc`

Statement: add one new empty slot. Its index `r` is the old `cells.len()`, `cells` grows by
exactly one, and `r` is not a key of `old(self)@`; afterwards `self@` is the old view with `r`
mapped to `None`, and `wf()` still holds. With `put` and `take` keeping the length, this makes the
keys of `self@` always `0 .. cells.len()`: no cell is wasted.

### Changing the tracked map behind `&mut self`

**R3 · a round trip through a tracked map in a `Tracked` field** changes the **context**.
`let tracked mut p = self.tickets.borrow_mut().tracked_remove(t as nat);` moves the permission out
(it needs `t` to be a key), a cell call uses it as `Tracked(&mut p)`, and
`proof { self.tickets.borrow_mut().tracked_insert(t as nat, p); }` puts it back. `.borrow_mut()`
lends the map inside the field as `&mut` (M087); `@` would be a spec copy. A `let tracked` may stand
directly in an exec body; a plain statement calling `tracked_insert` must be inside `proof { }`.
While `p` is out, the map lacks `t`. A permission that is never put back is dropped without any
error, and only the `ensures` about the map notice. `ok()` even still holds: fewer keys break no
link. Placeholders: `r3_retag`, which swaps the coat on ticket `t`'s hook for `v`.

| Experiment | Verifier |
|---|---|
| probe `let tracked mut q = self.tickets.borrow_mut().tracked_remove((t + 1) as nat);` | ✗ precondition `let tracked mut q = self.tickets.borrow_mut().tracked_remove((t + 1) as nat);` · ✗ postcondition `final(self).tickets@.dom() == old(self).tickets@.dom(),` |
| probe `assert(!self.tickets@.contains_key(t as nat));` | ✓ known |
| off R3 `proof { self.tickets.borrow_mut().tracked_insert(t as nat, p); }` | ✗ postcondition `final(self).tickets@.dom() == old(self).tickets@.dom(),` · ✗ postcondition `final(self).tickets@[t as nat].value() == v,` · ✘ `(mut_ref_future(old(self))).tickets.dom() =~= (mut_ref_current(old(self))).tickets.dom()` |

The first probe takes a key that is not known to be in the map: the precondition fails, and `q` is
then dropped, so the domain clause fails too. In the exercise the `requires` give the key, so no
`if self.perms@.contains_key(..)` is needed.

### Worked combination

**W1 · R1 + R3 + R2:** check a coat in on a new hook. The new cell holds the coat from the start
(`PCell::new(v)`, where the exercise wants an empty one), it is pushed at the end of `hooks`, and
the desk keeps its permission under the next ticket number, which is the **new** length (tickets
count from 1). `ok()` still holds: `push` leaves the old hooks as they were, so every old ticket
keeps its link. The new number is fresh because `ok()` bounds every old key by the old length.

| Experiment | Verifier |
|---|---|
| off W1 `self.hooks.push(c);` | ✗ postcondition `final(self).ok(),` · ✗ postcondition `!old(self).tickets@.contains_key(t as nat),` · ✘ `(mut_ref_future(old(self))).ok()` · ✘ `!((mut_ref_current(old(self))).tickets.dom().to_iset().contains(t))` |
| off W1 `proof { self.tickets.borrow_mut().tracked_insert(t as nat, p); }` | ✗ postcondition `final(self).tickets@.dom() == old(self).tickets@.dom().insert(t as nat),` · ✗ postcondition `final(self).tickets@[t as nat].value() == v,` · ✘ `(mut_ref_future(old(self))).tickets.dom() =~= (mut_ref_current(old(self))).tickets.dom().insert(t)` |

Without the push, the number `t` is the old length: an existing ticket, for a hook that is not the
new cell. The exercise is W1 with `PCell::empty()` and slots counted from 0, so the new index is
the **old** length, read before the push.

## Part 3 · `put`

Statement: slot `i` is a key and empty (`old(self)@[i as nat] is None`). Fill it with `v`:
afterwards `self@` is the old view with `i` mapped to `Some(v)`, `cells` has the same length, and
`wf()` still holds.

The exercise is R3's round trip on `self.perms` with one R1 call on `self.cells[i]` in the middle:
`tracked_remove` at `i`, `put` through `Tracked(&mut p)`, `tracked_insert` back at `i`. Two fields
of `self` are involved: the permission leaves `perms` and comes back, while `cells` is only indexed.
`wf()` gives the index and the id link at `i` (R2); the `requires` give the empty cell.

## Part 4 · `get`

Statement: slot `i` is a key and full. Return its value, `self@[i as nat]->Some_0`. Here `self` is
a shared `&Arena`.

### Looking at a permission without taking it

**R4 · `let tracked p = self.tickets.borrow().tracked_borrow(t as nat);`** in a fn with `&self`
changes the **context**: `p` is a shared borrow (`&PointsTo<u64>`) of the permission at key `t`
(which must be a key), and `p == self.tickets@[t]` is known. Nothing leaves the map, so nothing goes
back: `c.read(Tracked(p))` reads the cell, which must be full. `tracked_remove` is not available
here: the map is only borrowed shared. Placeholders: `r4_peek`, a look at the coat on ticket `t`'s
hook.

| Experiment | Verifier |
|---|---|
| off R4 `self.tickets@[t as nat].is_init(),` | ✗ precondition `self.hooks[t - 1].read(Tracked(p))` · ✘ `p.mem_contents() is Init` |
| probe `assert(p.id() == self.hooks@[t - 1].id());` | ✓ known |

The probe is the id link that `ok()` gives for key `t` (R2), now about the borrowed `p`.

The exercise is R4 with index `i` (no offset).

## Part 5 · `take`

Statement: slot `i` is a key and full. Empty it and return the value it held: afterwards `self@` is
the old view with `i` mapped to `None`, and `cells` has the same length.

The exercise is `put`'s shape (Part 3) with R1's `take` in place of `put`: keep the value `take`
returns in an exec local, put the permission back (R3), then return the local.

## Traps

- **A permission that is not put back is dropped silently.** Leaving out the `tracked_insert` still
  compiles; only the view clause `final(self)@ == …` fails. `wf()` still holds (fewer keys).
- **`@` is a spec copy.** `self.perms@.tracked_insert(..)` / `.tracked_remove(..)` is "cannot take
  mutable borrow of ghost-mode place", and `self.perms@.tracked_borrow(..)` is "expression has mode
  spec, expected mode proof". Use `self.perms.borrow_mut()` (R3) or `self.perms.borrow()` (R4).
- **The map cannot be moved out of a borrowed arena.** `let Tracked(m) = self.perms;` is E0507, and
  rustc's suggested `&self.perms` is E0507 again ("cannot move out of a shared reference"). Change
  it in place (R3).
- **Tracked-map calls are proof code.** `self.perms.borrow_mut().tracked_insert(i as nat, p);` as a
  plain exec statement fails on `i as nat` ("can only be used in ghost code") or on the call ("with
  mode proof"). Wrap it in `proof { }`. A `let tracked x = …;` line may stand on its own.
- **Quantify over the keys of `perms`, not over the indices of `cells`.** A `wf()` of the form
  `forall|k: int| 0 <= k < self.cells.len() ==> self.perms@.contains_key(k as nat) && …` does not
  bound the keys: alloc's freshness clause fails (with the trigger on `self.cells@[k]`,
  `final(self).wf()` too), and every `self.cells[i]` call gets "precondition not satisfied".
- **Index the view with `int`.** `self.cells@[k]` with `k: nat` is E0308 "mismatched types"; write
  `self.cells@[k as int]`.
- **`value()` is the `u64` here.** `*p.value()` (E098's pcell form) is E0614 "type `u64` cannot be
  dereferenced" for `pcell_maybe_uninit`.
- **`put` needs an empty cell, `take` and `read` a full one** (R1). The `requires` about `self@[i]`
  give that, through the frozen view.
- **alloc's index is the old length.** Read `self.cells.len()` before the push: read after it,
  `r == old(self).cells.len()` and `final(self).wf()` fail. W1's tickets count from 1, so it reads
  the length after. Push exactly one cell: an extra one fails the `cells.len() + 1` clause.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| import the cell types | `use vstd::cell::pcell_maybe_uninit::{PCell, PointsTo};` | |
| an empty cell and its permission | `let (c, Tracked(p)) = PCell::empty();` | R1 |
| fill / empty / read a cell | `c.put(Tracked(&mut p), v);` · `let x = c.take(Tracked(&mut p));` · `c.read(Tracked(p))` | R1 |
| the cell's state (spec) | `p.is_init()`, `p.is_uninit()`, `p.value()` (no `*`) | R1 |
| a well-formedness predicate for keys and slots | `forall\|t: nat\| #[trigger] m.contains_key(t) ==> (t in range) && (m[t] is its cell's permission)`, as `ok()` in the guide | R2 |
| take a permission out of a map in a field of `&mut self` | `let tracked mut p = self.perms.borrow_mut().tracked_remove(k);` | R3 |
| put it back | `proof { self.perms.borrow_mut().tracked_insert(k, p); }` | R3 |
| look at a permission in a field of `&self` | `let tracked p = self.perms.borrow().tracked_borrow(k);` | R4 |
| a new slot that keeps the invariant | push the cell, then insert its permission at its index | W1 |
| a `usize` as a map key | `i as nat` (in spec or proof code only) | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
