# M088 · Lazy initialization with an uninit permission: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `&mut` parameters with `old`/`final`,
structs, `u32`/`u64`, `spec fn`, `Option` with `is Some`/`->0`. From E098: a `PCell` and its
`PointsTo` permission, passed as `Tracked(p)`, with `p.id() == c.id()` linking them. From M087:
`.borrow_mut()` on a `Tracked` field, and an exec field kept in step with tracked state by a
`wf`-style predicate. **New here:** the maybe-uninit cell (`PCell::empty`, `put`, `read`, `take`,
`is_init`/`is_uninit`); an exec flag that mirrors the permission's state, so that exec code can
branch on it; and writing that `wf` yourself. **Recap (R5):** M087's `.borrow_mut()` on a
`Tracked` field, now handed to a cell call as its permission argument, and its shared twin
`.borrow()` for `read`.

**Terms.** `vstd::cell::pcell_maybe_uninit::PCell<V>` is a cell that is either **uninitialized**
(empty: no value in it yet) or **initialized** (full). Its contents are reached only through its
**permission**, a tracked (proof-only) `PointsTo<V>`. On the spec side, `p.id() == c.id()` (two
`CellId`s) says `p` is the permission for `c`; `p.is_uninit()` says `c` is empty; `p.is_init()`
says `c` is full, and then `p.value()` is the value (a `V`, not a reference, unlike E098's
`pcell`). All of these are spec fns: exec code cannot call them. A **lazy** cell (Rust's
`OnceCell`) starts empty and is filled on first use; this one can also be emptied again (`take`,
like `OnceCell::take`) and then refilled.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M088` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| precondition not satisfied at a `put`, `read` or `take`, ✘ on `….id() == ….id()` | the permission is not known to be for this cell | the invariant must tie the permission to the cell (R1) |
| precondition not satisfied at a `put`, ✘ on `mem_contents() == Uninit` | the cell is not known to be empty: put fills an empty cell only | branch on the flag (R1); put in the empty branch only (R3) |
| precondition not satisfied at a `read` or `take`, ✘ on `mem_contents() is Init` | the cell is not known to be full | branch on the flag (R1); read or take in the full branch only (R4, R6) |
| postcondition not satisfied on `final(self).wf()` | the flag and the permission disagree at the return: a put or take without the flag update, or the reverse | set or clear `inited` next to the put or take |
| postcondition not satisfied on `final(self).cell.id() == old(self).cell.id()` | the fn put a new cell into `self` (`PCell::new(v)`, `*self = Lazy::new()`) | keep `self.cell`; change its contents through the permission |
| ``cannot call function `…is_init` with mode spec`` | `if self.perm@.is_init()` in exec code: the permission is proof-only | test the exec flag `inited` (R1) |
| `cannot take mutable borrow of ghost-mode place` | `Tracked(&mut self.perm@)`: `@` gives a spec copy of the permission, which cannot be lent. A mode error: there is no `verification results` line | `Tracked(self.perm.borrow_mut())` (R5) |
| E0507 `cannot move out of self.perm which is behind a mutable reference` | `let Tracked(p) = self.perm;` in a fn with `&mut self`: that would leave `self` without its permission | lend it in place: `Tracked(self.perm.borrow_mut())` (R5) |
| E0507 `cannot move out of a shared reference` (or `of a mutable reference`) | `let Tracked(p) = &self.perm;` (or `&mut self.perm`): rustc's "consider borrowing here" help for the error above. The pattern `Tracked(p)` still moves the permission out; the further `clone` help does not apply, since a tracked value is never copied | `.borrow()` / `.borrow_mut()` (R5), not a pattern |
| E0308 `mismatched types` at `self.cell.borrow(..)` | `borrow` returns `&u64`, and the fn returns `u64` | `read` (R4), or `*self.cell.borrow(..)` |

In the trees, for a `&mut` parameter `mut_ref_current(old(l))` is `l` at the start and
`mut_ref_future(old(l))` is `final(l)`. `tmp%` is the argument of the call (the permission or the
cell), and `p.is_init()` prints as `p.mem_contents() is Init`.

---

## Part 1 · `wf`

Statement: write the invariant of a `Lazy`. Every fn requires it of `self` and must give it back,
and `new` must build it from nothing. The view is frozen, and so are all contracts, so a `wf` that
says too little makes `get_or_init` or `take` fail, and one that says too much makes `new` fail.
Read `get_or_init` and `take` first.

### An exec flag that mirrors the permission

**R1 · a flag tied to the permission by the invariant** (`empty == key@.is_uninit()` in the
guide's `ok()`) changes the **context** inside each branch on it. Exec code cannot ask the
permission whether the cell is full: `is_init()` is a spec fn. So the struct carries a `bool`, and
the invariant says it equals the permission's state. Then, under `if l.empty`, the verifier knows
`l.key@.is_uninit()`, and in the `else` branch `l.key@.is_init()`: each branch knows which cell
calls it may make. The invariant's other line, `key@.id() == cell.id()`, is what every cell call
needs first. Both lines are steps. Placeholders: `l: &Locker` (`cell`, `key`, `empty`), `ok()`.

| Experiment | Verifier |
|---|---|
| off R1 `&&& self.key@.id() == self.cell.id()` | ✗ precondition `Some(l.cell.read(Tracked(l.key.borrow())))` · ✗ precondition `l.cell.put(Tracked(l.key.borrow_mut()), x);` · ✗ precondition `Some(l.cell.take(Tracked(l.key.borrow_mut())))` · ✘ `(mut_ref_current(tmp%)).id() == tmp%.id()` |
| off R1 `&&& self.empty == self.key@.is_uninit()` | ✗ precondition `Some(l.cell.read(Tracked(l.key.borrow())))` · ✗ postcondition `r is Some <==> l.key@.is_init(),` · ✗ precondition `l.cell.put(Tracked(l.key.borrow_mut()), x);` · ✗ precondition `Some(l.cell.take(Tracked(l.key.borrow_mut())))` · ✗ postcondition `r is Some <==> old(l).key@.is_init(),` · ✘ `(mut_ref_current(tmp%)).mem_contents() == Uninit` |
| probe `assert(l.key@.is_uninit());` | ✓ known |

Each off row breaks every PCell call on a Locker in the file (in `r1_peek`, `r5_restock` and
`w2_swap`): the invariant is all those fns know about the key. The probe sits in the `if l.empty`
branch. The exercise's `wf` must state the same two facts about its own fields; its flag
`inited` means "full", not "empty".

## Part 2 · `new`

Statement: return a `Lazy` that satisfies `wf` and whose view is `None` (an empty cell).

### A new empty cell

**R2 · `let (c, Tracked(p)) = PCell::empty();`** changes the **context**: `c` is a new empty cell
and `p` its permission, with `p.id() == c.id()` and `p.is_uninit()` known. `PCell::new(x)` gives a
full cell instead (`p.is_init()`, `p.value() == x`). There is no step: without the line, `c` and
`p` do not exist. The first probe shadows `c` and `p` with a full cell. Placeholders:
`c: PCell<u32>`, `p: PointsTo<u32>` (tracked).

| Experiment | Verifier |
|---|---|
| probe `let (c, Tracked(p)) = PCell::new(7u32);` | ✗ postcondition `r.1@.is_uninit(),` · ✘ `r.1.mem_contents() is Uninit` |
| probe `assert(p.is_init());` | ✗ unknown |

`PCell::empty()` returns the pair `(PCell, Tracked<PointsTo>)`, so `let (cell, perm) =
PCell::empty();` (no pattern on the second part) gives a `perm` that goes straight into a
`Tracked` field. With nothing else to infer the type from, write `PCell::<u32>::empty()`.

## Part 3 · `get_or_init`

Statement: `self` is a `wf` Lazy, held by `&mut`. If it is full, return its value; if it is empty,
store `v` and return `v`. Either way, `self` is `wf` and full afterwards, holding the result, in the
same cell.

### Filling an empty cell

**R3 · `c.put(Tracked(p), x);`** with `p: &mut PointsTo<u32>` adds a **goal**, then changes the
**context**. The goal: `p.id() == c.id()` and `p.is_uninit()`: put fills an empty cell only.
Afterwards `p.is_init()`, `p.value() == x`, and `p.id()` is unchanged. Placeholders:
`c: &PCell<u32>`, `p` (tracked `&mut`), `x: u32`.

| Experiment | Verifier |
|---|---|
| off R3 `old(p).is_uninit(),` | ✗ precondition `c.put(Tracked(p), x);` · ✘ `(mut_ref_current(tmp%)).mem_contents() == Uninit` |
| probe `assert(p.value() == x);` | ✗ unknown |
| off R3 `c.put(Tracked(p), x);` | ✗ postcondition `final(p).is_init(),` · ✗ postcondition `final(p).value() == x,` · ✘ `(mut_ref_future(old(p))).mem_contents() is Init` |
| probe `c.put(Tracked(p), x);` | ✗ precondition `c.put(Tracked(p), x);` · ✘ `(mut_ref_current(tmp%)).mem_contents() == Uninit` |

The second probe is a second put, after the first: the cell is full by then. (`c.write(..)`
overwrites whatever is there and needs no `is_uninit()`, but it does not tell you the old value.)

### Reading a full cell

**R4 · `c.read(Tracked(p))`** with `p: &PointsTo<u32>` adds the **goal** `p.id() == c.id()` and
`p.is_init()`, then changes the **context**: the value returned is `p.value()`. The cell stays
full. `c.borrow(Tracked(p))` has the same goal but returns `&u32`. Placeholders: `c`, `p`
(tracked `&`).

| Experiment | Verifier |
|---|---|
| off R4 `p.is_init(),` | ✗ precondition `c.read(Tracked(p))` · ✘ `p.mem_contents() is Init` |

### Lending a permission that sits in a field

**R5 · `Tracked(l.key.borrow_mut())`** as the permission argument of a cell call changes the
**context**: it lends the permission inside the `Tracked` field of `l` (here behind `&mut`) to that
call, and afterwards `l.key@` is the changed permission. `Tracked(l.key.borrow())` lends it shared,
for `read`. The permission is lent, not moved: it stays in the field. (`Tracked(&mut l.key)` also
verifies: a `&mut Tracked<T>` converts to `&mut T` by itself.) A recap of M087's R2, now as a cell
call's argument. There is no step: without the lend there is no put. The first three probes are
the other ways a learner reaches for the permission; each sits before the put and is rejected
before verification (no `verification results` line). Placeholders: `l: &mut Locker`, `x: u32`.

| Experiment | Verifier |
|---|---|
| probe `let Tracked(k) = l.key;` | ✗ unknown: rustc E0507, cannot move out of l.key which is behind a mutable reference. Its help line, "consider borrowing here", suggests the next probe |
| probe `let Tracked(k) = &l.key;` | ✗ unknown: rustc E0507, cannot move out of a shared reference. A `Tracked(k)` pattern always moves; the further `clone` help does not apply |
| probe `l.cell.put(Tracked(&mut l.key@), x);` | ✗ unknown: cannot take mutable borrow of ghost-mode place. `@` is a spec copy of the permission, which cannot be lent |
| probe `assert(l.key@.is_init());` | ✓ known |

The last probe sits after the put: the field now holds the changed permission.

### Worked combination

**W1 · R2 + R3:** build a full Locker. Make an empty cell (R2) and put the parcel in (R3), lending
the local permission as `Tracked(&mut key)`. Then wrap it back as `key: Tracked(key)` in the
struct literal, with `empty: false`.

| Experiment | Verifier |
|---|---|
| off W1 `cell.put(Tracked(&mut key), x);` | ✗ postcondition `l.key@.value() == x,` · ✗ postcondition `l.ok(),` · ✘ `l.ok()` |

The exercise branches on its flag (R1): the full branch reads (R5 → R4), the empty branch puts
(R5 → R3) and sets the flag.

## Part 4 · `take`

Statement: `self` is a `wf` Lazy, held by `&mut`. Return its view (`Some(value)` or `None`) and
leave it `wf` and empty, in the same cell.

### Emptying a full cell

**R6 · `let v = c.take(Tracked(p));`** with `p: &mut PointsTo<u32>` adds the **goal**
`p.id() == c.id()` and `p.is_init()`, then changes the **context**: `v == old(p).value()` and
`p.is_uninit()`. The cell is empty again, ready for another put. `read` leaves the cell full;
`take` empties it. Placeholders: `c`, `p` (tracked `&mut`), `v: u32`.

| Experiment | Verifier |
|---|---|
| off R6 `old(p).is_init(),` | ✗ precondition `let v = c.take(Tracked(p));` · ✘ `(mut_ref_current(tmp%)).mem_contents() is Init` |
| probe `let w = c.take(Tracked(p));` | ✗ precondition `let w = c.take(Tracked(p));` · ✘ `(mut_ref_current(tmp%)).mem_contents() is Init` |

The probe takes a second time: the first take left the cell empty.

### Worked combination

**W2 · R1 + R5 + R6 + R3:** swap the parcel in a Locker. Branch on the flag (R1): if full, take the
old parcel out through the field (R5, R6). Then put the new one in (R3) and set the flag.

| Experiment | Verifier |
|---|---|
| off W2 `l.empty = false;` | ✗ postcondition `final(l).ok(),` · ✘ `(mut_ref_future(old(l))).ok()` |

The exercise branches on its flag (R1): the full branch takes (R5 → R6) and clears the flag, the
empty branch returns `None`.

## Traps

- **Exec code cannot look at the permission.** `if self.perm@.is_init()` is a mode error
  ("cannot call function … with mode spec"). That is why `Lazy` has `inited`, and why `wf` must say
  what it means (R1).
- **`wf` is yours, and it must say both things.** Without the id line, every cell call fails its
  precondition; without the flag line, the branches learn nothing about the cell. The stub's
  `false` makes `get_or_init` and `take` verify vacuously (their `requires` is false): only `new`
  fails, so write `wf` first.
- **put needs an empty cell; read and take need a full one.** A `put` on the full branch, or a
  `take` without the `if`, is a precondition failure (R3, R6).
- **Behind `&mut self`, the permission cannot be moved out.** `let Tracked(p) = self.perm;` is
  E0507, and rustc's suggested `&self.perm` is E0507 again ("cannot move out of a shared
  reference"): a `Tracked(p)` pattern always moves. Lend it: `Tracked(self.perm.borrow_mut())`
  (R5). `Tracked(&mut self.perm@)` is a mode error: `@` is a spec copy.
- **Keep the flag in step.** A put without `self.inited = true` (or a take without
  `self.inited = false`) fails `final(self).wf()` at the return.
- **The cell stays the same.** Replacing it (`PCell::new(v)` stored into `self`, or
  `*self = Lazy::new()`) would drop the old permission, which Verus allows, but it fails
  `final(self).cell.id() == old(self).cell.id()`.
- **`value()` here is a `u64`, not a reference.** In this flavor of PCell, specs write
  `perm@.value()` with no `*` (E098's `pcell` returns `&V`).

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| state that the permission is for the cell | `&&& self.key@.id() == self.cell.id()` (guide's `ok()`) | R1 |
| state that the flag mirrors the permission | `&&& self.empty == self.key@.is_uninit()` (guide's `ok()`; your flag means "full") | R1 |
| branch on whether the cell is full, in exec code | `if l.empty { … } else { … }` | R1 |
| make an empty cell and its permission | `let (cell, perm) = PCell::empty();` | R2 |
| make a full cell | `let (cell, perm) = PCell::new(x);` | R2 |
| fill an empty cell | `c.put(Tracked(p), x);` (`p: &mut PointsTo`) | R3 |
| read a full cell | `c.read(Tracked(p))` (`p: &PointsTo`), or `*c.borrow(Tracked(p))` | R4 |
| lend a permission that sits in a field of `&mut self` | `Tracked(self.perm.borrow_mut())`; shared: `Tracked(self.perm.borrow())` | R5 |
| empty a full cell, getting its value | `let v = c.take(Tracked(p));` | R6 |
| wrap a local permission into a struct | `Locker { cell, key: Tracked(key), empty: false }` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
