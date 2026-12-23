# M081 · Three-node PPtr list: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `u32`/`u64`, `spec fn`, `&mut` parameters
with `old`/`final`; Rust structs and `Option`; and E094: `PPtr`, `PointsTo` with `pptr()`,
`is_init()`, `value()`, `PPtr::new`, `borrow`, `write`, passing a permission as `Tracked(..)` and
lending it to a call. **New here:** cells that hold a struct with a pointer field (a linked list),
building it from the back, following a link (`unwrap` the pointer, then use the next cell's
permission with it), changing a non-`Copy` cell in place with `take`/`put`, and using up a
permission handed over by value (`into_inner`, or `take` then `free`).

**The model.** A list node lives in a heap cell `PPtr<Node>`; its `next` field is a plain pointer
value, copied freely. Reading or changing a cell still needs that cell's own permission. So a list
of three nodes comes with three permissions, and the spec ties them together through the pointers
stored in the nodes:

| Spec | Meaning |
|---|---|
| `pa.value().next == Some(pb.pptr())` | the node in `pa`'s cell links to the cell that `pb` is the permission for |
| `pc.value().next is None` | `pc`'s node is the last one |
| `chain3(a, pa, pb, pc)` (the exercise) | `pa` is for `a`, all three cells hold nodes, `a -> b -> c` by those links |
| `!perm.is_init()` | the cell is empty: after `take`, or after `PPtr::empty()` |

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M081` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| precondition not satisfied at `q.borrow(..)` or `q.take(..)`, tree `pq.addr() == q.0` ✘ | the permission passed is not known to be for that pointer | read the pointer out of the node before it, and have the link in a `requires` (R2) |
| precondition not satisfied at `o.unwrap()` (pointing into `std_specs/option.rs`) | the `next` field is not known to be `Some` | the same link fact (R2) |
| precondition not satisfied at `q.free(..)`, tree `pq.mem_contents() is Uninit` ✘ | `free` needs an empty cell | `take` first, or `into_inner` (R4) |
| postcondition not satisfied on `final(pp).is_init()`, tree `(mut_ref_future(old(pp))).mem_contents() is Init` ✘ | the cell was left empty by a `take` | the missing `put` (R3) |
| cannot find value `b` in this scope (E0425) | a node was built before the node it points to | allocate from the back (R1) |
| the trait bound `Node: std::marker::Copy` is not satisfied (E0277), at `write` | `write` is only for `Copy` values | `take`, change the local, `put` (R3) |
| cannot borrow `pq` as mutable, as it is not declared as mutable (E0596) | `take` on a by-value tracked parameter | `let tracked mut pq = pq;` first, or `into_inner` (R4) |
| E0382, "use of moved value: `pb`" or "borrow of moved value: `pb`" | a permission was used after `into_inner`/`free` gave it away (`borrow of` when the later use lends it, `use of` when it hands it over) | nothing more can be done with that cell |
| mismatched types, expected `Node`, found `&Node` (E0308), at the return | the node was borrowed, which only lends it; `*nb` is E0507 (cannot move out of a shared reference), since `Node` is neither `Copy` nor `Clone` | move it out of the cell with `into_inner`, or `take` (R4) |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |
| note: recommendation not met (at `value()`) | `value()` is used where `is_init()` is not known. Information beside a real error | the `put` or the `is_init()` fact |
| `(errors above the tail; ./check -v shows everything)`, then lines `error: … --> file:line:column` | plain `./check verus M081` prints the last 25 lines of a failing run; an error that starts above them is listed here by its message and location, so its source lines and ✔/✘ tree can be missing. It hides trigger notes and says how many | read the listed errors first, or rerun as `./check -v verus M081`, which prints the whole output |
| note: automatically chose triggers for this expression … low confidence | information about a `forall`, not an error; only the `verification results:: N verified, M errors` line counts | nothing |

The trees print the permission's spec functions unfolded (as in E094):

| The tree shows | It means |
|---|---|
| `PPtr(pq.addr(), PhantomData) == q`, `pq.addr() == q.0` | `pq.pptr() == q` |
| `pq.mem_contents() is Init` / `is Uninit` | `pq.is_init()` / the cell is empty |
| `pq.mem_contents().0.behind` | `pq.value().behind` |
| `mut_ref_current(old(pp))`, `mut_ref_future(old(pp))` | `old(pp)` and `final(pp)` of a `&mut` permission |
| `r.2.mem_contents()` | `r.2@.mem_contents()`: the tree drops the `@` |

---

## Part 1 · `build3`

Statement: allocate three nodes holding `x`, `y`, `z` in that list order, linked `a -> b -> c`, and
return `a`'s pointer with the three permissions, so that `chain3` holds for them.

The guide's own list, used as the placeholder in every entry below: a train of cars,
`struct Car { load: u32, behind: Option<PPtr<Car>> }`. `behind` is the pointer to the car coupled
behind (`None` for the last car). `Car` plays the exercise's `Node`, `load` its `val`, `behind` its
`next`.

**R1 · `let (p, Tracked(pp)) = PPtr::new(Car { load: 4, behind: Some(q) });`** changes the
**context**. The new cell holds that whole struct, so `pp.value().behind == Some(q)` and
`pp.value().load == 4` are known, with `q == pq.pptr()` from `q`'s own allocation. A car can hold
only the pointer of a car that already exists, so a train is built from the back: the rear car
first, then the car in front of it. Several permissions are returned as one tuple and read in
`ensures` as `r.1@`, `r.2@`. Placeholders: the rear car `q`/`pq`, the front car `p`/`pp`.

| Experiment | Verifier |
|---|---|
| probe `assert(pp.value().behind == Some(pq.pptr()));` | ✓ known |
| probe `assert(pp.value().load == 4);` | ✓ known |
| probe `assert(pq.value().behind == Some(p));` | ✗ unknown |

The third probe fails because it is false, not because a fact is missing: `q` was allocated with
`behind: None` before `p` existed, so the verifier knows `pq.value().behind is None` and the probe
contradicts it (the tree marks `!(pq.mem_contents().0.behind is None)` ✘), and allocating `p` writes
nothing into `q`'s cell. Links go one way: only the front car holds a pointer. Building the front car
first does not compile: its `Some(q)` names a pointer that does not exist yet (E0425).

## Part 2 · `sum3`

Statement: given only `a`'s pointer and shared permissions for the three cells, with `chain3` and a
bound on the total, return the sum of the three values.

**R2 · following a link** adds two **goals**: `let q = p.borrow(Tracked(pp)).behind.unwrap();`
needs the field to be `Some` (unwrap's `requires`), and `q.borrow(Tracked(pq))` needs
`pq.pptr() == q`. The pointer read out of a car is an exec value, equal to whatever the car's
`behind` holds. One fact proves both goals: the link `pp.value().behind == Some(pq.pptr())`, which a
`requires` (or an earlier `ensures`) must say. A pointer from anywhere else does not fit `pq`.
Placeholders: the front car `p`/`pp`, the rear car's permission `pq`, both shared.

| Experiment | Verifier |
|---|---|
| off R2 `pp.value().behind == Some(pq.pptr()),` | ✗ precondition `let q = p.borrow(Tracked(pp)).behind.unwrap();` · ✗ precondition `q.borrow(Tracked(pq)).load` |
| probe `assert(q == pq.pptr());` | ✓ known |
| probe `let bad = p.borrow(Tracked(pq));` | ✗ precondition `let bad = p.borrow(Tracked(pq));` · ✘ `pq.addr() == p.0` |

The first failure points into `std_specs/option.rs` as well (unwrap's `requires`); the second is
borrow's `pq.pptr() == q`. In the exercise the link facts sit inside `chain3`, and the verifier
opens it by itself.

## Part 3 · `unlink_middle`

Statement: given the list `a -> b -> c` with a `&mut` permission for `a`, `b`'s permission by value
and a shared one for `c`, make `a`'s node link to `c`, keep `a`'s value, free `b`'s cell and return
`b`'s node itself (`r == pb.value()`).

**R3 · `let mut k = p.take(Tracked(pp));` … `p.put(Tracked(pp), k);`** with a `&mut` permission
changes the **context** twice. `take` needs `pp.pptr() == p` and `pp.is_init()`; it moves the `Car`
out into a local and leaves the cell empty (`!pp.is_init()`). Change the local freely. `put` needs
`pp.pptr() == p` and an empty cell, and fills it: afterwards `pp.value() == k`. E094's `write` is not
available here: it needs a `Copy` type, and `Car` is not one. Without the `put`, the cell is still
empty at the return. Placeholders: the car `p` with `pp: &mut PointsTo<Car>`, the local `k`.

| Experiment | Verifier |
|---|---|
| probe `assert(!pp.is_init());` | ✓ known |
| off R3 `k.behind = None;` | ✗ postcondition `final(pp).value().behind is None,` · ✘ `(mut_ref_future(old(pp))).mem_contents().0.behind is None` |
| off R3 `p.put(Tracked(pp), k);` | ✗ postcondition `final(pp).is_init(),` · ✗ postcondition `final(pp).value().load == old(pp).value().load,` · ✘ `(mut_ref_future(old(pp))).mem_contents() is Init` |

Without the `put` the `load` clause fails too: an empty cell's `value()` is unknown (Verus adds
"recommendation not met" notes there). `p.borrow_mut(Tracked(pp)).behind = None;` is a one-line
alternative: `borrow_mut` hands out a `&mut Car` into the cell, and the permission's final value is
the car after the write.

**R4 · a by-value permission `Tracked(pq): Tracked<PointsTo<Car>>`** is the caller handing the
cell over, so this function may free it. Freeing adds a **goal** about the cell: `q.free(Tracked(pq))`
needs an **empty** cell, so take the value out first; `take` needs a mutable binding,
`let tracked mut pq = pq;`. `q.into_inner(Tracked(pq))` does both in one call: it needs a **full**
cell (`pq.is_init()`), moves the value out (so it works for a struct that is not `Copy`), and frees
the cell. Either way `pq` is used up; a later use is E0382 ("borrow of moved value" if it lends `pq`,
"use of moved value" if it hands `pq` over). Placeholders: the car `q` with its permission `pq`.

| Experiment | Verifier |
|---|---|
| off R4 `q.take(Tracked(&mut pq));` | ✗ precondition `q.free(Tracked(pq));` · ✘ `pq.mem_contents() is Uninit` |
| off R4 `pq.is_init(),` | ✗ precondition `let k = q.into_inner(Tracked(pq));` · ✘ `pq.mem_contents() is Init` |

Leaks are not modeled: Verus lets a permission be dropped unused, and nothing in a spec can say that
a cell was freed. So the exercise cannot check the free: a body that borrows `b`'s node and builds a
copy of it field by field also verifies, and leaks `b`'s cell. Free it anyway, since the list no
longer reaches it. Returning `b`'s whole node is what makes `into_inner` the direct route: a borrow
only lends the node.

### Worked combination

**W1 · R2 + R3:** empty the car behind `p`. Follow `p`'s link to the rear car's pointer (R2), then
take, change and put that car through its `&mut` permission (R3). The front car is only read, and
no link changes.

| Experiment | Verifier |
|---|---|
| off W1 `k.load = 0;` | ✗ postcondition `final(pq).value().load == 0,` · ✘ `(mut_ref_future(old(pq))).mem_contents().0.load == 0` |
| off W1 `q.put(Tracked(pq), k);` | ✗ postcondition `final(pq).is_init(),` · ✗ postcondition `final(pq).value().load == 0,` · ✘ `(mut_ref_future(old(pq))).mem_contents() is Init` |

The exercise's `unlink_middle` takes and puts the **first** node, and between the two it follows the
link to `b` and uses up `b`'s permission (R4).

## Traps

- **Build from the back** (R1). `a`'s node holds `b`'s pointer, so `b` must be allocated before `a`,
  and `c` before `b`.
- **A pointer is not a permission** (R2). `pb` fits only the pointer that `a`'s `next` holds; the
  `requires` (`chain3`) is what says so. Borrowing some other pointer with `pb` fails with
  "precondition not satisfied".
- **`write` needs `Copy`** (R3). On a `Node` it is E0277; use `take`, change the local, `put`.
- **`take` leaves the cell empty.** Forgetting the `put` fails `final(pa).is_init()` at the return.
- **`free` needs an empty cell** (R4). Use `into_inner`, which needs a full one, or `take` first.
- **A borrow cannot hand over a node** (R4). Returning `b.borrow(..)`'s result is E0308 (`&Node`, not
  `Node`); `into_inner` moves the node out of the cell.
- **`take` on a by-value tracked parameter** needs `let tracked mut pb = pb;` first (E0596 without
  it). `Tracked(mut pb)` in the parameter list is rejected ("ill-formed unwrap_parameter header"),
  which is why the frozen signature binds `Tracked(pb)`.
- **Storing a pointer needs no permission.** `unlink_middle` makes `a` link to `c` without touching
  `pc`; `pc` is there only so the `ensures` can name `c`'s pointer.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

`Car`/`load`/`behind` are the guide's names; in the exercise, `Node`/`val`/`next`.

| Need | Write | Entry |
|---|---|---|
| allocate a node that links to `q` | `let (p, Tracked(pp)) = PPtr::new(Car { load: 4, behind: Some(q) });` | R1 |
| return a pointer with several permissions | `(p, Tracked(pp), Tracked(pq))`, read as `r.0`, `r.1@`, `r.2@` | R1 |
| follow a link | `let q = p.borrow(Tracked(pp)).behind.unwrap();` (needs the link fact) | R2 |
| the link fact | `pp.value().behind == Some(pq.pptr())` | R2 |
| change a non-`Copy` cell in place | `let mut k = p.take(Tracked(pp)); k.behind = …; p.put(Tracked(pp), k);` | R3 |
| the same in one line | `p.borrow_mut(Tracked(pp)).behind = …;` | R3 |
| take a node out and free its cell | `let k = q.into_inner(Tracked(pq));` (needs `pq.is_init()`) | R4 |
| free a cell by hand | `let tracked mut pq = pq; q.take(Tracked(&mut pq)); q.free(Tracked(pq));` | R4 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
