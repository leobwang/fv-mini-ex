# E099 · Hand back a thread's promise: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `u32`/`u64`, `match`. E072 (*Heap cell
with a permission*): `PPtr`, `PointsTo`, `Tracked`, `read`/`write`/`into_inner`. E074 (*Join a
spawned thread*): `spawn` with a closure that has an `ensures`, `h.predicate`, `join`. **New here:**
moving a permission into a thread, and getting it back through the thread's result.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E099` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied, on `forall … h.predicate(t) ==> …` | the closure given to `spawn` does not promise that much about its result | look at the `✘` parts in the tree, and add those clauses to the closure's `ensures` (R2) |
| unable to prove post-condition of closure | the closure's body does not prove the closure's own `ensures` | fix the body: often the write is missing (R2) |
| precondition not satisfied, on `p.read`, `p.write` or `p.into_inner` | the permission is not known to cover `p`, or the cell is not known to hold a value | the missing `pptr()` or `is_init()` fact: from `requires` (R1), or from the thread's promise (W1) |
| Verus does not currently support closures capturing a mutable reference … | the closure body has `&mut perm`, where `perm` belongs to the function around it | rebind first: `let tracked mut mine = perm;` (R1) |
| error[E0382]: borrow of moved value: `perm` | the permission was used after a thread took it | wait for the thread, and use the permission it hands back (R1, W1) |
| error[E0597]: `p` does not live long enough | the closure borrows `p`, but the thread may outlive the function | write `move \|\|` |

In the ✔/✘ tree, `t.addr()` belongs to `t@.pptr()`, `t.mem_contents() is Init` is `t@.is_init()`,
`t.mem_contents().0` is `t@.value()`, and `old(perm)` is `perm` as it was passed in.

---

## Part 1 · `double_in_thread`

Statement: the caller gives up `perm`, the permission for the cell at `p`, whose number is at most
`u32::MAX`. Return the `JoinHandle` `h` of a thread that doubles this number in place. Every result
`t` the thread can return (`h.predicate(t)`) is a permission for the same cell, which holds
`2 * perm.value()`.

The given function `double_via_thread` shows why the promise matters. It gave its only permission to
the thread, so after `join` it can read the cell only with the permission `t`, and it knows about `t`
only what `double_in_thread` promises.

### Giving a permission to a thread

**R1 · a `move` closure that uses `perm`** changes the **context** on both sides. The thread now
owns the permission, so it may touch the cell, and what the function knew about `perm` (its
`requires`) is known in the closure body. The caller has lost `perm`: using it after the `spawn` is a
Rust error. So two threads can never both write the cell, which is how Verus rules out a data race.
To write, the thread needs a `&mut` permission, and a closure cannot take `&mut` of a captured
variable, so rebind it first: `let tracked mut mine = perm;`. Placeholders: `p: PPtr<u32>` and its
permission `perm`, which arrives by value.

| Experiment | Verifier |
|---|---|
| off R1 `perm.pptr() == p,` | ✗ precondition `p.write(Tracked(&mut mine), 7);` · ✗ precondition `p.read(Tracked(&mine))` |
| probe `p.write(Tracked(&mut perm), 7);` | ✗ unknown |
| probe `let early = p.read(Tracked(&perm));` | ✗ unknown |

The two probes fail before any verification. The first gives "Verus does not currently support
closures capturing a mutable reference", and the second gives E0382, "borrow of moved value:
`perm`".

### Promising something about the permission that comes back

**R2 · `-> (t: Tracked<PointsTo<T>>) ensures …` on the closure** changes the **context** of whoever
joins the thread: `h.predicate(t)` implies these clauses about `t@`, the permission inside `t`, and
nothing else. Say which cell it covers (`pptr`), that the cell holds a value (`is_init`), and which
value. The clauses are also **goals** for the closure's body. In them, `perm` still means the
permission as it was passed in, so `perm.value()` is the number before the thread ran.
Placeholders: `p` and `perm` as in R1; the thread writes `7`.

| Experiment | Verifier |
|---|---|
| off R2 `t@.pptr() == p,` | ✗ postcondition `h.predicate(t) ==> t@.pptr() == p && t@.is_init() && t@.value() == 7,` · ✘ `t.addr() == old(p).0` |
| off R2 `t@.is_init(),` | ✗ postcondition `h.predicate(t) ==> t@.pptr() == p && t@.is_init() && t@.value() == 7,` · ✘ `t.mem_contents() is Init` |
| off R2 `t@.value() == 7,` | ✗ postcondition `h.predicate(t) ==> t@.pptr() == p && t@.is_init() && t@.value() == 7,` · ✘ `t.mem_contents().0 == 7` |
| probe `assert(mine.is_init());` | ✗ unknown |
| probe `assert(mine.value() == 7);` | ✓ known |
| probe `assert(perm.value() == 7);` | ✗ unknown |

A missing clause is an error of the function around the closure. A missing write is an error of the
closure itself: comment out `p.write(Tracked(&mut mine), 7);` and Verus reports "unable to prove
post-condition of closure" on the `is_init` and `value` clauses. The first probe stands before the
write and shows why: `requires` does not say that the cell holds a value. The last probe fails
because the write changed `mine`, not the old `perm`.

### Worked combinations

**W1 · R1 + R2 and the join:** a thread caps the number in a cell at 100 and hands the permission
back. In the `Ok` arm, `let Tracked(back) = t;` takes the permission out of `t`. Then `into_inner`
(free the cell and return its value) needs the first two clauses of the promise, and the function's
`ensures` need the other two. In the `Err` arm the permission is lost, and `0` is a correct answer.

| Experiment | Verifier |
|---|---|
| off W1 `t@.pptr() == p,` | ✗ precondition `p.into_inner(Tracked(back))` · ✘ `back.addr() == p.0` |
| off W1 `t@.is_init(),` | ✗ precondition `p.into_inner(Tracked(back))` · ✘ `back.mem_contents() is Init` |
| off W1 `t@.value() <= 100,` | ✗ postcondition `r <= 100,` |
| off W1 `t@.value() <= perm.value(),` | ✗ postcondition `r <= x,` · ✘ `r <= old(x)` |
| probe `assert(back.value() <= x);` | ✓ known |
| probe `assert(back.value() == x);` | ✗ unknown |

The exercise is the thread half of W1, with a new value computed from the old one.

## Traps

- **All three clauses are needed** (R2). A promise about the value alone leaves the caller with a
  permission for an unknown cell.
- **Write with `mine`, not `perm`** (R1): `Tracked(&mut perm)` in the closure is rejected.
- **`x + x` needs no extra bound.** It is at most `2 * u32::MAX`, which fits in `u64`. The bound on `perm.value()`
  is in the function's `requires`, and the closure knows it. (Loops are different: there, a
  `requires` must be restated in the invariant.)
- **`join` can return `Err`**, and then nothing is known. That is why the given function returns an
  `Option`. `double_in_thread` does not join, so it does not need one.
- **The checker does not see which thread does the write.** Doubling the cell before the `spawn` and
  only passing the permission through the thread also verifies. The exercise asks you to do it in
  the thread.
- **Import named items only:** `use vstd::thread::{spawn, JoinHandle};`. A glob
  (`vstd::thread::*`) would let a local fake `spawn` with a stronger spec shadow the real one.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| give a permission to a thread | use `perm` in a `move \|\|` closure | R1 |
| change the cell in the thread | `let tracked mut mine = perm;`, then `p.write(Tracked(&mut mine), v)` | R1 |
| read the cell in the thread | `p.read(Tracked(&mine))` | R1 |
| hand the permission back | `move \|\| -> (t: Tracked<PointsTo<T>>) ensures … { …; Tracked(mine) }` | R2 |
| promise the same cell, with a value | `t@.pptr() == p, t@.is_init(), t@.value() == …` | R2 |
| the number before the thread ran | `perm.value()` | R2 |
| use the permission after the join | `Ok(t) => { let Tracked(back) = t; … }` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
