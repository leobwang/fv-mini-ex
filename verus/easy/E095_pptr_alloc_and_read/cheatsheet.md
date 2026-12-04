# E095 · Allocate, write and read through a PPtr: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `u64`, `spec fn`, `&mut` parameters with
`old`/`final` in `ensures`, tuple results `r.0`, `r.1`. **New here:** heap cells through
`vstd::simple_pptr`: the pointer `PPtr<u64>`, its permission `PointsTo<u64>` and the permission's
spec view (`pptr()`, `is_init()`, `value()`); `PPtr::new`, `borrow`, `write`; passing a permission
as `Tracked(..)`, shared or `&mut`.

**The model.** A `PPtr<u64>` `p` is only an address: it can be copied freely and says nothing about
the memory. The right to read or write the cell is a separate **permission** `perm: PointsTo<u64>`,
a ghost value (it exists only for the verifier and is erased from the compiled code) that cannot be
copied. Exec code carries it wrapped as `Tracked(perm)`; spec code reads it with:

| Spec | Meaning |
|---|---|
| `perm.pptr()` | the pointer this permission is for |
| `perm.is_init()` | the cell holds a value |
| `perm.value()` | that value (meaningful only when `is_init()`) |
| `t@` for `t: Tracked<PointsTo<u64>>` | the permission inside the `Tracked` |

Every operation on `p` takes the permission as an extra argument and requires `perm.pptr() == p`.
So a function that receives only `p` cannot touch the cell, and one that receives the permission
knows exactly what the cell holds.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E095` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| precondition not satisfied, pointing at `p.borrow(..)`, `p.write(..)` or `p.free(..)` (and into `simple_pptr.rs`) | the permission passed is not known to be for `p`, or (borrow) not known to be initialized, or (free) not known to be empty | a `requires`, or an `ensures` of the function that last changed the permission (R1, R5) |
| postcondition not satisfied on a clause about `final(perm)` or `r.1@` | the permission's state at the return does not give that clause | the missing `write` (R2), or the call that changes the cell (R5) |
| postcondition not satisfied on `final(pq).pptr() == q`, together with a failed precondition at `write` | the `requires old(pq).pptr() == q` is missing, so nothing ties the permission to `q` | add it (R2) |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |
| note: recommendation not met (at `value()`) | `value()` is used where `is_init()` is not known. Information beside a real error | the `is_init()` fact (R1, R3) |

The trees print the permission's spec functions unfolded:

| The tree shows | It means |
|---|---|
| `PPtr(perm.addr(), PhantomData) == p` | `perm.pptr() == p` |
| `perm.mem_contents() is Init` / `is Uninit` | `perm.is_init()` / the cell is empty |
| `perm.mem_contents().0` | `perm.value()` |
| `mut_ref_current(old(pq))`, `mut_ref_future(old(pq))` | `old(pq)` and `final(pq)` of a `&mut` permission |
| `r.1.mem_contents()` | `r.1@.mem_contents()`: the tree drops the `@` |

---

## Part 1 · `read`

Statement: given the pointer `p` and a shared permission `perm` for it whose cell holds a value,
return that value.

**R1 · `*q.borrow(Tracked(pq))`** with a shared permission `pq: &PointsTo<u64>` adds two **goals**,
then changes the **context**. The goals are `pq.pptr() == q` (the permission is for this pointer)
and `pq.is_init()` (the cell holds a value). Afterwards the value read is `pq.value()`. `borrow`
returns a reference `&u64`, hence the `*`. A parameter `Tracked(pq): Tracked<&PointsTo<u64>>` lends
a permission to a function without giving it away: the caller passes `Tracked(&perm)`.
Placeholders: `q: PPtr<u64>`, `pq: &PointsTo<u64>`.

| Experiment | Verifier |
|---|---|
| off R1 `pq.pptr() == q,` | ✗ precondition `*q.borrow(Tracked(pq)) == 0` · ✘ `pq.addr() == q.0` |
| off R1 `pq.is_init(),` | ✗ precondition `*q.borrow(Tracked(pq)) == 0` · ✘ `pq.mem_contents() is Init` |

For a `Copy` type such as `u64`, `q.read(Tracked(pq))` does the same as `*q.borrow(Tracked(pq))`,
with the same two goals.

## Part 2 · `incr`

Statement: given `p` and a mutable permission `perm` for it whose cell holds a value below
`u64::MAX`, add 1 to the value in place. At the return the permission is still for `p` and the cell
still holds a value.

**R2 · `q.write(Tracked(pq), v);`** with a parameter `Tracked(pq): Tracked<&mut PointsTo<u64>>`. As
for any `&mut` parameter, `old(pq)` is the permission at the start and `final(pq)` at the return.
`write` adds the **goal** `pq.pptr() == q`, then changes the **context**: `pq.pptr()` is unchanged,
`pq.is_init()` holds, and `pq.value() == v`. The old value is forgotten. `write` needs no
`is_init()`: it also fills an empty cell. Placeholders: `q: PPtr<u64>`, `pq: &mut PointsTo<u64>`.

| Experiment | Verifier |
|---|---|
| off R2 `old(pq).pptr() == q,` | ✗ precondition `q.write(Tracked(pq), 0);` · ✗ postcondition `final(pq).pptr() == q,` · ✘ `(mut_ref_future(old(pq))).addr() == old(q).0` |
| off R2 `q.write(Tracked(pq), 0);` | ✗ postcondition `final(pq).is_init(),` · ✗ postcondition `final(pq).value() == 0,` · ✘ `(mut_ref_future(old(pq))).mem_contents() is Init` · ✘ `(mut_ref_future(old(pq))).mem_contents().0 == 0` |

Without the write, `final(pq) == old(pq)`, so `final(pq).pptr() == q` still holds: only the two
clauses about the contents fail.

**R3 · reading through a `&mut` permission** changes the **goal**. Inside a function with
`Tracked(pq): Tracked<&mut PointsTo<u64>>`, `q.borrow(Tracked(pq))`, or a call `f(q, Tracked(pq))` of
a function that takes `Tracked<&PointsTo<u64>>`, reads through the mutable permission: Rust lends it
as a shared one for that call, and `pq` can be used again afterwards (by a write, say). The goals
are R1's, about the current `pq`. So a read needs `old(pq).is_init()` in the `requires`, while a
write (R2) does not. Placeholders: as R2.

| Experiment | Verifier |
|---|---|
| off R3 `old(pq).is_init(),` | ✗ precondition `if *q.borrow(Tracked(pq)) % 2 == 1 {` · ✗ postcondition `final(pq).is_init(),` · ✘ `(mut_ref_future(old(pq))).mem_contents() is Init` |

The postcondition fails too: on the path that skips the write, nothing says the cell holds a value.

## Part 3 · `alloc_inc`

Statement: allocate a new cell and return its pointer `r.0` with the permission `r.1` for it, the
cell holding `x + 1` (`x < u64::MAX`, so `x + 1` fits).

**R4 · `let (p, Tracked(perm)) = PPtr::new(v);`** changes the **context**. It allocates a cell
holding `v` and returns the pointer `p` with the permission for it. Afterwards
`perm.pptr() == p`, `perm.is_init()` and `perm.value() == v` are known. Returning
`(p, Tracked(perm))` hands both to the caller, whose `ensures` read them as `r.0` and `r.1@`. Write
`Tracked(mut perm)` in the pattern when the permission will be lent as `&mut` (R5) or written.
Placeholders: the value `7`.

| Experiment | Verifier |
|---|---|
| probe `assert(perm.pptr() == p);` | ✓ known |
| probe `assert(perm.value() == 7);` | ✓ known |

A `PointsTo` cannot be built from nothing: only an allocation (`PPtr::new`, or `PPtr::empty()`
for an empty cell) returns one. So the spec of `alloc_inc` forces a real allocation.

**R5 · `f(p, Tracked(&mut perm))`** lends a local permission to a function that takes
`Tracked<&mut PointsTo<u64>>`, and changes the **context**. `f`'s `requires` about `old(..)` are
goals at the call. Afterwards the caller knows about `perm` only what `f`'s `ensures` say about
`final(..)`: even that it is still the permission for `p` and that the cell still holds a value.
Placeholders: `r5_set_one`, which writes 1.

| Experiment | Verifier |
|---|---|
| off R5 `final(pq).pptr() == q,` | ✗ precondition `let r = *p.borrow(Tracked(&perm));` · ✘ `perm.addr() == p.0` |
| off R5 `final(pq).value() == 1,` | ✗ postcondition `r == 1,` |
| probe `p.free(Tracked(perm));` | ✗ precondition `p.free(Tracked(perm));` · ✘ `perm.mem_contents() is Uninit` |

Both failures are in the caller `r5_use`: `r5_set_one` itself still verifies. The probe is the
free trap below.

### Worked combination

**W1 · R4 + R5 + R4:** allocate a cell holding 3, lend its permission to `r3_clear_odd`, then
return the pointer with the permission wrapped again. The caller's `ensures` come from
`r3_clear_odd`'s `ensures`.

| Experiment | Verifier |
|---|---|
| off W1 `r3_clear_odd(p, Tracked(&mut perm));` | ✗ postcondition `r.1@.value() % 2 == 0,` · ✘ `r.1.mem_contents().0 % 2 == 0` |

The exercise's `alloc_inc` has W1's shape, with `incr` as the function the permission is lent to.

## Traps

- **The pointer is not the permission.** Every `borrow`/`write` needs the permission for that very
  pointer, `perm.pptr() == p`. After lending a permission (R5), that fact survives only if the
  callee's `ensures` state it: that is why `incr` ensures `final(perm).pptr() == p`.
- **`borrow` needs `is_init()`, `write` does not** (R1, R3). A function that reads first must
  require `old(perm).is_init()`.
- **`free` needs an empty cell.** `p.free(Tracked(perm))` on a cell that holds a value fails with
  "precondition not satisfied" (the R5 probe). Empty it first with `let v = p.take(Tracked(&mut
  perm));`, or use `p.into_inner(Tracked(perm))`, which returns the value and frees. The exercise
  never frees: leaks are not modeled.
- **A permission cannot be copied.** Passing `Tracked(perm)` by value gives it away (a later use is
  E0382, "borrow of moved value"). Lend it with `Tracked(&perm)` (shared) or `Tracked(&mut perm)`.
- **`r.1@`, not `r.1`, in `ensures`**: the `@` unwraps the `Tracked`. The trees print it without
  the `@`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| import the pointer types | `use vstd::simple_pptr::{PPtr, PointsTo};` | |
| read a cell through a shared permission | `*q.borrow(Tracked(pq))` (needs `pq.pptr() == q`, `pq.is_init()`) | R1 |
| take a permission as a shared parameter | `Tracked(pq): Tracked<&PointsTo<u64>>` | R1 |
| write a cell | `q.write(Tracked(pq), v);` (needs `pq.pptr() == q`) | R2 |
| take a permission as a `&mut` parameter | `Tracked(pq): Tracked<&mut PointsTo<u64>>`, with `old(pq)`/`final(pq)` | R2 |
| read through a `&mut` permission | `q.borrow(Tracked(pq))` or `f(q, Tracked(pq))` (needs `old(pq).is_init()`) | R3 |
| allocate a cell holding `v` | `let (p, Tracked(mut perm)) = PPtr::new(v);` | R4 |
| return a pointer with its permission | `(p, Tracked(perm))`, read in `ensures` as `r.0`, `r.1@` | R4 |
| lend a local permission to a function | `f(p, Tracked(&mut perm));` (then only `f`'s `ensures` are known) | R5 |
| free a cell | `let v = p.take(Tracked(&mut perm)); p.free(Tracked(perm));` | Traps |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
