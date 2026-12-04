# E098 · Bump a PCell through its permission: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `u64`, `spec fn`, `&mut` parameters with
`old`/`final` in `ensures`. **New here:** permissioned cells from `vstd::cell::pcell`: the cell
`PCell<u64>`, its permission `PointsTo<u64>`, the id link `perm.id() == c.id()` and the contents
`*perm.value()`; `PCell::new`, `read`, `write`; passing a permission as `Tracked(..)`, shared or
`&mut`, while the cell itself stays shared.

**The model: a shared cell, an exclusive permission.** A `PCell<u64>` `c` is a cell that code may
change through a shared reference `&c`, so many references to it can coexist. The right to read or
write it is a separate **permission** `perm: PointsTo<u64>`: a ghost value (it exists only for the
verifier and is erased from the compiled code) that cannot be copied. Exec code carries it wrapped
as `Tracked(perm)`. Whoever holds `&mut perm` is the only one who can change the cell, and knows
exactly what it holds. Spec code reads:

| Spec | Meaning |
|---|---|
| `c.id()`, `perm.id()` | the cell's identity and the identity of the cell the permission is for (type `CellId`) |
| `perm.id() == c.id()` | the permission is for `c`: the link every operation on `c` requires |
| `*perm.value()` | the value in the cell. `value()` returns `&u64`; this flavor of cell always holds a value |
| `old(perm)`, `final(perm)` | a `&mut` permission at the start and at the return |

This is `vstd::cell::pcell`. Its sibling `vstd::cell::pcell_maybe_uninit` has cells that can be
empty (`is_init()`), and a `value()` that returns the value itself; later problems use it.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E098` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| precondition not satisfied, pointing at `c.read(..)` or `c.write(..)` (and into `pcell.rs`) | the permission passed is not known to be for `c`: `c.id() == perm.id()` is missing | a `requires`, or an `ensures` of the function that last changed the permission (R1, R4) |
| postcondition not satisfied on a clause about `*final(perm).value()` | the cell's value at the return does not give that clause | the missing `write` (R2), or a read that came after a write (R3) |
| possible arithmetic underflow/overflow on arithmetic with the value read | nothing bounds the value in the cell | a bound on `*old(perm).value()` in `requires` (R3) |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |
| error[E0308]: mismatched types, expected `u64`, found `&u64` | `c.borrow(..)` returns a reference | write `*c.borrow(..)`, or use `c.read(..)`, which returns the `u64` |
| error[E0308]: mismatched types, expected `Tracked<&PointsTo<u64>>` | the permission was passed without its wrapper | `c.read(Tracked(p))`, not `c.read(p)` |
| cannot call function `vstd::cell::pcell::impl&%2::value` with mode spec | exec code used `p.value()`, which is spec only | get the value from the cell: `c.read(Tracked(p))` |

The trees print the permission's spec functions as they are written, with `&mut` wrappers:

| The tree shows | It means |
|---|---|
| `mut_ref_current(old(pc))`, `mut_ref_future(old(pc))` | `old(pc)` and `final(pc)` of a `&mut` permission |
| `(mut_ref_future(old(pc))).value()` | `*final(pc).value()`: the tree drops the `*` |
| `old(c).id()` | `c.id()`: the tree writes `old` for every parameter |

---

## Part 1 · `bump`

Statement: given a shared cell `c` and a `&mut` permission `p` for it whose value is below
`u64::MAX`, add 1 to the value in the cell. At the return the permission is still for `c`.

### Reading the cell

**R1 · `c.read(Tracked(pc))`** with a shared permission `pc: &PointsTo<u64>` adds one **goal**, then
changes the **context**. The goal is `c.id() == pc.id()`: the permission is for this cell. Afterwards
the value returned is `*pc.value()`. A parameter `Tracked(pc): Tracked<&PointsTo<u64>>` lends a
permission to a function without giving it away. Placeholders: `c: &PCell<u64>`,
`pc: &PointsTo<u64>`.

| Experiment | Verifier |
|---|---|
| off R1 `pc.id() == c.id(),` | ✗ precondition `c.read(Tracked(pc)) < 10` |

`*c.borrow(Tracked(pc))` does the same as `c.read(Tracked(pc))` with the same goal; `read` works for
`Copy` types such as `u64` and saves the `*`.

### Writing the cell

**R2 · `c.write(Tracked(pc), v);`** with a parameter `Tracked(pc): Tracked<&mut PointsTo<u64>>`
changes the cell although `c` is only a shared `&PCell<u64>`: what is mutable is the permission.
`write` adds the **goal** `c.id() == pc.id()`, then changes the **context**: `pc.id()` is unchanged
and `*pc.value() == v`. The old value is forgotten. Placeholders: `c: &PCell<u64>`,
`pc: &mut PointsTo<u64>`.

| Experiment | Verifier |
|---|---|
| off R2 `old(pc).id() == c.id(),` | ✗ precondition `c.write(Tracked(pc), 0);` · ✗ postcondition `final(pc).id() == c.id(),` · ✘ `(mut_ref_future(old(pc))).id() == old(c).id()` |
| off R2 `c.write(Tracked(pc), 0);` | ✗ postcondition `*final(pc).value() == 0,` · ✘ `(mut_ref_future(old(pc))).value() == 0` |
| probe `assert(pc.value() == 0);` | ✓ known |

Without the write, `final(pc) == old(pc)`, so the id clause still holds and only the value clause
fails. The probe has no `*`: spec code treats a `&u64` as the value it points to, so
`pc.value() == 0` and `*pc.value() == 0` say the same. Specs write the `*` (as vstd does) to make
the reference visible.

### Read, then write, through one permission

**R3 · reading through a `&mut` permission** changes the **context**. Inside a function with
`Tracked(pc): Tracked<&mut PointsTo<u64>>`, `c.read(Tracked(pc))` lends `pc` as a shared permission
for that call, and `pc` can be written afterwards. Until the first write, the value read is
`*old(pc).value()`, so read first and keep the value in an exec local. A bound on
`*old(pc).value()` in `requires` is then a bound on the local, and keeps exec arithmetic on it from
overflowing. Placeholders: `r3_double`, which doubles the value; the bound `1000`.

| Experiment | Verifier |
|---|---|
| off R3 `*old(pc).value() <= 1000,` | ✗ overflow `c.write(Tracked(pc), v * 2);` · ✘ `v * 2 < 18446744073709551616` |
| probe `c.write(Tracked(pc), 0);` | ✗ postcondition `*final(pc).value() == *old(pc).value() * 2,` · ✘ `(mut_ref_future(old(pc))).value() == (mut_ref_current(old(pc))).value() * 2` |
| probe `assert(v == *old(pc).value());` | ✓ known |

The first probe writes before the read: the read then returns 0, not the old value.

### Making a cell and lending its permission

**R4 · `let (c, Tracked(perm)) = PCell::new(v);`** changes the **context**: it makes a cell holding
`v` and its permission, and `perm.id() == c.id()` and `*perm.value() == v` are known. Write
`Tracked(mut perm)` when the permission will be lent as `&mut`. A call `f(&c, Tracked(&mut perm))`
then lends the permission to `f`: `f`'s `requires` about `old(..)` are goals at the call, and
afterwards the caller knows about `perm` only what `f`'s `ensures` say about `final(..)`, even that
it is still the permission for `c`. That is why `bump` ensures `final(p).id() == c.id()`.
Placeholders: `r4_set_one`, which writes 1; its caller `r4_use`.

| Experiment | Verifier |
|---|---|
| off R4 `final(pc).id() == c.id(),` | ✗ precondition `c.read(Tracked(&perm))` |
| off R4 `*final(pc).value() == 1,` | ✗ postcondition `r == 1,` |
| probe `assert(perm.id() == c.id());` | ✓ known |

Both failures are in the caller `r4_use`: `r4_set_one` itself still verifies.

### Worked combination

**W1 · R4 + R3 + R1:** one cell `c` with two shared references `a` and `b`. The permission is lent
to `r3_double` through `a`; a read through `b` sees the doubled value, because both reads and writes
used the same permission. A second cell `d` has its own permission `pd`. Nothing says `perm` is for
`d`, so writing `d` with it fails.

| Experiment | Verifier |
|---|---|
| off W1 `r3_double(a, Tracked(&mut perm));` | ✗ postcondition `r == 14,` |
| probe `d.write(Tracked(&mut perm), 3);` | ✗ precondition `d.write(Tracked(&mut perm), 3);` · ✗ postcondition `r == 14,` |

The probe's postcondition failure comes after the failed precondition: Verus assumes the write
happened, so the cell `perm` describes now holds 3.

The exercise is R3's shape with `+ 1`: read into a local, then write through the same permission.

## Traps

- **The cell is not the permission.** `&PCell<u64>` is shared and can be copied around; every
  `read`/`write` also needs the permission for that very cell, `perm.id() == c.id()`. After lending
  a permission (R4), that fact survives only if the callee's `ensures` state it.
- **Read before you write** (R3). After `write`, the old value is forgotten; keep it in an exec
  local first.
- **`value()` is spec only.** In exec code, get the value from the cell with `c.read(Tracked(p))`;
  `p.value()` there is "cannot call function … with mode spec".
- **`borrow` returns `&u64`, `read` returns `u64`.** `let v: u64 = c.borrow(Tracked(p));` is a
  type error; write `*c.borrow(..)` or use `read`.
- **The `*` in `*p.value()` is optional in spec code**, where a `&u64` is treated as its value
  (the R2 probe). Exec code is plain Rust: there the `*` matters.
- **Pass the permission, wrapped.** `Tracked(p)` with `p: &mut PointsTo<u64>` works for both `read`
  (lent as shared) and `write`. A bare `p`, or `Tracked(*p)` (by value), is a type error.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| import the cell types | `use vstd::cell::pcell::{PCell, PointsTo};` | |
| "the permission is for this cell" | `perm.id() == c.id()` | R1 |
| the value in the cell (spec) | `*perm.value()` | R1 |
| read a cell | `c.read(Tracked(pc))` (needs `c.id() == pc.id()`) | R1 |
| take a permission as a shared parameter | `Tracked(pc): Tracked<&PointsTo<u64>>` | R1 |
| write a cell through a shared `&PCell` | `c.write(Tracked(pc), v);` (needs `c.id() == pc.id()`) | R2 |
| take a permission as a `&mut` parameter | `Tracked(pc): Tracked<&mut PointsTo<u64>>`, with `old(pc)`/`final(pc)` | R2 |
| read, then write, through a `&mut` permission | `let v = c.read(Tracked(pc)); c.write(Tracked(pc), f(v));` | R3 |
| make a cell and its permission | `let (c, Tracked(mut perm)) = PCell::new(v);` | R4 |
| lend a local permission to a function | `f(&c, Tracked(&mut perm));` (then only `f`'s `ensures` are known) | R4 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
