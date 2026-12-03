# E072 · Heap cell with a permission: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `&mut` parameters with `old(v)`,
`assert`. E071 (*Tracked map of tokens*): tracked values, `tracked` parameters and `let tracked`.
**New here:** heap cells `PPtr<V>` with their ghost permission `PointsTo<V>` (`new`, `read`,
`write`, `into_inner`), `Tracked<&mut T>` parameters with `final(perm)`, and lending or giving up
a permission.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E072` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| precondition not satisfied (at a `p.read(…)` call) | the permission passed in is not known to cover `p`, or not known to hold a value | a permission with `perm.pptr() == p` and `perm.is_init()` in the context (R1) |
| postcondition not satisfied (under a `final(perm)` clause) | the permission at exit does not match the clause: the cell was not written, or written with the wrong value | the `write` that sets it (R2) |
| postcondition not satisfied (under an `ensures` mentioning `perm` in a by-value function) | the value returned does not match the permission as passed in | the calls that change the cell before `into_inner` (R3) |
| error[E0596]: cannot borrow `perm` as mutable, as it is not declared as mutable | a by-value tracked parameter was lent as `&mut` | `let tracked mut perm = perm;` first (R3) |
| error[E0382]: borrow of moved value: `perm` | `perm` was used after `into_inner` (or another call that takes it by value) consumed it | read what you need before giving the permission up (R3) |
| error[E0308]: mismatched types | a bare `perm` instead of `Tracked(…)`, or `Tracked(perm)` where `Tracked(&mut perm)` is wanted | wrap the permission as the callee's signature says (R2, R3) |

In the ✔/✘ trees Verus writes the permission's fields by their internals: `perm.pptr() == p` is
`PPtr(perm.addr(), PhantomData) == p`, `perm.is_init()` is `perm.mem_contents() is Init`, and
`perm.value()` is `perm.mem_contents().0`. `mut_ref_future(old(perm))` is `final(perm)`, and
`mut_ref_current(old(perm))` is `old(perm)`.

---

## Part 1 · `incr`

Statement: the cell at `p` holds a `u64` below `u64::MAX`, and `perm` covers it. Add 1 to it: at
exit `perm` still covers `p`, the cell still holds a value, and the value is one more than at
entry.

### The permission

**R1 · `PPtr<V>` with its permission `PointsTo<V>`** changes the **context** and the **goal list**.
`PPtr::new(v)` allocates a cell and returns a pair: the address `p` (a plain value you can copy
freely) and a ghost permission `perm`, wrapped in `Tracked`. The context then knows
`perm.pptr() == p` (the cell `perm` covers), `perm.is_init()` (the cell holds a value) and
`perm.value() == v`. The address alone grants nothing: every access takes the permission, and
`p.read(Tracked(&perm))` adds the goals `perm.pptr() == p` and `perm.is_init()`. After the read the
value returned is `perm.value()`. Placeholders: `p q: PPtr<u32>`, `perm: PointsTo<u32>`.

| Experiment | Verifier |
|---|---|
| probe `assert(perm.pptr() == p && perm.is_init() && perm.value() == 5);` | ✓ known |
| probe `let bad = q.read(Tracked(&perm));` | ✗ precondition `let bad = q.read(Tracked(&perm));` · ✘ `perm.addr() == q.0` |
| off R1 `perm.pptr() == p,` | ✗ precondition `p.read(Tracked(perm))` · ✘ `perm.addr() == p.0` |
| off R1 `perm.is_init(),` | ✗ precondition `p.read(Tracked(perm))` · ✘ `perm.mem_contents() is Init` |

The second probe reads `q` with the permission for `p`: a permission works only for its own cell.

### Changing the cell through a `&mut` permission

**R2 · a `Tracked<&mut PointsTo<V>>` parameter and `final(perm)`** change the **goal list**: the
function may change the permission, `old(perm)` is the permission at entry and `final(perm)` the
one at exit, so the `ensures` say what the cell holds after the call. `p.write(Tracked(perm), x)`
changes the **context**: afterwards `perm.value() == x` and `perm.is_init()`, and `perm.pptr()` is
unchanged. `write` needs only `perm.pptr() == p`, so it also fills an empty cell; `read` needs
`perm.is_init()` as well. Inside the body `perm` is a `&mut`: pass `Tracked(&*perm)` where a shared
permission is wanted (`read`; a plain `Tracked(perm)` is coerced there too) and `Tracked(perm)`
where a `&mut` is wanted (`write`). In the body, a bare `perm` is its current value.
Placeholders: `p: PPtr<u32>`, `perm` with only `old(perm).pptr() == p` known.

| Experiment | Verifier |
|---|---|
| probe `let early = p.read(Tracked(&*perm));` | ✗ precondition `let early = p.read(Tracked(&*perm));` · ✘ `mem_contents() is Init` |
| off R2 `p.write(Tracked(perm), 9);` | ✗ postcondition `final(perm).is_init(),` · ✗ postcondition `final(perm).value() == 9,` · ✘ `(mut_ref_future(old(perm))).mem_contents().0 == 9` |
| probe `assert(perm.value() == 9);` | ✓ known |

The first probe reads before the write: nothing says the cell holds a value yet.

### Worked combinations

**W1 · R1 + R2:** swap the contents of two cells, each with its own `&mut` permission `a`, `b`.
Read both through shared reborrows first, then write each cell with the other's value. Each write
is responsible for exactly one `final(…).value()` clause.

| Experiment | Verifier |
|---|---|
| off W1 `p.write(Tracked(a), y);` | ✗ postcondition `final(a).value() == old(b).value(),` · ✘ `(mut_ref_future(old(a))).mem_contents().0 == (mut_ref_current(old(b))).mem_contents().0` |
| off W1 `q.write(Tracked(b), x);` | ✗ postcondition `final(b).value() == old(a).value(),` · ✘ `(mut_ref_future(old(b))).mem_contents().0 == (mut_ref_current(old(a))).mem_contents().0` |

`incr` is the one-cell version: one read, one write of the value read plus 1.

## Part 2 · `bump_twice_and_free`

Statement: the permission `perm` for the cell at `p` arrives **by value** (the function owns it),
and the cell holds a value below `u64::MAX - 1`. Add 2 with two `incr` calls, free the cell, and
return the value it held last, which is `perm.value() + 2` for `perm` as passed in.

### Lending and giving up a permission

**R3 · moving a permission** changes the **context**. A by-value permission is owned:
`let tracked mut perm = perm;` rebinds it as a mutable tracked variable, so it can be lent as a
`&mut` with `Tracked(&mut perm)`. After a call `r2_set(p, Tracked(&mut perm))` the context holds
`r2_set`'s `ensures` about `perm`, and what it knew about `perm` before the call is gone.
`p.into_inner(Tracked(perm))` frees the cell and returns `perm.value()`; it takes `perm` by
value, so `perm` cannot be used afterwards. In the `ensures`, `perm` still means the permission as
it was passed in, not the rebound variable. Placeholders: `p: PPtr<u32>`, an owned `perm` holding
a value below 9; `r2_set` from R2 sets the cell to 9.

| Experiment | Verifier |
|---|---|
| probe `assert(perm.pptr() == p && perm.value() < 9);` | ✓ known |
| off R3 `r2_set(p, Tracked(&mut perm));` | ✗ postcondition `r > perm.value(),` |
| probe `assert(perm.value() < 9);` | ✗ unknown |

The first probe sits before the call, the last after it: the call replaced `perm.value() < 9` with
`r2_set`'s `final(perm).value() == 9`. Without the call, `into_inner` returns the unchanged value,
which is not greater than itself.

The exercise lends `perm` to `incr` twice, then gives it up to `into_inner`.

## Traps

- **The address is not the permission.** `PPtr` is a plain copyable value; reading or writing
  always takes a `Tracked(…)` permission whose `pptr()` is that address (R1).
- **`read` needs `is_init()`, `write` does not** (R1, R2). `PPtr::new(v)` gives an initialised
  cell; `incr`'s `requires` give one too.
- **Three ways to pass a permission:** `Tracked(&*perm)` (share; a `&mut` parameter coerces with a
  plain `Tracked(perm)` as well), `Tracked(perm)` with `perm: &mut …` (pass the `&mut` on), and
  `Tracked(&mut perm)` with an owned `perm` (lend it). Using the wrong one is a type error (R2,
  R3). Passing a `&mut` permission on reborrows it: `perm` is usable again after the call.
- **A by-value tracked parameter is immutable** until you write `let tracked mut perm = perm;`.
  `Tracked(mut perm)` in the signature is rejected ("ill-formed unwrap_parameter header"), and the
  signature is frozen anyway (R3).
- **`into_inner` consumes the permission.** Read nothing through `perm` after it (R3).
- **The checker cannot force the heap work in `bump_twice_and_free`.** Returning
  `p.read(Tracked(&perm)) + 2` also verifies: Verus does not check that a cell is freed (a tracked
  permission may simply be dropped, which leaks the cell). It still uses the permission, but skips
  the lending and the freeing this part is about. Write the intended version: two `incr` calls,
  then `into_inner`.
- **Overflow in `incr`:** `x + 1` is exec arithmetic on `u64`. It is safe because `read` gives
  `x == perm.value()` and the `requires` bound `perm.value() < u64::MAX`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a new heap cell holding `v` | `let (p, Tracked(perm)) = PPtr::new(v);` | R1 |
| facts after `new` | `perm.pptr() == p`, `perm.is_init()`, `perm.value() == v` | R1 |
| read a cell (owned `perm`) | `p.read(Tracked(&perm))` | R1 |
| read a cell (`perm: &mut PointsTo<V>`) | `p.read(Tracked(&*perm))` | R2 |
| write a cell (`perm: &mut PointsTo<V>`) | `p.write(Tracked(perm), x);` | R2 |
| a function that changes a cell | `Tracked(perm): Tracked<&mut PointsTo<V>>`; `ensures final(perm).value() == …` | R2 |
| make an owned permission mutable | `let tracked mut perm = perm;` | R3 |
| lend an owned permission | `f(p, Tracked(&mut perm));` | R3 |
| free a cell and take its value | `p.into_inner(Tracked(perm))` | R3 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
