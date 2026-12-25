# E075 · Atomic invariant: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `u64`, `spec fn`. E072 (*Heap cell with
a permission*): a ghost permission passed to an exec call as `Tracked(&perm)` (read) or
`Tracked(&mut perm)` (write). **New here:** `vstd::atomic::PAtomicU64` with its permission
`PermissionU64`, `vstd::invariant::AtomicInvariant` with an `InvariantPredicate`, and
`open_atomic_invariant!`: what it lets you assume, what it makes you prove, and its
one-atomic-operation rule.

Symbols. `PAtomicU64` is an atomic `u64` that threads may share. Its value is reached only through
a ghost `PermissionU64` `perm`: `perm.view().value` is the value, `perm.view().patomic` the id of
the atomic it belongs to, and `at.id()` is the atomic's id. `AtomicInvariant<K, V, Pred>` is a
ghost box, shareable between threads, that owns a `V` and promises `Pred::inv(k, v)` for its
constant `k = inv.constant()` (of type `K`) at every moment no thread has it open. `Pred` is a type
that implements `InvariantPredicate<K, V>`, i.e. supplies that `spec fn inv(k: K, v: V) -> bool`.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E075` checks that.
Two probes show errors that are not proof failures (a rule about the block's contents, and the
invariant check at the block's end); their rows quote Verus's message.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under the `ensures` clause) | the returned value is not tied to the permission's value, so nothing about the invariant reaches it | assign the atomic operation's result, inside the block, to the variable you return (R1) |
| precondition not satisfied, on `at.load(Tracked(&perm))` or another atomic call | the call's `requires` `at.id() == perm.view().patomic` is not known (R2); for `fetch_add`, also that the sum stays `<= u64::MAX` | link the invariant's constant to `at` (R2); use `fetch_add_wrapping` where the value may wrap |
| Cannot show invariant holds at end of block | after the block's write, the permission no longer satisfies `Pred::inv(k, perm)` | write only what the invariant allows (R3) |
| open_atomic_invariant cannot contain more than one atomic operation | a rule, checked before any proof: one atomic exec call per block | split the work into two blocks (W1) |
| possible invariant collision (`this invariant` / `might be the same as this invariant`) | a block opens an invariant inside a block that has it open already | open it once; nest only invariants with different namespaces |
| error[E0381]: used binding `r` isn't initialized | Rust's check, before Verus: `let r;` is assigned only inside the block, and the block does not assign it | do the assignment in the block, or start from `let mut r: u64 = 0;` |

A failed end-of-block check prints a short tree, `tmp%.inv(perm)` then `inv(tmp%.constant(), perm)`
with the note "expand-errors is currently limited in its support for resolving generic trait
functions": `tmp%` is the invariant, and the tree does not look inside `Pred::inv`. Check its
conjuncts against the value you wrote by hand.

---

## Part 1 · `read`

Statement: `read` returns the atomic's value `r`, with `r % 2 == k.1`, where `k = inv.constant()`
is the pair (atomic id, parity) and `inv` promises `perm.view().patomic == k.0` and
`perm.view().value % 2 == k.1`. `requires inv.constant().0 == at.id()` says the invariant is for
`at`.

### Opening the invariant

**R1 · `open_atomic_invariant!(inv => p => { … })`** changes the **context** and the **goal list**.
Inside the block, `p` is the value the invariant owns (here the atomic's permission) and
`inv.inv(p)`, which is `Pred::inv(inv.constant(), p)`, is known. At the end of the block,
`inv.inv(p)` is a goal again, for whatever `p` then holds. The block may contain any ghost code but
**exactly one** atomic operation: another thread may run between any two atomic steps, so the box
may stay open only for one. The fact about `p` does not outlive the block; a value assigned there
to a variable declared outside carries out what was known about it. Placeholders: `FloorPred`,
whose constant is `k = (atomic id, floor)` and which says `k.1 <= p.view().value`; `a:
&PAtomicU64`; `r: u64` (starting at 0 in the guide, so the step can be toggled).

| Experiment | Verifier |
|---|---|
| probe `assert(inv.constant().1 <= p.view().value);` | ✓ known |
| off R1 `r = a.load(Tracked(&p));` | ✗ postcondition `inv.constant().1 <= r,` |
| probe `let s = a.load(Tracked(&p));` | ✗ Verus refuses the block: "open_atomic_invariant cannot contain more than one atomic operation" |
| probe `assert(inv.constant().1 <= r);` | ✓ known |

The last probe sits after the block: the load's `ensures` tied `r` to `p`'s value, and that fact
survives the block's end.

### Which atomic

**R2 · `a.load(Tracked(&p))`** has the **goal** `a.id() == p.view().patomic`: the permission must be
the one for this atomic. The invariant says `p` is for atomic `k.0`, so a `requires` that
`k.0 == a.id()` supplies it. Without that clause the block hands you some atomic's permission, not
necessarily `a`'s. Every atomic operation (`store`, `swap`, `fetch_add_wrapping`, …) has the same
goal. Placeholders: `FloorPred`, `a`.

| Experiment | Verifier |
|---|---|
| off R2 `inv.constant().0 == a.id(),` | ✗ precondition `a.load(Tracked(&p))` |
| probe `assert(p.view().patomic == a.id());` | ✓ known |

In the exercise this clause is part of the frozen `requires` of both functions.

## Part 2 · `bump`

Statement: `bump` adds 2 to the atomic's value, wrapping at `2^64`, and returns the previous value
`prev`, with `prev % 2 == k.1`. The invariant must hold again afterwards.

### Writing inside the block

**R3 · a write through `Tracked(&mut p)`** (`store`, `swap`, `fetch_add_wrapping`, …) changes the
**context**: afterwards `p.view().value` is the new value, and the call's `ensures` relate the
result to the old value (`swap` and `fetch_add_wrapping` return the old value). The goal at the end
of the block (R1) is then `inv.inv(p)` for the **new** value, so write only what the invariant
allows. `fetch_add_wrapping(…, n)` sets the value to `old + n`, minus `2^64` if that exceeds
`u64::MAX`; plain `fetch_add` instead requires `old + n <= u64::MAX`. Placeholders: `FloorPred`,
`v: u64` with `requires inv.constant().1 <= v`, `old: u64`.

| Experiment | Verifier |
|---|---|
| off R3 `old = a.swap(Tracked(&mut p), v);` | ✗ postcondition `inv.constant().1 <= old,` |
| probe `assert(p.view().value == v);` | ✓ known |
| probe `assert(inv.inv(p));` | ✓ known |
| probe `a.store(Tracked(&mut p), v);` | ✗ "Cannot show invariant holds at end of block": in `r3_close` nothing keeps `v` above the floor |

The last probe is in `r3_close`, a block with no atomic operation (legal: it only looks). Storing
an unconstrained `v` breaks the floor, and the error points at the whole block.

### Worked combinations

**W1 · R1 + R2, twice:** one atomic operation per block, but a function may open the same invariant
again once the first block has closed. Each block hands out the permission afresh, so each value
read gets its own fact. Nothing links the two reads: another thread may have written in between.

| Experiment | Verifier |
|---|---|
| off W1 `x = a.load(Tracked(&p));` | ✗ postcondition `inv.constant().1 <= r.0,` · ✘ `old(inv).constant().1 <= r.0` |
| off W1 `y = a.load(Tracked(&p));` | ✗ postcondition `inv.constant().1 <= r.1,` · ✘ `old(inv).constant().1 <= r.1` |
| probe `assert(x == y);` | ✗ unknown |

The exercise needs one block per function: R1 and R2 for `read`, R1 and R3 for `bump`.

## Traps

- **The parity is ghost.** `k.1` lives in the invariant's constant, which exec code cannot read or
  branch on. A constant result such as `0` fails the postcondition, so the result has to come from
  an atomic operation inside the block (R1).
- **One atomic operation per block** (R1). A second load in the same block is refused before any
  proof runs; open the invariant a second time instead (W1). Opening it *inside* its own open block
  gives "possible invariant collision".
- **`let r;` with nothing assigned in the block** stops at Rust's E0381 "used binding `r` isn't
  initialized", before Verus looks at it.
- **Write only what the invariant allows** (R3). `fetch_add_wrapping(…, 1)` in `bump` gives "Cannot
  show invariant holds at end of block". Adding 2 keeps the parity even when the sum wraps, since
  `2^64` is even, and Verus sees this without help. Plain `fetch_add(…, 2)` gives "precondition not
  satisfied": nothing bounds the value below `u64::MAX - 1`.
- **The checker sees only parities.** Each `ensures` fixes the result modulo 2, so `r % 2` in place of
  the loaded value `r` also verifies in both functions.
- **The checker cannot force `bump` to write.** Its `ensures` speak only of the returned value; the
  atomic's new value lives inside the invariant, which no `ensures` can mention. So a `bump` that
  only loads also verifies. Write the `fetch_add_wrapping` anyway: it is the operation the GOAL
  asks for, and the one that exercises R3's end-of-block check.
- **Facts from a block do not carry to the next block** (W1): between two blocks, other threads
  may change the value.
- **`AtomicInvariant` vs `LocalInvariant`.** `vstd::invariant::LocalInvariant` with
  `open_local_invariant!` is the single-thread variant: its block may contain any exec code, but
  the invariant cannot be shared by several threads at once. Not needed here.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| use the value an atomic invariant owns | `open_atomic_invariant!(inv => p => { … });` | R1 |
| carry a fact out of the block | `let r; open_atomic_invariant!(inv => p => { r = a.load(Tracked(&p)); }); r` | R1 |
| make the permission fit the atomic | `requires inv.constant().0 == a.id()` (with `Pred::inv` saying `p.view().patomic == k.0`) | R2 |
| read the atomic | `a.load(Tracked(&p))` | R2 |
| write the atomic, keeping the invariant | `a.store(Tracked(&mut p), v)`, `a.swap(Tracked(&mut p), v)`, `a.fetch_add_wrapping(Tracked(&mut p), n)` | R3 |
| two atomic operations | two blocks, one operation each | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
