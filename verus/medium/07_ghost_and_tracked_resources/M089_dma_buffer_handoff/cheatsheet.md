# M089 · DMA buffer handoff: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `&mut` parameters with `old`/`final`,
structs, `u64`, `spec fn`, `proof fn`. From E098: `PCell<u64>` and its permission `PointsTo<u64>`,
the link `perm.id() == c.id()`, the contents `*perm.value()`, `c.read(Tracked(..))` and
`c.write(Tracked(..), v)`. From M086 and M087: a module that keeps a struct's fields private,
seen outside through `pub closed spec fn`s, and `BANNED: pub, impl`; tracked values,
`let tracked`, `Tracked(..)` in parameters, results and patterns, `.borrow_mut()` on a `Tracked` field behind `&mut`, and an exec
flag kept in step with tracked state by a `wf()` predicate. **New here:** a permission stored in a
`Tracked<Option<PointsTo<u64>>>` field (put in, taken out with `tracked_take`); a `Ghost<T>` field
set from a spec expression in exec code; a tracked local that owns a permission; and handing a
permission to a callee and getting it back, with only the callees' `ensures` known in between.

**The model.** DMA (direct memory access) means a device reads and writes a memory buffer on its
own; while it does, the CPU must not touch the buffer. Here the buffer is a cell `c: PCell<u64>`
(`vstd::cell::pcell`, which always holds a value), and touching it needs its permission
`p: PointsTo<u64>`. "The device owns the buffer" means: the `Dma` struct holds `p`, in its field
`held`. The subset modeled is one descriptor, run sequentially: `submit` hands `p` to the `Dma`,
and `complete` does the device's work (the device halves the sample: the cell's value `x` becomes
`dev_result(x) = x / 2`) and hands `p` back. No timing, queues or interrupts. `Dma` lives in the
frozen module `dma`, which keeps its fields private, as `bank` and `money` do in M086 and M087:
`submit` and `complete` are inside it, `run_again` is not, so the CPU side has no way to reach
`held` and can read `c` only through a permission `complete` hands back. `BANNED: pub, impl`
keeps a helper you add inside `dma` from handing anything out of it. A permission is a tracked
value: never copied, but Verus lets it be dropped silently, so "the buffer comes back" is stated
by `wf()` and the `ensures`, not checked by Verus by itself.

| Spec | Meaning |
|---|---|
| `d.held@` | (inside `dma` only) the `Option<PointsTo<u64>>` inside the tracked field: `Some(p)` while the device owns the buffer, `None` when idle |
| `d.held@ is Some`, `d.held@->0` | the test for `Some`, and the permission inside it |
| `d.busy()` | closed spec fn: the exec flag `d.busy`; `wf()` says `busy <==> held@ is Some` |
| `d.buf()` | closed spec fn: `d.buf@`, the `CellId` of the one buffer this `Dma` serves; `wf()` says a held permission is for it |
| `d.pending()` | closed spec fn: `d.pending@`, the value submitted (ghost); `wf()` says the held permission holds it |
| `d.wf()` | closed spec fn: the two conditions above. Inside `dma` all four unfold to the fields; outside, only the `ensures` of `submit` and `complete` say anything about them |
| `dev_result(x)` | `x / 2`, the device's work (`pub open`, so `run_again`'s `ensures` may name it): a spec fn, so exec code computes `x / 2` itself |

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M089` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied on `final(self).wf()` (or `ok(final(l))` in the guide) | at the return, `busy` and `held` disagree, or a held permission is not for `buf` or does not hold `pending` | put the permission in or take it out (R2, R3) and set the flag to match (R2) |
| postcondition not satisfied on `*r@.value() == dev_result(..)` | the permission returned does not show the device's result | write `x / 2` through it after reading `x` (R4) |
| precondition not satisfied, pointing at `tracked_take()` (and into `std_specs/option.rs`) | the `Option` is not known to be `Some` | the fact that it is: `wf()` with `busy` (R3) |
| precondition not satisfied at `c.read(..)` or `c.write(..)` (into `pcell.rs`) | the permission is not known to be for `c` | a callee's `ensures` that keeps the link (`buf` unchanged, the returned id) (R5) |
| ``cannot call function `…::dev_result` with mode spec`` (or `…::value`) | exec code called a spec fn | compute `x / 2` on a value read with `c.read(..)` (R4) |
| E0507 ``cannot move out of `self.held` which is behind a mutable reference`` | `let Tracked(o) = self.held;`: a pattern would move the field out of a borrowed struct | `self.held.borrow_mut().tracked_take()` (R3) |
| E0507 `cannot move out of a shared reference` | `let Tracked(o) = &self.held;`, rustc's "consider borrowing here" help for the error above. The pattern still moves | `.borrow_mut().tracked_take()` (R3), not a pattern |
| E0507 `cannot move out of a mutable reference` | `self.held.borrow_mut().tracked_unwrap()`: `tracked_unwrap` takes the `Option` by value | `tracked_take()`, which leaves `None` behind (R3) |
| `cannot take mutable borrow of ghost-mode place` | `self.held@.tracked_take()`: `@` gives a spec copy, which cannot be changed | `self.held.borrow_mut().tracked_take()` (R3) |
| `cannot access proof-mode place in executable context` | `self.held@ = Some(p);` | `self.held = Tracked(Some(p));` (R2) |
| E0382 ``borrow of moved value: `p` `` | `p` was used after a call or a `Tracked(Some(p))` moved it | use the permission before handing it over (R5) |
| E0308 `mismatched types` at `Ghost(p.value())` | `value()` returns `&u64` | `Ghost(*p.value())` (R1) |
| E0308 `mismatched types` at `d.submit(Tracked(p))` | `p` is already a `Tracked<PointsTo<u64>>` (from `let p = d.complete(c);`) | unpack it: `let Tracked(p) = d.complete(c);` (R5) |
| E0616 ``field `held` of struct `dma::Dma` is private`` (or `busy`, …) | `run_again` reached into `d`: outside module `dma` the fields are private | call `complete` and `submit`, the only way the permission leaves or enters `held` (R5) |
| `ill-formed unwrap_parameter header` | a parameter pattern `Tracked(mut p)` | take `Tracked(p)` and rebind: `let tracked mut q = p;` (R4) |

The ✔/✘ trees print `final(l)` as `mut_ref_future(old(l))` and `old(l)` as
`mut_ref_current(old(l))`. They drop the `@` of a `Tracked` or `Ghost` field
(`(mut_ref_future(old(l))).slot is Some` is `final(l).slot@ is Some`), and write a by-value
parameter `pc` as `old(pc)`. When two postconditions fail, Verus prints one tree, for the first
error, and it marks every other `ensures` clause ✔, the second failing one included: in `submit`
without `self.busy = true;` the tree shows `(mut_ref_future(old(self))).busy() ✔` although
`final(self).busy()` is reported as an error. Trust the `error:` lines for which clauses fail, and
the tree only for the parts of the first one.

---

## Part 1 · `submit`

Statement: `self` is a `wf()` `Dma` that is idle (`!busy()`), and `p` is a permission for its
buffer `buf()`, passed by value. Hand it to the device: afterwards `self` is `wf()` and `busy()`, `buf()` is
unchanged, and `pending()` is the value `p` held. No code can make a permission for `buf` from
nothing, so the one `wf()` requires inside `held` must be `p`.

### Recording a ghost fact

**R1 · `l.memo = Ghost(e);`** with `e` a spec expression changes the **context**: afterwards
`l.memo@ == e`. Exec code cannot call `pc.value()`, which is spec, but it may build a `Ghost(..)`
from spec code: that is how an exec function writes a fact about a tracked value into a ghost
field. Write the `*`: `value()` returns `&u64`, and `Ghost(pc.value())` is a `Ghost<&u64>` (E0308).
Placeholders: `l: &mut Locker`, `pc: &PointsTo<u64>`.

| Experiment | Verifier |
|---|---|
| off R1 `l.memo = Ghost(*pc.value());` | ✗ postcondition `final(l).memo@ == *pc.value(),` |

### Putting a permission into an `Option` field

**R2 · `l.slot = Tracked(Some(pc));`** puts a permission owned here into a
`Tracked<Option<PointsTo<u64>>>` field of a struct behind `&mut`. It changes the **context**:
`l.slot@ == Some(pc)`, and `pc` is moved. Exec code can no longer use `pc`, but spec code may still
name it (the probes). Whatever the field held before is dropped without an error; only `ok()` or
another `ensures` can notice (the third probe drops `pc` the same way). The exec flag must follow:
the second step. `proof { *l.slot.borrow_mut() = Some(pc); }` does the same as the first step.
Placeholders: `l: &mut Locker`, `pc: PointsTo<u64>` (owned), with `!l.full`.

| Experiment | Verifier |
|---|---|
| off R2 `l.slot = Tracked(Some(pc));` | ✗ postcondition `ok(final(l)),` · ✘ `(mut_ref_future(old(l))).slot is Some` |
| probe `assert(l.slot@ == Some(pc));` | ✓ known |
| probe `l.memo = Ghost(*pc.value());` | ✓ known |
| probe `l.slot = Tracked(None);` | ✗ postcondition `ok(final(l)),` · ✘ `(mut_ref_future(old(l))).slot is Some` |
| off R2 `l.full = true;` | ✗ postcondition `ok(final(l)),` · ✗ postcondition `final(l).full,` · ✘ `(mut_ref_future(old(l))).full` |

The second probe is R1 after the move: it verifies, so in `submit` the order of recording
`pending` and storing `p` does not matter.

The exercise is R1 then R2 on `self`: record `pending`, store `p` in `held`, set `busy`.

## Part 2 · `complete`

Statement: `self` is `wf()` and `busy()` (so `held` holds a permission for `buf`, with value
`pending`), and `c` is the buffer (`c.id() == buf()`). Do the device's work and hand the permission
back: the returned permission is for `c` and holds `dev_result(pending)`; `self` is `wf()`, not
`busy()`, with `buf()` unchanged. The stub returns `PCell::new(0u64).1`, the permission of a brand-new
cell: it type-checks, but it is not `c`'s.

### Taking a permission out of an `Option` field

**R3 · `let tracked pc = l.slot.borrow_mut().tracked_take();`** adds the **goal** `l.slot@ is Some`
(the `requires` of `tracked_take`), then changes the **context**: `pc` is the permission that was
in the slot, now owned here, and `l.slot@` is `None`. The field is behind `&mut`, so no pattern can
move it out (`let Tracked(o) = l.slot;` is E0507); `.borrow_mut()` lends the `Option` inside, and
`tracked_take` takes the value out of it. In the guide the goal comes from `ok()` with `full`; in
the exercise from `wf()` with `busy`. Placeholders: `l: &mut Locker`, `pc: PointsTo<u64>`.

| Experiment | Verifier |
|---|---|
| off R3 `old(l).full,` | ✗ precondition `let tracked pc = l.slot.borrow_mut().tracked_take();` · ✗ postcondition `r@.id() == old(l).door@,` |
| probe `assert(pc.id() == l.door@);` | ✓ known |
| probe `let tracked again = l.slot.borrow_mut().tracked_take();` | ✗ precondition `let tracked again = l.slot.borrow_mut().tracked_take();` |

The second probe takes from the now empty slot: the goal `is Some` fails. `let tracked mut` is
needed when the local will be written through (R4).

### Working through a permission you own

**R4 · a tracked local `q` that owns a permission** is lent to `read` as `Tracked(&q)` and to
`write` as `Tracked(&mut q)`, as in E098 for a parameter. It changes the **context**: the value
read is `*q.value()`, and after the write `*q.value()` is the new value. A spec fn such as `rem7`
cannot be called in exec code ("cannot call function … with mode spec"): compute its body, `x % 7`,
on the value read. A by-value parameter `Tracked(pc)` cannot be written `Tracked(mut pc)` ("ill-formed
unwrap_parameter header"): rebind it with `let tracked mut q = pc;`. Placeholders: `c: &PCell<u64>`,
`pc`, `q: PointsTo<u64>`, `rem7(x) = x % 7`.

| Experiment | Verifier |
|---|---|
| probe `assert(x == *pc.value());` | ✓ known |
| off R4 `c.write(Tracked(&mut q), x % 7);` | ✗ postcondition `*r@.value() == rem7(*pc.value()),` · ✘ `r.value() == rem7(old(pc).value())` |

### Worked combination

**W1 · R3 + R2:** move a permission from Locker `a` to Locker `b` (same `door`) inline: take it out
of `a`'s slot (R3), put it into `b`'s (R2), and set both flags.

| Experiment | Verifier |
|---|---|
| off W1 `b.slot = Tracked(Some(pc));` | ✗ postcondition `ok(final(b)),` · ✘ `(mut_ref_future(old(b))).slot is Some` |

The exercise is R3, then R4 (read `x`, write `x / 2`), then clearing `busy` and returning the
permission as `Tracked(p)`: the permission leaves `held` and goes back to the caller.

## Part 3 · `run_again`

Statement: `d` is `wf()` and `busy()`, and `c` is its buffer. Collect the device's result `r`
(`dev_result(pending())`), and hand the buffer back to the device with `r` in it, for a second
pass: afterwards `d` is `wf()` and `busy()` again, `buf()` is unchanged, and `pending()` is `r`.
`run_again` holds no permission when it starts (the device has it), and it is outside module
`dma`: `d.held` is private there (E0616), so the permission comes only from `complete`. A second
`complete`/`submit` round inside `run_again` fails `r == dev_result(old(d).pending())`: the
device would halve the value twice.

### Handing a permission over and getting it back

**R5 · a call that takes a permission by value** (`r2_leave(l, Tracked(pc))`) moves it into the
callee; **a call that returns one** (`let Tracked(q) = r3_fetch(l);`) hands it back, unpacked by the
pattern. They change the **context**: about `l` after each call, the caller knows only that call's
`ensures`. That the door is unchanged is known only because `r2_leave` ensures it: R5's step is
that `ensures` line in `r2_leave`, and the failures appear in `r5_round`, the caller. Using `pc`
after the first call is E0382 ("borrow of moved value"). Placeholders: `l: &mut Locker`,
`c: &PCell<u64>`, `pc`, `q: PointsTo<u64>`.

| Experiment | Verifier |
|---|---|
| off R5 `final(l).door == old(l).door,` | ✗ precondition `let x = c.read(Tracked(&q));` · ✗ postcondition `r.1@.id() == c.id(),` |
| probe `assert(l.door == old(l).door);` | ✓ known |

In the exercise the frozen `ensures` of `submit` and `complete` already keep `buf()`, and
`complete` ensures `r@.id() == c.id()`: those are the facts `run_again` reads and resubmits with.
Outside `dma` they are all `run_again` knows: `wf()` and the accessors are closed there.

The exercise is R5 twice with R4 between: `complete` hands the permission back, read the cell
through it, and `submit` hands it to the device again. Read before you submit: afterwards the
CPU holds no permission (E0382).

## Traps

- **Dropping a permission is silent.** Forgetting `self.held = Tracked(Some(p));` is not an error
  at that line: `p` is dropped, and `final(self).wf()` fails at the return (R2).
- **Behind `&mut`, a permission cannot be moved out of a field by a pattern.**
  `let Tracked(o) = self.held;` is E0507, and rustc's help `&self.held` is E0507 again ("cannot
  move out of a shared reference"). Use `self.held.borrow_mut().tracked_take()` (R3).
- **`tracked_take`, not `tracked_unwrap`,** on a borrowed `Option`: `tracked_unwrap` wants the
  `Option` by value (E0507 "cannot move out of a mutable reference").
- **`@` is a spec copy.** `self.held@.tracked_take()` is "cannot take mutable borrow of ghost-mode
  place", and `self.held@ = Some(p);` is "cannot access proof-mode place in executable context".
- **`dev_result` and `value()` are spec only.** Exec code reads the cell with `c.read(..)` and
  computes `x / 2` itself (R4).
- **`*p.value()`, not `p.value()`, inside `Ghost(..)`**: the latter is a `Ghost<&u64>` (E0308).
- **Read before you hand the permission over.** After `d.submit(Tracked(p))`, `p` is gone (E0382):
  the device owns the buffer, and nothing lets the CPU read it (R5): outside `dma`, `d.held` is
  private (E0616 ``field `held` of struct `dma::Dma` is private``).
- **One round, not two.** `dev_result` halves the value, so a second `complete`/`submit` round
  in `run_again` is caught: "postcondition not satisfied" on `r == dev_result(old(d).pending())`.
- **Unpack a returned `Tracked`.** `let p = d.complete(c);` makes `p` a `Tracked<..>`;
  `Tracked(p)` around it is E0308. Write `let Tracked(p) = d.complete(c);`.
- **`let tracked p` without `mut`, then a write through `p`,** is accepted inside an exec fn, but
  is E0596 in a proof fn. Write `let tracked mut p` (style).
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| import the cell types and the id type | `use vstd::cell::pcell::{PCell, PointsTo};` `use vstd::cell::CellId;` | |
| record a fact about a tracked value in a ghost field | `s.g = Ghost(*p.value());` | R1 |
| put an owned permission into an `Option` field behind `&mut` | `s.f = Tracked(Some(p));` (or `proof { *s.f.borrow_mut() = Some(p); }`) | R2 |
| keep the exec flag in step | `s.flag = true;` / `s.flag = false;` | R2 |
| take a permission out of an `Option` field behind `&mut` | `let tracked mut p = s.f.borrow_mut().tracked_take();` (needs `s.f@ is Some`) | R3 |
| read, then write, through an owned permission | `let x = c.read(Tracked(&p)); c.write(Tracked(&mut p), x % 7);` | R4 |
| a spec fn's value in exec code | compute its body on exec values (`x % 7` for `rem7`) | R4 |
| return / pass on a permission | `Tracked(p)` as the result; `f(Tracked(p))` as an argument (moves `p`) | R5 |
| unpack a returned permission | `let Tracked(p) = f(..);` | R5 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
