# E101 · Consistent snapshot under an RwLock: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there (and **Wn**
is **wn_…**). Toggle its step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `u64`, tuples (`p.0`, `p.1`), `spec fn`,
a trait with a `spec fn`. **New here:** `vstd::rwlock::RwLock`, a reader-writer lock with a ghost
predicate on the value it stores; `acquire_read`, `borrow` and `release_read`.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E101` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | the returned value is not known to satisfy the lock's predicate, or (on the `exists`) not known to be a value that a read handle showed | return a value read through one handle, unchanged (R2, W1) |
| error[E0382]: borrow of moved value: `h` | `h.release_read()` consumed the handle, and a later line uses it | read first, release last (R3) |
| error[E0505]: cannot move out of `h` because it is borrowed | a reference from `h.borrow()` is still used after the release | copy the value with `*h.borrow()` (R2) |
| possible arithmetic underflow/overflow | the operands are not known to be in order, for example because they come from two acquisitions | take both from one acquisition (W1) |
| assertion failed | the asserted fact is not known there | the step that would supply it |

In the trees `old(l)` is the parameter `l` as it was passed in.

---

## Part 1 · `snapshot`

Statement: `l: &RwLock<(u64, u64), Accounts>` is a lock around a pair of balances. Its predicate
`l.pred()` is an `Accounts` value, and `l.pred().inv(v)` says `v.0 + v.1 == l.pred().total`. Return a
pair `r` with `r.0 + r.1 == l.pred().total`. Since `total: int` is ghost, exec code cannot read it,
so a right pair can come only from the lock. The sum alone does not say which pair the lock held:
`(7, 2)` has the sum of `(2, 7)`. The second `ensures` closes this gap: `exists|h: ReadHandle<…>|
h.rwlock() == *l && h@ == r` says that some read handle of this lock showed exactly `r`. A handle's
fields are private to vstd, so only `l.acquire_read()` gives a handle that is known to belong to `l`.

Model: other threads use the same lock, and each lock operation takes effect at one moment (no weak
memory). The problem is about safety only: nothing says how long `acquire_read` waits.

### Getting at the value

**R1 · `let h = l.acquire_read();`** changes the **context**. It waits until no writer holds the
lock and returns a read handle `h`. `h@` (short for `h.view()`) is the value in the lock while `h`
exists, and `l.pred().inv(h@)` is known. Nothing else is known about `h@`. `h.rwlock()` is the lock
the handle belongs to. Placeholders: a lock on a `u64` with predicate `Floor`, whose `inv(x)` is
`x >= min` for a ghost `min: int`.

| Experiment | Verifier |
|---|---|
| probe `assert(h@ >= l.pred().min);` | ✓ known |
| probe `assert(h@ == l.pred().min);` | ✗ unknown |
| probe `assert(h.rwlock() == *l);` | ✓ known |

R1 has no step to toggle: without the handle, the lines after it do not compile.

**R2 · `*h.borrow()`** changes the **context**. `h.borrow()` returns a reference to the stored value,
and its `ensures` says that value is `h@`. `h@` itself is spec code, so exec code reads the value
through `borrow`. The `*` copies it (a `u64` or a tuple of them is `Copy`), and the copy outlives
the handle. Placeholders: the same lock; the result `r` must be at least `min`.

| Experiment | Verifier |
|---|---|
| off R2 `let r = *h.borrow();` | ✗ postcondition `r >= l.pred().min,` |
| probe `assert(r == h@);` | ✓ known |

With the step off, `r` is the `0` of the line above it, and `0 >= min` is not known.

### Giving the lock back

**R3 · `h.release_read();`** gives the lock back and consumes `h`: any later use of `h` is a compile
error. It adds no fact and removes none, so a copy made earlier still satisfies the predicate. Once
no reader is left, a writer may replace the value. A second acquisition therefore gives a value
that satisfies the predicate too, but is not known to equal the first one. Placeholders: `a` read
through the first handle, `b` through a second one.

| Experiment | Verifier |
|---|---|
| probe `let late = *h.borrow();` | ✗ unknown: it does not compile, *borrow of moved value: `h`* |
| probe `assert(a >= l.pred().min);` | ✓ known |
| probe `assert(b >= l.pred().min);` | ✓ known |
| probe `assert(a == b);` | ✗ unknown |

### Worked combination

**W1 · R1 + R2 + R3:** a fact that relates two parts of the stored value holds within one
acquisition. Placeholders: a lock on a pair `(lo, hi)` with predicate `lo <= hi`; `p` is copied
under one acquisition and `q` under a later one. `p.1 - p.0` cannot underflow. `q.1 - p.0` can: the
pair may have changed in between, say from `(5, 9)` to `(1, 2)`.

| Experiment | Verifier |
|---|---|
| probe `assert(q.0 <= q.1);` | ✓ known |
| probe `assert(p.0 <= q.1);` | ✗ unknown |
| probe `let mixed = q.1 - p.0;` | ✗ overflow `let mixed = q.1 - p.0;` · ✘ `0 <= q.1 - p.0` |

The exercise is the first half of W1: one acquisition, one copy, one release.

## Traps

- **Two short acquisitions are not one.** Reading `r.0` under one handle and `r.1` under another
  compiles, but both postconditions fail: a transfer may run in between (W1).
- **The sum is not the pair.** `(v.1, v.0)` adds up to `total` too, but no handle is known to have
  shown it, so the `exists` fails.
- **Verus does not check that a lock is released.** `snapshot` without `h.release_read()` verifies.
  At run time the reader count never goes back to zero, and the next writer waits forever. Dropping
  the handle does not release the lock either.
- **Copy, then release.** `let v = h.borrow();` keeps a reference into the lock, so releasing `h`
  while `v` is still needed is error E0505. `let v = *h.borrow();` is a copy.
- **`h@` is spec only.** Use it in `assert` and `ensures`; read the value with `borrow` in exec code.
- **The write lock is the wrong tool.** `acquire_write` followed by `release_write` of the same pair
  gives a right sum, but keeps all other readers out meanwhile. It gives no read handle, so the
  `exists` fails.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| say which values a lock may hold | `impl RwLockPredicate<V> for P { open spec fn inv(self, v: V) -> bool { … } }` | |
| take the lock for reading | `let h = l.acquire_read();` | R1 |
| what is known about the value | `l.pred().inv(h@)` | R1 |
| say that a value was in the lock | `exists\|h: ReadHandle<V, P>\| #[trigger] h.rwlock() == *l && h@ == r` | R1 |
| copy the value out | `*h.borrow()` | R2 |
| give the lock back | `h.release_read();` (consumes `h`) | R3 |
| relate two parts of the value | read both under one acquisition | W1 |
| make a lock | `RwLock::<V, P>::new(v, Ghost(p))`, where `p.inv(v)` must be known | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
