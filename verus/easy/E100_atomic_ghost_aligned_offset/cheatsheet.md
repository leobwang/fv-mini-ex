# E100 · Aligned bump offset: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there (and **Wn**
is **wn_…**). Toggle its step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `u64`, `spec fn`, and `Ghost<T>` (a value
that exists only in proofs; `x@` is that value in spec code).
**New here:** `struct_with_invariants!` with a `predicate` and an invariant that depends on a ghost
field, and `atomic_with_ghost!` around a `load`. E076 (*Atomics with ghost state*) uses the same two
macros with a ghost resource and with writes; it is not needed here.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E100` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what is known at the end does not imply that clause; for an atomic, usually the value came from the plain method, or the result is not the right function of the value | load with `atomic_with_ghost!` (R1); compute the result from the value (W1) |
| assertion failed | the asserted fact is not known there | the step that would supply it |
| Cannot show invariant holds at end of block (pointing at the whole `atomic_with_ghost!`) | the block wrote a value that breaks the invariant | the exercise needs no write: use `load()` |
| error[E0605]: non-primitive cast: `vstd::prelude::int` as `u64` | compiled code tried to use a ghost `int` (`b.phase@ as u64`) | compute the number from a loaded value (W1) |

In the tree under `note: diagnostics via expansion` Verus writes `b.phase@` as `old(b).phase`. Here
the failed clauses have only one part, so the tree repeats them and adds nothing.

---

## Part 1 · `current_phase`

Statement: `Bump` has an atomic `off: AtomicU64<_, (), _>` (a `u64` that several threads may read
and write, with nothing, `()`, as the ghost value next to it) and a ghost field `phase: Ghost<int>`.
`b.wf()` says two things: `0 <= phase < 8`, and `(v - phase) % 8 == 0` for the value `v` in `off`, at
every moment. Return `phase` as a `u64`. `new_bump`, already complete, shows how a `Bump` is built:
`AtomicU64::new(Ghost(k), v, Tracked(g))` needs the invariant to hold for its arguments, where `k`
is the ghost field that the invariant depends on.

### Reading the atomic

**R1 · `atomic_with_ghost!(&x.a => load(); ghost g => { })`** changes the **context**. It runs one
atomic load with the field's invariant opened around it, so the value it returns is known to satisfy
the invariant. The braces hold ghost code that runs at that moment; for a load with a `()` ghost
value they stay empty. The plain method `x.a.load()` reads the same value but has no `ensures`, so
the verifier knows nothing about it. Placeholders: `f: &Floor`, an atomic whose value never goes
below the ghost number `lo`.

| Experiment | Verifier |
|---|---|
| probe `assert(r >= f.lo@);` | ✗ unknown |
| off R1 `let r = atomic_with_ghost!(&f.a => load(); ghost g => { });` | ✗ postcondition `r >= f.lo@,` |
| probe `assert(r2 >= f.lo@);` | ✓ known |
| probe `assert(r2 == r);` | ✗ unknown |

The first probe sits after the plain `f.a.load()`. The last two are about a second load `r2` after
`r`: another thread may have written in between, so the two values can differ, but both satisfy the
invariant.

### What is known about the ghost field

**R2 · `predicate { P }` inside `struct_with_invariants!`** changes the **context**: `P` is a plain
part of the struct's `wf()` (called `ok()` in the guide). It is about the non-atomic fields and is
known as soon as `wf()` is, before any atomic operation. The invariant relates the value to the
ghost field, and the predicate limits the ghost field itself. A bound on the value can need both.
Placeholders: `c: &Capped`, with the invariant `v <= cap@` and the predicate `0 <= cap@ <= 1000`.

| Experiment | Verifier |
|---|---|
| probe `assert(c.cap@ <= 1000);` | ✓ known |
| probe `assert(r <= c.cap@);` | ✓ known |
| off R2 `&&& self.cap@ <= 1000` | ✗ postcondition `r <= 1000,` |

The first probe sits before the load: the predicate needs no load. With the R2 line off, `r <= cap@`
is still known, but nothing bounds `cap@`.

### Worked combination

**W1 · R1 + a computation:** recover a ghost number from the loaded value. `Paged` holds an address
that moves around inside one page of 100 bytes: `100 * page@ <= v < 100 * page@ + 100`. The address
is not fixed, but `v / 100` is, and it equals `page@`.

| Experiment | Verifier |
|---|---|
| off W1 `let v = atomic_with_ghost!(&p.addr => load(); ghost g => { });` | ✗ postcondition `r == p.page@,` |
| probe `assert(v == 100 * p.page@);` | ✗ unknown |

The exercise has the same shape with another invariant: here the predicate (R2) is needed as well,
because `(v - phase) % 8 == 0` alone also allows `phase == v`.

## Traps

- **The plain method promises nothing.** `b.off.load()` has no `ensures`, so the postcondition fails
  even when the rest is right. Use the macro (R1).
- **Ghost data does not exist at run time.** `b.phase@ as u64` is rejected with E0605, before any
  proof. The result must be computed from a loaded value (W1).
- **Two loads can return two values.** After loads `v` and `w`, `v == w` is not known, but
  `v % 8 == w % 8` is: the invariant fixes the remainder, not the offset.
- **Write `%`, not a bit mask.** `v & 7` is the same number, but the verifier does not connect `&`
  with `%` by itself, so the postcondition fails.
- **The struct macro is called by its full path in the problem**,
  `::vstd::prelude::struct_with_invariants!`, so that a macro of the same name written elsewhere in
  the file cannot replace it. The guide uses the short name.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| read an atomic and know its invariant | `let v = atomic_with_ghost!(&x.a => load(); ghost g => { });` | R1 |
| a plain fact about the struct's other fields | `predicate { P }`, with fields written `self.f@` | R2 |
| an invariant that mentions a ghost field `k` | `invariant on a with (k) is (v: u64, g: ()) { … k@ … }` | R2 |
| return a ghost number from compiled code | load a value (R1), then compute the number from it | W1 |
| build a struct with an atomic invariant | `AtomicU64::new(Ghost(k), v, Tracked(g))`, `k` = the ghost field, `(v, g)` satisfying the invariant | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
