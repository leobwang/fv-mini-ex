# E076 · Atomics with ghost state: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there (and **Wn**
is **wn_…**). Toggle its step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `u64`, `spec fn`, `proof fn`,
`Ghost`/`Tracked`. E073 (*Ghost variable pair*): a ghost variable split into an authority
`GhostVarAuth<int>` and a fragment `GhostVar<int>` with the same `id()`; `auth.agree(frag)` makes
the verifier know `auth@ == frag@`, and `auth.update(frag, x)` sets both to `x`.
**New here:** `vstd::atomic_ghost`: a struct declared with `struct_with_invariants!` whose atomic
field carries an invariant and a ghost value, and `atomic_with_ghost!`, which runs one atomic
operation with that invariant opened.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E076` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what is known at the end does not imply that clause; for an atomic, usually the ghost block did not tie the value to your fragment | `g.agree(frag)` (W1) or `g.update(frag, x)` (W2) inside the ghost block |
| Cannot show invariant holds at end of block (pointing at the whole `atomic_with_ghost!`) | after the operation, the new value and `g` do not satisfy the invariant | write a value the invariant allows (R2), or move `g` to match the new value (W2) |
| precondition not satisfied, on an `atomic_with_ghost!` with `fetch_add`/`fetch_sub`, tree ✘ `… .value + operand <= 18446744073709551615` | the add may overflow `u64` | a bound on the value known in the ghost block (from the invariant or a fragment), or `fetch_add_wrapping` (R2) |
| a tree `tmp%.inv(pair)` / `inv(tmp%.constant(), pair)` | the macro's own name for "the invariant, at the end of the block"; Verus cannot split it further | read the invariant in the `struct_with_invariants!` block |
| note: automatically chose triggers … low confidence | information, not an error; only the `verification results:: N verified, M errors` line counts | nothing |

`Cannot show invariant holds at end of block` is not one of the kinds that `guide_sync.py` names,
so a probe that causes it is recorded as `✗ unknown` with that message in words.

In the trees `old(frag)` is the fragment as it was passed in, and `mut_ref_future(old(frag))` is
`final(frag)`, its value when the function returns.

---

## Part 1 · `get`

Statement: `Counter` is declared by `struct_with_invariants!`: an atomic `c: AtomicU64<_,
GhostVarAuth<int>, _>` (a `u64` in memory plus a ghost authority `g` stored next to it) and a ghost
field `id: Ghost<Loc>` (`Loc` is the type of ghost-resource ids). `wf()` says that `c` obeys the
invariant `g.id() == id@ && g@ == v as int`, where `v` is the value in `c`. `get` takes a fragment
`view` with the same id and returns `r` with `r == view@`. `new_counter`, already complete, shows
how a `Counter` is built: `AtomicU64::new(Ghost(k), v, Tracked(g))` needs the invariant to hold
for its arguments.

### One atomic operation, invariant opened

**R1 · `atomic_with_ghost!(&x.a => load(); ghost g => { … })`** changes the **context**. It runs
one atomic operation on the atomic field `x.a` and opens the field's invariant around it. Inside
the ghost block `{ … }` the invariant holds for the value read and for `g`, the ghost value stored
with the atomic, and everything known there stays known after the macro. The macro returns the
value read. The plain method `x.a.load()` reads the same value but has no `ensures`, so the
verifier knows nothing about it. Placeholders: `Even`, an atomic whose value is always even (ghost
part `()`, nothing).

| Experiment | Verifier |
|---|---|
| probe `assert(r % 2 == 0);` | ✗ unknown |
| off R1 `let r = atomic_with_ghost!(&e.a => load(); ghost g => { });` | ✗ postcondition `r % 2 == 0,` |

The probe sits after the plain `e.a.load()`: the value it read is not known to be even. With the R1
line off, `r` is that plain value, and the postcondition fails.

### Worked combination

**W1 · R1 + agree (E073):** the ghost block is the one place where `g`, the authority, can be
used, since it lives inside the atomic. `g.agree(frag)` there ties the value read (through the
invariant) to the fragment you hold. Placeholders: `Doubled`, whose invariant is
`g.id() == id@ && v as int == 2 * g@` (the value is twice the ghost variable), and a fragment
`frag` with that id.

| Experiment | Verifier |
|---|---|
| off W1 `g.agree(frag);` | ✗ postcondition `r == 2 * frag@,` |

## Part 2 · `incr`

Statement: with `view` as in Part 1 and `view@ < 1000`, add one to `c`. On return `view` keeps its
id and `view@` is one more than before.

### The invariant at the end of the block

**R2 · a writing operation** (`store`, `swap`, `fetch_add`, `compare_exchange`, …) inside
`atomic_with_ghost!` changes the **goal list**. At the end of the ghost block the invariant must hold
again, for the new value and for `g` as the block left it. `store(4)` keeps `Even` even, while
`store(3)` does not. `fetch_add(n)` adds a second goal, a precondition that the add does not
overflow `u64`. It must follow from what is known in the ghost block, and nothing bounds the value
of `Even`. For `fetch_add`, the ghost block runs before the add, so its facts are there in time.
`fetch_add_wrapping(n)` has no overflow precondition, and an even number plus 2, wrapped modulo
2^64, is still even.

| Experiment | Verifier |
|---|---|
| probe `atomic_with_ghost!(&e.a => store(3); ghost g => { });` | ✗ unknown: Verus says *Cannot show invariant holds at end of block* |
| probe `atomic_with_ghost!(&e.a => fetch_add(2); ghost g => { });` | ✗ precondition `atomic_with_ghost!(&e.a => fetch_add(2); ghost g => { });` · ✘ `(mut_ref_current(tmp%)).view().value + operand <= 18446744073709551615` |
| probe `atomic_with_ghost!(&e.a => fetch_add_wrapping(2); ghost g => { });` | ✓ known |

R2 has no step to toggle. Every step whose removal breaks the invariant at the end of the block
gives the message above, which a step row cannot record, so the probes show it instead.

### Worked combination

**W2 · R2 + update (E073):** a write changes the value, so the ghost block must move `g` to match.
`g.update(frag, x)` moves `g` and your fragment to `x` together. Without it the invariant fails at
the end of the block (the probe). Removing the whole line (the step) leaves `frag` unchanged, so the
postcondition fails. `update` also tells the verifier that `g@` and `frag@` were equal before it, so
in `incr` it bounds the value and proves that the add cannot overflow.

| Experiment | Verifier |
|---|---|
| probe `atomic_with_ghost!(&d.a => store(0); ghost g => { });` | ✗ unknown: Verus says *Cannot show invariant holds at end of block* |
| off W2 `atomic_with_ghost!(&d.a => store(0); ghost g => { g.update(frag, 0); });` | ✗ postcondition `final(frag)@ == 0,` · ✘ `(mut_ref_future(old(frag))).view() == 0` |

The exercise needs R1 with W1 for `get`, and R1 with R2 and W2 for `incr`: one macro call each.

## Traps

- **The plain methods promise nothing.** `ctr.c.load()` (a method of `AtomicU64`) has no
  `ensures`, so `get` written with it fails its postcondition. Use the macro (R1).
- **A write must restore the invariant for the new value.** Moving the value without moving `g`,
  or moving `g` by the wrong amount (`view@ + 2` after `fetch_add(1)`), gives *Cannot show invariant
  holds at end of block* (R2, W2).
- **`fetch_add` must not overflow.** The bound comes from the ghost block: in `incr`, `update` (or
  `agree`) gives `g@ == view@`, so the invariant gives the value `== view@ < 1000`. Without it Verus
  reports a precondition failure on the macro line.
- **The checker cannot force one operation.** In `incr`, `fetch_add(1)` is the intended
  operation. A `load` block (agree) followed by a `store(v + 1)` block (update) also verifies, and
  so does `update prev -> next;` with `g.update(view, next as int)`. Each is still
  `atomic_with_ghost!` with the invariant restored; only the single `fetch_add` is one atomic step.
- **The struct macro is called by its full path in the problem**,
  `::vstd::prelude::struct_with_invariants!`. A `macro_rules! struct_with_invariants` written
  elsewhere in the file would otherwise replace it and could make `wf()` false, which would make
  every function verify. The guide uses the short name.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| read an atomic and know its invariant | `let r = atomic_with_ghost!(&x.a => load(); ghost g => { });` | R1 |
| write an atomic | `atomic_with_ghost!(&x.a => store(v); ghost g => { … });` (also `swap(v)`, `fetch_add(n)`, `compare_exchange(old, new)`) | R2 |
| what the ghost block must do after a write | make the invariant true for the new value and `g` | R2 |
| `fetch_add` without an overflow goal | `fetch_add_wrapping(n)` (only if the invariant survives wrapping) | R2 |
| name the old and new values in the block | `atomic_with_ghost!(&x.a => fetch_add(1); update prev -> next; ghost g => { … })` | R2 |
| tie the value to a fragment you hold | `ghost g => { g.agree(frag); }` | W1 |
| move the ghost with the value | `ghost g => { g.update(frag, x); }` | W2 |
| declare a struct with an atomic invariant | `struct_with_invariants!{ pub struct S { pub a: AtomicU64<_, G, _>, … } pub open spec fn wf(&self) -> bool { invariant on a with (deps) is (v: u64, g: G) { … } } }` | |
| build one | `AtomicU64::new(Ghost(k), v, Tracked(g))`, `k` = the deps, `(v, g)` satisfying the invariant | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
