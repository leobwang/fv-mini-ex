# E057 · Swap two Vecs: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `ensures`, `if`, `Vec` and its view `v@`. E024 (*Swap two
cells*): `&mut` parameters, `old(x)` (the value on entry) and `final(x)` (the value on return) in
`ensures`. **New here:** `std::mem::swap` (also spelled `core::mem::swap`), which exchanges two
values behind mutable references without copying them.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E057` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | at the end of the function the values behind the references do not satisfy that clause | the missing `std::mem::swap` (R1), or a missing branch (W1) |
| assertion failed | the asserted fact is not known there | the step that would supply it |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |
| `` `core::mem::replace` is not supported `` (also `core::mem::take`) | that std function has no Verus specification at this pin; nothing is verified | use `std::mem::swap` (R1) |
| error[E0507]: cannot move out of `*a` which is behind a mutable reference | a Rust error, not a Verus one: `let t = *a;` would move a non-`Copy` value out of a borrow | `std::mem::swap(a, b)` (R1) |

In the trees Verus writes `final(x)` as `mut_ref_future(old(x))` and `old(x)` as
`mut_ref_current(old(x))`; `x@` is `x.view()`. A line `datatype is opaque here` under a `✘` is extra
information from Verus, not a second error.

---

## Part 1 · `order_by_len`

Statement: two `Vec<u64>` behind mutable references `a` and `b`. On return `a` holds the shorter
one (`final(a)@.len() <= final(b)@.len()`), and either both are unchanged or their contents are
exchanged.

### Exchanging two values

**R1 · `std::mem::swap(x, y);`** changes the **context**: afterwards `x` holds what `y` held and
`y` holds what `x` held, so `x@ == old(y)@` and `y@ == old(x)@` are known. It works for any type,
`Copy` or not. For a `Vec` it moves the two values (pointer, length, capacity), so no element is
copied, and it takes the same time for a Vec of ten entries or ten million. `core::mem::swap` is
the same function. Placeholders: the double buffer `front: &mut Vec<u8>` (the frame on screen) and
`back: &mut Vec<u8>` (the frame being drawn), exchanged when drawing is done.

| Experiment | Verifier |
|---|---|
| probe `assert(front@ =~= old(back)@);` | ✗ unknown |
| off R1 `std::mem::swap(front, back);` | ✗ postcondition `final(front)@ == old(back)@,` · ✗ postcondition `final(back)@ == old(front)@,` · ✘ `(mut_ref_future(old(front))).view() =~= (mut_ref_current(old(back))).view()` |
| probe `assert(back@ == old(front)@);` | ✓ known |

The first probe sits above the step: before the swap `front` still holds its own frame.

### Worked combinations

**W1 · R1 under an `if`:** put the smaller of two `u64` cells first. Only the branch where the
order is wrong swaps. On the other path nothing changed, so the "both unchanged" alternative of the
second `ensures` holds by itself and no `else` is needed.

| Experiment | Verifier |
|---|---|
| off W1 `core::mem::swap(lo, hi);` | ✗ postcondition `*final(lo) <= *final(hi),` · ✘ `(mut_ref_future(old(lo))) <= (mut_ref_future(old(hi)))` |

Without the swap the second `ensures` still holds (nothing changed), and only the ordering fails.
The exercise is W1 with Vecs ordered by length instead of cells ordered by value.

## Traps

- **`let t = *a; *a = *b; *b = t;` does not compile for a Vec** (E024's move works only because
  `u64` is `Copy`). Rust rejects moving a value out of a mutable borrow.
- **`std::mem::replace` and `std::mem::take` are not supported at this pin:** Verus stops with
  "is not supported" before verifying anything. `std::mem::swap` is the one that works.
- **The checker cannot force `std::mem::swap`.** Copying routes also verify: `a.clone()` then
  assigning, three `append` calls through an empty temporary, or `split_off(0)`. They copy or move
  every element (time proportional to the length), where `swap` exchanges two Vec headers in
  constant time. The exercise is about the constant-time exchange: use `swap`.
- **Only one branch needs code.** When `a` is already the shorter one, doing nothing satisfies the
  first alternative of the second `ensures` (W1).
- **In `ensures`, write `old(a)` or `final(a)`, never a bare `a`** (E024).
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| exchange the values behind two `&mut` references | `std::mem::swap(x, y);` (or `core::mem::swap`) | R1 |
| what is known after the swap | `x@ == old(y)@`, `y@ == old(x)@` | R1 |
| exchange only when out of order | `if *lo > *hi { core::mem::swap(lo, hi); }` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
