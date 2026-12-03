# E024 · Swap two cells: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `u64`, `assert`. **New here:** `&mut`
parameters: writing through them (`*c = e;`), `old(c)` (the value on entry) and `final(c)` (the
value on return) in `ensures`, and a temporary that keeps an entry value after its cell is
overwritten.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E024` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | at the end of the function the value behind that reference is not the one the clause names | the missing write (R1, W1), or a write that used a value already overwritten (R2) |
| assertion failed | the asserted fact is not known there | the step that would supply it |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |
| to dereference a mutable reference parameter in a postcondition, disambiguate by wrapping it in either `old` or `final` | a bare `*a` in `ensures`; nothing is verified | write `*old(a)` (entry) or `*final(a)` (return) |
| cannot use spec-mode expression in executable context (pointing at `old(a)`) | `old(a)` was used in exec code, e.g. `*b = *old(a);`; it exists only in specs and asserts | save the value in a temporary before the write (R2) |

In the trees Verus writes `*final(x)` as `mut_ref_future(old(x))`, `*old(x)` as
`mut_ref_current(old(x))`, and a plain (non-reference) parameter `x` as `old(x)`.

---

## Part 1 · `swap`

Statement: two `u64` cells behind mutable references `a` and `b`. On return `a` holds what `b` held
on entry (`*final(a) == *old(b)`) and `b` holds what `a` held (`*final(b) == *old(a)`).

### Writing through a mutable reference

**R1 · `*c = e;`** changes the **context**: afterwards `*c == e` is known. In the body `*c` is always
the **current** value. In `ensures`, `*final(c)` is the value on return (after the last write) and
`*old(c)` the value on entry; a bare `*c` there is an error. Before the first write the current
value is the entry value. Placeholders: a trip counter `trip: &mut u64`, reset to 0.

| Experiment | Verifier |
|---|---|
| probe `assert(*trip == *old(trip));` | ✓ known |
| off R1 `*trip = 0;` | ✗ postcondition `*final(trip) == 0,` |
| probe `assert(*trip == 0);` | ✓ known |

The first probe sits above the step: nothing has been written yet, so `*trip` is still the entry
value. Without the write, `*final(trip)` is the entry value, which need not be 0.

### Keeping an entry value

**R2 · a temporary `let t = *c;`** changes the **context**: `t` keeps `c`'s entry value
(`t == *old(c)`) after `*c` is overwritten. `old(c)` is spec code: an `assert` may use it, exec code
may not. So a value that a later line needs is saved in a temporary before the write destroys it.
In `requires`, `*c` is the value on entry. Placeholders: a tank `level: &mut u64` raised to
`x: u64` (with `*level <= x` on entry), and `rise: &mut u64`, which records how much it rose.

| Experiment | Verifier |
|---|---|
| probe `assert(*level == *old(level));` | ✗ unknown |
| probe `assert(before == *old(level));` | ✓ known |
| off R2 `*rise = x - before;` | ✗ postcondition `*final(rise) == x - *old(level),` · ✘ `(mut_ref_future(old(rise))) == old(x) - (mut_ref_current(old(level)))` |
| probe `*rise = x - *level;` | ✗ postcondition `*final(rise) == x - *old(level),` · ✘ `(mut_ref_future(old(rise))) == old(x) - (mut_ref_current(old(level)))` |

After `*level = x;` the cell no longer holds its entry value (first probe), but `before` does
(second probe). The `off R2` row only skips the write to `rise`, so `rise` keeps whatever it held
on entry: that is R1's missing-write error, not a test of the temporary. The temporary's real
experiment is the last probe, which reads the cell instead of `before`: after the write `*level`
is already `x`, so it records a rise of 0 and the same postcondition fails. The exercise needs the
same move: its first write destroys a value that its last write needs.

### Worked combinations

**W1 · R2 then R1, in the skeleton's order:** move everything pending into done. Placeholders:
two counters `pending: &mut u64` and `done: &mut u64` (with `*done + *pending <= u64::MAX` on
entry). Save pending's entry value in `moved` (R2), clear pending with `*pending = 0;` (R1), then
`*done = *done + moved;` (R1). The last write needs the value the clearing destroyed.

| Experiment | Verifier |
|---|---|
| probe `assert(*done + *pending == *old(done) + *old(pending));` | ✗ unknown |
| probe `assert(*done + moved == *old(done) + *old(pending));` | ✓ known |
| off W1 `*done = *done + moved;` | ✗ postcondition `*final(done) == *old(done) + *old(pending),` · ✘ `(mut_ref_future(old(done))) == (mut_ref_current(old(done))) + (mut_ref_current(old(pending)))` |

Both probes sit after `*pending = 0;`. Read from the cells, the total is lost (first probe); with
`moved` it is still there (second probe). Without the last write, `done` keeps its entry value.
The exercise has the same order: save, overwrite, then write the saved value elsewhere.

## Traps

- **In `ensures`, write `*old(a)` or `*final(a)`, never a bare `*a`.** Verus stops with "disambiguate
  by wrapping it in either `old` or `final`" before verifying anything. (In `requires` and in the
  body, `*a` is fine: in `requires` it is the entry value, in the body the current value.)
- **`*a = *b; *b = *a;` does not swap.** After the first write `*a` already holds b's value, so the
  second write copies it back: "postcondition not satisfied" on `*final(b) == *old(a)`. No order
  of two writes works: whichever cell is written first loses its entry value, and the other write
  needs it.
- **`old(a)` cannot be read by exec code.** `*b = *old(a);` gives "cannot use spec-mode expression
  in executable context". Save the value in a temporary first (R2).
- **The temporary is a copy, not a reference.** `let t = *a;` works because `u64` is `Copy`; for a
  type that is not `Copy` (a `Vec`), see E057's `std::mem::swap`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| change the value behind `c: &mut u64` | `*c = e;` | R1 |
| the value on return, in `ensures` | `*final(c)` | R1 |
| the value on entry, in `ensures` or an `assert` | `*old(c)` | R1, R2 |
| the value on entry, in `requires` | `*c` | R2 |
| keep an entry value after its cell is overwritten | `let t = *c;` before the write | R2 |
| move a value out of a cell that is then overwritten | `let t = *c; *c = e; *d = *d + t;` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
