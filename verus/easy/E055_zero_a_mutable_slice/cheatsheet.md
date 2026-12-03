# E055 · Zero a mutable slice: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `for` loops with invariants, `u64`,
`Vec` and its view `v@`. E025 (*Clamp all in place*): `old(v)` in the invariant of a loop over a
`&mut Vec`, and an invariant for the part not yet touched. **New here:** `&mut [T]` slice
parameters, index assignment `s[i] = x` (on slices and on `Vec`), and why the loop must restate a
slice's length.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E055` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| precondition not met: index in bounds for this access | at `s[i] = x` (or a read `s[i]`) the verifier does not know `i < s.len()` | inside a loop: restate the bound the `requires` gave, and the length (R2) |
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the end does not imply that clause | the invariant that supplies it: the length (R2), the written part, or the untouched part |
| invariant not satisfied at end of loop body | invariant + guard, then one pass of the body, do not give the invariant for `i + 1` | the write the body is missing (R1), or a stronger invariant |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the trees Verus writes `final(s)` as `mut_ref_future(old(s))`, `old(s)` as
`mut_ref_current(old(s))`, `s@[k]` as `….view().index(k)`, and a slice's length as
`length(…)` or `….view().len()`.

---

## Part 1 · `zero_prefix`

Statement: given `s: &mut [u64]` and `k <= s.len()`, set `s[0], …, s[k - 1]` to `0` and leave
`s[k], …` as they were. `final(s)` is `s` when the function returns, `old(s)` is `s` when it was
called, and `s@` is the slice's view as a `Seq<u64>`.

### Writing one entry

**R1 · `s[i] = x` on a `&mut [u64]`** changes the **context**: after the line, `s@` is the `s@`
from before it with entry `i` replaced by `x`, i.e. `….update(i, x)`. The length and every other
entry are unchanged. It also adds a **goal**: `i < s.len()`, reported as "index in bounds". In a
body, `s` is the current value and `old(s)` the value at entry; in `ensures`, `final(s)` is the
value at exit. The same line `v[i] = x` works on `v: &mut Vec<u64>` (W1). Placeholders:
`s: &mut [u64]` with `s.len() >= 2`.

| Experiment | Verifier |
|---|---|
| probe `assert(s@ == old(s)@);` | ✓ known |
| probe `s[2] = 7;` | ✗ precondition `s[2] = 7;` · ✗ postcondition `final(s)@ == old(s)@.update(1, 7),` |
| off R1 `s[1] = 7;` | ✗ postcondition `final(s)@ == old(s)@.update(1, 7),` |
| probe `assert(s.len() == old(s).len());` | ✓ known |
| probe `assert(s@[1] == 7);` | ✓ known |

The first probe sits above the write: nothing has changed yet, so `s` is still `old(s)`. The
second writes entry 2, which `s.len() >= 2` does not cover.

### A slice in a loop

**R2 · `s.len() == old(s).len()` in the invariant** changes the **context** inside the loop and
after it. A loop forgets every fact about `s` that its invariant does not restate, and that
includes the length, even though a slice can never change length. Without it, `s[i] = x` loses its
"index in bounds" goal and an `ensures` about the length fails. Placeholders: `s: &mut [u64]`,
every entry set to `1`.

| Experiment | Verifier |
|---|---|
| off R2 `s.len() == old(s).len(),` | ✗ precondition `s[i] = 1;` · ✗ postcondition `final(s).len() == old(s).len(),` |
| probe `assert(i < s.len());` | ✓ known |

The probe runs with the step in place: the range gives `i < old(s).len()`, and R2 turns that into
`i < s.len()`.

### Worked combinations

**W1 · R1 + R2 on a Vec:** `v[i] = 5` on `v: &mut Vec<u64>` for the entries from `k` on, keeping
the ones below `k`. The invariant restates the length (R2), says what the loop never touches, and
what it has written so far.

| Experiment | Verifier |
|---|---|
| off W1 `v.len() == old(v).len(),` | ✗ precondition `v[i] = 5;` · ✗ postcondition `final(v)@.len() == old(v)@.len(),` |
| off W1 `forall\|j: int\| 0 <= j < k ==> v@[j] == old(v)@[j],` | ✗ postcondition `forall\|j: int\| 0 <= j < k ==> final(v)@[j] == old(v)@[j],` · ✘ `(mut_ref_future(old(v))).view().index(j) == (mut_ref_current(old(v))).view().index(j)` |
| off W1 `forall\|j: int\| k <= j < i ==> v@[j] == 5,` | ✗ postcondition `forall\|j: int\| k <= j < old(v)@.len() ==> final(v)@[j] == 5,` · ✘ `(mut_ref_future(old(v))).view().index(j) == 5` |
| off W1 `v[i] = 5;` | ✗ invariant maintained `forall\|j: int\| k <= j < i ==> v@[j] == 5,` |

**W2 · R1 through a sub-slice:** `&mut v.as_mut_slice()[1..3]` lends entries 1 and 2 of a `Vec` as
a `&mut [u64]`. Calling `r1_write` on it writes its entry 1, which is entry 2 of `v`, and the
verifier tracks that back into `v@`.

| Experiment | Verifier |
|---|---|
| off W2 `r1_write(&mut v.as_mut_slice()[1..3]);` | ✗ postcondition `final(v)@ == old(v)@.update(2, 7),` |

The exercise is W1 turned around: zero the entries below `k` and keep the ones from `k` on. The
part not yet touched shrinks as `i` grows, so its range starts at `i`, not at a fixed bound.

## Traps

- **The loop forgets the slice's length** (R2). Rust never changes a slice's length, but the
  verifier only knows what the invariant says. Without `s.len() == old(s).len()` both the length
  clause and the last clause of the `ensures` fail.
- **`requires` are forgotten inside loops.** Restate `k <= s.len()` in the invariant, or `s[i] = 0`
  fails "index in bounds".
- **Say what the loop has not touched yet** (as in E025): entries from `i` on still equal
  `old(s)`'s. Without it the last `ensures` clause fails.
- **`set` is banned here.** With `use vstd::slice::SliceAdditionalExecFns;` a slice also has
  `s.set(i, x)`, the method form of E025's `v.set(i, x)`; it would verify too. The exercise
  practises index assignment `s[i] = x` (R1), so `BANNED: set` rules the method out.
- **No `swap` on slices at this pin:** `s.swap(i, j)` is "not supported", and so are `Vec::swap`
  and `std::mem::replace`. Swap with a temporary: `let t = s[i]; s[i] = s[j]; s[j] = t;`.
- **Disjoint pieces of one slice:** `let (a, b) = s.split_at_mut(m);` lends `s[0..m]` and `s[m..]`
  as two `&mut` slices; writes through them land in `s` (W2 shows the one-piece form).
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a mutable slice parameter | `fn f(s: &mut [u64])`; `s@` is a `Seq<u64>` | R1 |
| write entry `i` of a slice or a `Vec` | `s[i] = x;` (`s@` becomes `….update(i, x)`; needs `i < s.len()`) | R1 |
| relate exit and entry values | `final(s)@` and `old(s)@` in `ensures`; `s` and `old(s)` in a body | R1 |
| keep a slice's length through a loop | `invariant s.len() == old(s).len(),` | R2 |
| "the part the loop does not touch is unchanged" | `invariant forall\|j: int\| <that range> ==> v@[j] == old(v)@[j],` | W1 |
| write part of a `Vec` through a slice | `f(&mut v.as_mut_slice()[a..b]);` | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
