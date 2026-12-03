# E025 · Clamp all in place: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `for` loops with invariants, `u64`,
`Vec` and its view `v@`. **New here:** `&mut Vec` parameters with `old(v)` and `final(v)`,
`v.set(i, x)`, why a loop must restate a `Vec`'s length, and an invariant for the part the loop
has not touched yet.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E025` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| precondition not satisfied (at `v.set(i, x)` or a read `v[i]`) | the verifier does not know `i < v.len()` there | inside a loop: keep the length in the invariant (R2) |
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the end does not imply that clause | the invariant that supplies it: the length (R2), the finished part, or the untouched part (R3) |
| invariant not satisfied at end of loop body | invariant + guard, then one pass of the body, do not give the invariant for `i + 1` | the write the body is missing (R1), or the untouched part (R3), which says what `v[i]` still is |
| assertion failed | the asserted fact is not known there | the invariant or step that would supply it |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |
| note: automatically chose triggers for this expression … low confidence | information about a `forall`, not an error; only the `verification results:: N verified, M errors` line counts | nothing; `#![auto]` on the `forall` silences it |

In the trees Verus writes `final(v)` as `mut_ref_future(old(v))`, `old(v)` as
`mut_ref_current(old(v))`, `v[k]` as `….view().index(k)`, and `v.len()` as `spec_vec_len(…)`.

---

## Part 1 · `clamp_all`

Statement: given `v: &mut Vec<u64>` and a bound `hi`, replace every entry greater than `hi` by
`hi` and leave the others as they were. `old(v)` is `v` when the function was called, `final(v)`
is `v` when it returns; the length stays the same.

### Writing one entry

**R1 · `v.set(i, x)` on a `&mut Vec<u64>`** changes the **context**: after the line, `v@` is the
`v@` from before it with entry `i` replaced by `x`, i.e. `….update(i, x)`. The length and every
other entry are unchanged. It also adds a **goal**: `i < v.len()`, `set`'s precondition. In a
body, `v` is the current value and `old(v)` the value at entry; in `ensures`, `final(v)` is the
value at exit. Placeholders: `v: &mut Vec<u64>` with `v.len() >= 3`.

| Experiment | Verifier |
|---|---|
| probe `assert(v@ == old(v)@);` | ✓ known |
| probe `v.set(3, 0);` | ✗ precondition `v.set(3, 0);` · ✗ postcondition `final(v)@ == old(v)@.update(2, 0),` |
| off R1 `v.set(2, 0);` | ✗ postcondition `final(v)@ == old(v)@.update(2, 0),` |
| probe `assert(v.len() == old(v).len());` | ✓ known |
| probe `assert(v[2] == 0);` | ✓ known |

The first probe sits above the write: nothing has changed yet, so `v` is still `old(v)`. The
second writes entry 3, which `v.len() >= 3` does not cover.

### A `Vec` in a loop

**R2 · `v.len() == n` in the invariant**, with `n = v.len()` taken before the loop, changes the
**context** inside the loop and after it. A loop forgets every fact about `v` that its invariant
does not restate, and that includes the length, even though `set` never changes it. Without it,
`v.set(i, x)` loses its precondition and an `ensures` about the length fails. Inside the loop
even `n == old(v).len()` is forgotten (loop isolation); after the loop, facts from before it are
known again. Placeholders: `v: &mut Vec<u64>`, every entry set to `7`.

| Experiment | Verifier |
|---|---|
| off R2 `v.len() == n,` | ✗ precondition `v.set(i, 7);` · ✗ invariant maintained `forall\|j: int\| 0 <= j < i ==> v[j] == 7,` · ✗ postcondition `final(v)@.len() == old(v)@.len(),` |
| probe `assert(n == old(v).len());` | ✗ unknown |
| probe `assert(i < v.len());` | ✓ known |
| probe `assert(old(v).len() == n);` | ✓ known |

The first two probes are inside the loop, with the step in place: `n == old(v).len()` is not
known there, but `i < n` (the range) and `v.len() == n` (R2) give `i < v.len()`. The last probe is
after the loop.

### The part not yet touched

**R3 · `forall|j: int| i <= j < n ==> v[j] == old(v)[j]` in the invariant** changes the
**context** in the body: entry `i` has not been written yet, so `v[i]` is still `old(v)[i]`, and
whatever the body computes from `v[i]` (or leaves alone) is a fact about `old(v)[i]`. Without it the
loop knows nothing about the entries it has not reached, and the finished part cannot grow by one.
Placeholders: `v: &mut Vec<u64>`, every entry halved.

| Experiment | Verifier |
|---|---|
| off R3 `forall\|j: int\| i <= j < n ==> v[j] == old(v)[j],` | ✗ invariant maintained `forall\|j: int\| 0 <= j < i ==> v[j] == old(v)[j] / 2,` |
| probe `assert(v[i as int] == old(v)[i as int]);` | ✓ known |

### Worked combinations

**W1 · R1 + R2 + R3 with a write on some passes only:** zero the entries at even indices. The
finished part says, with an `if`, what each finished entry is: `0` or the old value. On a pass
that writes nothing, the untouched part (R3) is what shows entry `i` is right.

| Experiment | Verifier |
|---|---|
| off W1 `forall\|j: int\| 0 <= j < i ==> v[j] == if j % 2 == 0 { 0 } else { old(v)[j] },` | ✗ postcondition `forall\|j: int\| 0 <= j < old(v).len() ==> final(v)[j] == if j % 2 == 0 { 0 } else { old(v)[j] },` · ✘ `(mut_ref_future(old(v))).view().index(j) == if j % 2 == 0 { 0 } else { (mut_ref_current(old(v))).view().index(j) }` |
| off W1 `forall\|j: int\| i <= j < n ==> v[j] == old(v)[j],` | ✗ invariant maintained `forall\|j: int\| 0 <= j < i ==> v[j] == if j % 2 == 0 { 0 } else { old(v)[j] },` |
| off W1 `v.set(i, 0);` | ✗ invariant maintained `forall\|j: int\| 0 <= j < i ==> v[j] == if j % 2 == 0 { 0 } else { old(v)[j] },` |

The exercise has W1's shape, with the condition on the old value instead of on the index.

## Traps

- **Say what the loop has NOT touched yet** as well as what it has (R3). Without the untouched
  part the finished part is "not satisfied at end of loop body", although the code is right.
- **The loop forgets the `Vec`'s length** (R2). `set` never changes it, but the verifier only
  knows what the invariant says: without `v.len() == n` both `v[i]` and `v.set(i, hi)` fail their
  precondition, and the length clause of the `ensures` fails.
- **`old(v)` vs `v` vs `final(v)`.** In the body and the invariant, `v` is the current value and
  `old(v)` the value at entry (no write changes it). In `ensures`, `final(v)` is the value at exit.
  The invariant compares `v` with `old(v)`, never with `final(v)`.
- **`v[j]` in an invariant needs `j: int`**: the bound variable of the `forall` is an `int`, and in
  a probe a bare `i` is a `usize`, so write `v[i as int]`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| write entry `i` of a `&mut Vec` | `v.set(i, x);` (`v@` becomes `….update(i, x)`; needs `i < v.len()`) | R1 |
| relate exit and entry values | `final(v)` and `old(v)` in `ensures`; `v` and `old(v)` in a body | R1 |
| keep a `Vec`'s length through a loop | `let n = v.len();` then `invariant v.len() == n,` | R2 |
| "the part the loop has not reached is unchanged" | `invariant forall\|j: int\| i <= j < n ==> v[j] == old(v)[j],` | R3 |
| "each finished entry is right", when only some are written | `invariant forall\|j: int\| 0 <= j < i ==> v[j] == if … { … } else { old(v)[j] },` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
