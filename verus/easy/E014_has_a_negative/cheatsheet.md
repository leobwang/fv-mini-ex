# E014 · Has a negative: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `for` loops with invariants, `Vec` and its
view `v@`, `forall`, `proof fn`. **New here:** proving an `exists` (the witness), and a scan that
returns from inside the loop.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E014` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under the `ensures` clause) | at that return, what the verifier knows does not imply the clause | an invariant (R2), or a witness for an `exists` (R1) |
| assertion failed | the asserted fact is not known there; for an `exists`, often no witness in sight | an `assert` that mentions the witness (R1) |
| invariant not satisfied at end of loop body | invariant + guard, then one pass of the body, do not give the invariant for `i + 1` | return (or otherwise handle) the case that breaks it, or strengthen the invariant |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the trees Verus writes `v.len()` as `spec_vec_len(v)` and `v[k]` as `v.view().index(k)`.
`old(x)` is `x` at the start of the function; for parameters that are not `&mut` (here `v` and `t`)
it is just `x`. The `let tmp%% = … in` parts are Verus's names for the pieces of a chained
comparison `0 <= i < n`; ignore them. A `r == (exists …)` clause is split into its two directions,
`r ==> (exists …)` and `(exists …) ==> r`.

---

## Part 1 · `has_neg`

Statement: return `true` exactly when some index `i` with `0 <= i < v.len()` has `v[i] < 0`.

### Proving an `exists`

**R1 · `exists|k: int| 0 <= k < n && P(k)`**, for a bound `n` and a property `P` of an index (in
the exercise `P(k)` is `v[k] < 0`), changes the **goal**: to prove it, the verifier needs a
**witness**, a concrete index `w` with `0 <= w < n && P(w)`. It does not search all integers; it
only tries terms that already appear in what it knows (here, some `s[w]`). An `assert` that mentions
`s[w]` puts the witness in front of it. Under `exists` the range and the property are joined with
`&&`; under `forall`, with `==>`. Placeholders: `s: Seq<int>` of length 5 with `s[k] == k - 2`.

| Experiment | Verifier |
|---|---|
| probe `assert(exists\|k: int\| 0 <= k < s.len() && s[k] < 0);` | ✗ unknown |
| off R1 `assert(s[0] < 0);` | ✗ postcondition `exists\|k: int\| 0 <= k < s.len() && s[k] < 0` |

### The scan

**R2 · an early `return` and the invariant `forall|j: int| 0 <= j < i ==> !P(j)`** (a **hit** is an
index `j` with `P(j)`, as in R1) change the **goal list**. A `return` inside the loop is checked against the `ensures` right there, with what is
known at that point: the invariant, `0 <= i < v.len()`, and the test just made. That test mentions
`v[i]`, so it is also a witness for an `exists` (R1). The code after the loop runs only when no pass
returned; it sees the invariant at `i = v.len()`: no hit anywhere in the Vec, so no index can be a
witness either. Placeholders: `v: &Vec<u32>`, a threshold `t: u32`, the result `r: usize`, the
index of the first element above `t` (or `v.len()`).

| Experiment | Verifier |
|---|---|
| off R2 `forall\|j: int\| 0 <= j < i ==> v[j] <= t,` | ✗ postcondition `forall\|j: int\| 0 <= j < r ==> v[j] <= t` · ✘ `old(v).view().index(j) <= old(t)` |
| probe `assert(exists\|k: int\| 0 <= k < v.len() && v[k] > t);` | ✓ known |
| probe `assert(!(exists\|k: int\| 0 <= k < v.len() && v[k] > t));` | ✓ known |

Without the invariant the clause fails at both returns, `return i;` and the final `v.len()`: the
verifier forgets what it learned about the scanned elements. The first probe sits right after the
test `v[i] > t`: the witness `v[i]` is in sight. The second sits after the loop: the invariant at
`i = v.len()` rules out every index.

### Worked combinations

**W1 · R2 + R1, the dual:** `r == (forall|k: int| 0 <= k < v.len() ==> v[k] <= t)`, "every element
is at most `t`". The first hit `v[i] > t` refutes the `forall`, and the test mentions `v[i]`, the
witness against it (R1), so `return false` right after the test is proved with no help. The final
`return true` needs the scan's invariant (R2). Placeholders as in R2; `r: bool`.

| Experiment | Verifier |
|---|---|
| off W1 `forall\|j: int\| 0 <= j < i ==> v[j] <= t,` | ✗ postcondition `r == (forall\|k: int\| 0 <= k < v.len() ==> v[k] <= t),` · ✘ `old(v).view().index(k) <= old(t)` |
| probe `assert(!(forall\|k: int\| 0 <= k < v.len() ==> v[k] <= t));` | ✓ known |

Without the invariant only the final `true` fails, and in the tree only the direction
`r ==> (forall …)` gets a ✘: the early `return false` is already proved by its witness. The probe
sits right after the test: the `forall` is known to be false there.

The exercise is W1 turned around: an `exists` instead of a `forall`, `return true` at the first hit
(its witness is the test's `v[i]`, R1), and the scan's invariant for the final `return false` (R2).

## Traps

- **`&&` under `exists`, `==>` under `forall`.** `exists|i: int| 0 <= i < v.len() ==> v[i] < 0` is
  always true: the body holds for `i = -1` (`false ==> anything`), so it says nothing about `v`.
- **An `exists` needs a witness in sight** (R1). Return `true` right after the test `v[i] < 0`: the
  test mentions `v[i]`. A flag returned after the loop would need an invariant that carries the
  witness (`found ==> exists …`); the early return avoids that.
- **Returning `false` needs the invariant** (R2). Without "no negative so far" the verifier knows
  nothing about the scanned elements after the loop.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| "some index in range has property P" | `exists\|k: int\| 0 <= k < n && P(k)` | R1 |
| prove an `exists` | an `assert` (or test) that mentions the witness, e.g. `assert(s[0] < 0);` | R1 |
| "no hit in the scanned part" | `invariant forall\|j: int\| 0 <= j < i ==> !P(j)` | R2 |
| stop at the first hit | `if P(i) { return …; }` inside the loop | R2 |
| "every index has property P", stop at the first counterexample | `if !P(i) { return false; }` in the loop, `true` after it | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
