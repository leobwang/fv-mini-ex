# M041 · Longest plateau: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `for` loops with invariants, loop
isolation (the `requires` are not known inside a loop), `Vec` and its view `v@`, `spec fn`,
`proof fn` (as in M037). **New here:** witnesses for `exists`, ghost variables and `proof { … }`
blocks, optimality invariants over the scanned part, the current-block invariant, and boundary
facts that rule out candidates.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M041` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied, on an `exists` clause; the tree shows `(exists \|i\| …) ✘` | the verifier found no witness: no known fact mentions `P(w)` for a concrete `w` | keep the witness in a ghost variable and state `P(w)` in the invariant (R1, R2) |
| postcondition not satisfied, on a `forall` clause | at the end, the context does not cover every candidate | an optimality invariant over the scanned part (R3) |
| invariant not satisfied at end of loop body | invariant + guard at the start of the body, then the body, do not give the invariant for `k + 1` | a missing update (a ghost variable not moved, R2) or a missing invariant (R4, R5) |
| invariant not satisfied before loop | the invariant is false at the start | fix the start values (`best = 1`, `start = 0`, `bi = 0`) or start the loop at `k = 1` |
| possible arithmetic underflow/overflow | an exec `+ - *` may leave its type's range | a bound in the invariant, here `start < k` for `k + 1 - start` |
| assertion failed | the asserted fact is not known there | the step that would supply it |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |
| note: automatically chose triggers for this expression … low confidence | information about a `forall`, not an error; only the `verification results:: N verified, M errors` line counts | nothing; `#![auto]` on the `forall` silences it |

In the trees Verus writes `v.len()` as `spec_vec_len(v)` and `v[k]` as `v.view().index(k)`;
`old(v)` is `v` at the start of the function.

---

## Part 1 · `longest_plateau`

Statement: `v` is non-empty; return the length `r` of the longest block of equal adjacent elements.
`is_run(s, i, len)` says that the `len >= 1` elements `s[i], …, s[i + len - 1]` lie inside `s` and
all equal `s[i]`. The spec asks for both halves of an optimality claim: some run has length `r`
(`exists`), and no run is longer (`forall`).

### The exists half: a witness

**R1 · a witness for `exists`** changes the **context**. To prove `exists|i: int| P(i)` the
verifier must find a term `P(w)` that it already knows, or that an assertion mentions. It does not
search for the value of `i` by itself. `assert(P(w));` for a concrete `w` puts that term in the
context, and the `exists` follows. Placeholders: `s: Seq<i64>` with `s.len() == 3` and
`s[1] < s[2]`, the guide's `ascent(s, i)` ("`s[i] < s[i + 1]`").

| Experiment | Verifier |
|---|---|
| probe `assert(exists\|i: int\| ascent(s, i));` | ✗ unknown |
| off R1 `assert(ascent(s, 1));` | ✗ postcondition `exists\|i: int\| ascent(s, i),` |

The probe sits before the step: there the `exists` is not known, though it is true.

**R2 · a ghost variable** changes the **context**. `let ghost mut w: int = 0;` is a variable that
exists only for the proof: an `int`, never compiled. Exec code changes it only inside a
`proof { w = …; }` block. A loop keeps the witness of an `exists` in it: the invariant states
`P(w)`, and whenever the exec code changes what `P` is about, the proof block moves `w` to match.
At the end `P(w)` is a known term, so R1 applies with no extra step. Placeholders: `v: &Vec<i64>`
(non-empty), the result `m` (the smallest element), the ghost index `w`.

| Experiment | Verifier |
|---|---|
| off R2 `v[w] == m,` | ✗ postcondition `exists\|i: int\| 0 <= i < v.len() && v[i] == m,` |
| off R2 `proof { w = i as int; }` | ✗ invariant maintained `v[w] == m,` |
| probe `assert(v[w] == m);` | ✓ known |

### The forall half: optimality so far

**R3 · an optimality invariant** changes the **goal list**. To end with "no candidate beats
`best`", the loop keeps "no candidate **inside the scanned part** beats `best`", where *inside* is a
bound on where the candidate ends. At the end the scanned part is everything, and the invariant is
the postcondition. In the guide a candidate is one position `j`, inside when `j < i`. A candidate
with a start `i` and a length `len` covers `i .. i + len - 1`, so it is inside the first `k`
elements when `i + len <= k`: a bound on `i` alone would include candidates that reach past `k`,
which the loop has not seen. Placeholders: `v: &Vec<i64>` (non-empty), the result `m` (the
largest element).

| Experiment | Verifier |
|---|---|
| off R3 `forall\|j: int\| 0 <= j < i ==> v[j] <= m,` | ✗ postcondition `forall\|i: int\| 0 <= i < v.len() ==> v[i] <= m,` |
| probe `assert(v[i as int] <= m);` | ✗ unknown |

The probe sits at the top of the body: `v[i]` is not scanned yet, so nothing is known about it.
The `if` that follows is what extends the invariant to `j = i`.

### The current run and its boundary

**R4 · the current-block invariant** changes the **goal list**. A variable `s` marks where the
current block starts; the invariant says the block `s .. i - 1` has the property
(`forall|j: int| s <= j < i ==> …`), and the body **resets** `s` when an element breaks it. A
second invariant records why the block starts at `s` and not earlier: the **boundary** fact about
the element just before `s`, guarded by `s > 0`. Placeholders: `v: &Vec<i64>`, the start `s: usize`
of the last block of positive values, the guide's `positive(s, lo, hi)` ("every element in
`lo .. hi - 1` is `> 0`").

| Experiment | Verifier |
|---|---|
| off R4 `forall\|j: int\| s <= j < i ==> v[j] > 0,` | ✗ postcondition `positive(v@, s as int, v.len() as int),` · ✘ `old(v).view().index(k) > 0` |
| off R4 `s > 0 ==> v[s - 1] <= 0,` | ✗ postcondition `s > 0 ==> v[s - 1] <= 0,` · ✘ `old(v).view().index(s - 1) <= 0` |

**R5 · a boundary fact** changes the **context**: it rules out every candidate that crosses it.
With `s[m - 1] <= 0` known, no positive block contains position `m - 1`, so a block that ends at
`hi >= m` starts at `m` or later. The verifier gets this alone once the boundary fact is known:
the fact mentions the term `s[m - 1]`, and that term makes it use the block's `forall` at
`k = m - 1`. In the exercise the boundary is "`v[start - 1]` and `v[start]` differ": a run that
contains both positions would make them equal. Placeholders: `s: Seq<i64>`, `0 < m <= hi <= s.len()`.

| Experiment | Verifier |
|---|---|
| off R5 `s[m - 1] <= 0,` | ✗ postcondition `forall\|lo: int\| positive(s, lo, hi) ==> m <= lo,` |
| probe `assert(!positive(s, m - 1, hi));` | ✓ known |

### Worked combinations

**W1 · R2 + R3:** the minimum of `v`, with both halves of an optimality spec. `m` occurs in `v`
(the `exists`, kept by the ghost index `w`), and no element is smaller (the `forall`, kept for the
scanned part).

| Experiment | Verifier |
|---|---|
| off W1 `v[w] == m,` | ✗ postcondition `exists\|i: int\| 0 <= i < v.len() && v[i] == m,` |
| off W1 `forall\|j: int\| 0 <= j < i ==> m <= v[j],` | ✗ postcondition `forall\|i: int\| 0 <= i < v.len() ==> m <= v[i],` · ✘ `m <= old(v).view().index(i)` |
| off W1 `proof { w = i as int; }` | ✗ invariant maintained `v[w] == m,` |

**W2 · R4 + R5:** the longest positive block that ends at the end of `v`. The loop is R4's; the
postcondition now also says no positive block ending at `v.len()` starts before `s`. After the
loop the boundary invariant rules out every such longer block (R5). Without the boundary the
block itself is still positive, but its optimality fails.

| Experiment | Verifier |
|---|---|
| off W2 `forall\|j: int\| s <= j < i ==> v[j] > 0,` | ✗ postcondition `positive(v@, s as int, v.len() as int),` |
| off W2 `s > 0 ==> v[s - 1] <= 0,` | ✗ postcondition `forall\|lo: int\| positive(v@, lo, v.len() as int) ==> s <= lo,` · ✘ `s <= lo` |

The exercise combines the two: W1's witness and optimality invariants, over runs instead of
positions, and W2's current block and boundary, which keep the optimality invariant true when the
scanned part grows by one element.

## Traps

- **A run that ends at `k` and starts before `start` would contain both `v[start - 1]` and
  `v[start]`.** Those differ, so no such run exists; the boundary invariant
  `start > 0 ==> v[start - 1] != v[start as int]` is what lets the optimality invariant survive one
  more element (R5). Without it: "invariant not satisfied at end of loop body".
- **The loop variable starts at 1.** `v[0]` alone is a run, so start with `best = 1`, `start = 0`
  and `bi = 0`, and loop `for k in 1..n`: then every invariant holds at `k = 1`.
- **An `exists` needs a witness** (R1). Keep it in a ghost variable and move it whenever `best`
  changes (R2); forgetting the `proof { bi = start as int; }` breaks the witness invariant.
- **A ghost variable changes only in a `proof { … }` block.** It is an `int`, so `start as int`.
- **Restrict the optimality invariant by where a run ends** (`i + len <= k`), not where it starts:
  a run starting before `k` may still continue past it (R3).
- **`k + 1 - start` is `usize` subtraction.** Keep `start < k` in the invariant, or Verus reports
  "possible arithmetic underflow/overflow".
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| prove `exists\|i\| P(i)` | make `P(w)` known for a concrete `w`: `assert(P(w));` or an invariant | R1 |
| remember the witness across a loop | `let ghost mut w: int = 0;` … `proof { w = i as int; }`, `invariant P(w)` | R2 |
| "no candidate beats `best`" at the end | `invariant forall\|…\| candidate ends inside the first k ==> score <= best` | R3 |
| the current block | `invariant forall\|j: int\| start <= j < k ==> …`, reset `start` in the body | R4 |
| why the block cannot reach further left | `invariant start > 0 ==> <boundary fact about v[start - 1]>` | R4 R5 |
| rule out candidates crossing a boundary | have the boundary fact known; it mentions the term that triggers the block's `forall` | R5 |
| state the maintenance argument explicitly (optional) | `assert forall\|i, len\| … implies … by { … }` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
