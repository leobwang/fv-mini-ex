# E013 · All below a bound: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `while` loops with invariants, `u64`,
`Vec` and indexing `v[i]`. **New here:** `forall` over a mathematical `int` index, `for` loops
with a "scanned so far is fine" invariant, and `return` from inside a loop.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E013` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | at that return (`at the end of the function body`, or a `return` the error points to) the verifier's knowledge does not imply the clause | an invariant that carries the missing fact out of the loop (R2) |
| invariant not satisfied at end of loop body | invariant + range at the start of the pass, then the body, do not give the invariant for `i + 1` | leave the loop early on the bad case (R3), or strengthen the invariant |
| possible arithmetic underflow/overflow | an exec `+ - *` may leave its type's range | a fact that bounds the operands: a `requires` (R1) or an invariant |
| assertion failed | the asserted fact is not known there | the step that would supply it |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |
| note: automatically chose triggers for this expression … low confidence | information about a `forall`, not an error; only the `verification results:: N verified, M errors` line counts | nothing; `#![auto]` on the `forall` silences it |

In the trees Verus writes `v.len()` as `spec_vec_len(v)` and `v[k]` as `v.view().index(k)`.
`old(x)` is any parameter `x` as it was on entry to the function (`old(v)`, and also `old(b)` for the
by-value `b: u64`). `tmp%%` (written `tmp%` in the rows below) stands for a subexpression, and a
chained comparison `a <= i < n` is printed as `let tmp%% = a in let tmp%% = i in let tmp%% = n in
tmp%% <= tmp%% && tmp%% < tmp%% ==> …`: each bound gets a `let` name before the two comparisons.

---

## Part 1 · `all_below`

Statement: given `v: &Vec<u64>` and `b: u64`, return `true` exactly when every element of `v` is
strictly below `b`. The postcondition is `r == (forall …)`, so it rules out both wrong answers:
`true` when some element is too big, and `false` when none is.

### Saying "at every index"

**R1 · `forall|i: int| 0 <= i < v.len() ==> P(v[i])`** is a spec formula: "`P` holds at every
index of `v`". The bound variable `i` ranges over the mathematical integers, so the range
`0 <= i < v.len()` is part of the formula, and in spec code `v[i]` takes that `int` index. As a
`requires` it changes the **context**: the verifier may use `P` at any index it can show is in
range, and nowhere else. Placeholders: `v: &Vec<u64>` with `v.len() >= 2`, `P(x)` is `x < 100`.

| Experiment | Verifier |
|---|---|
| off R1 `forall\|i: int\| 0 <= i < v.len() ==> v[i] < 100,` | ✗ overflow `v[0] + v[1]` · ✗ postcondition `r < 200,` · ✘ `tmp% + tmp% < 18446744073709551616` |
| probe `assert(v[1] < 100);` | ✓ known |
| probe `assert(v[2] < 100);` | ✗ unknown |
| probe `assert(forall\|i: int\| 0 <= i < v.len() ==> v[i] < 200);` | ✓ known |

The second probe fails because `v.len() >= 2` does not put index 2 in range. The third shows that
a `forall` with a weaker `P` (`< 200`) follows from one with a stronger `P` (`< 100`).

### The loop

**R2 · a `for` loop with the invariant `forall|j: int| 0 <= j < i ==> P(j)`** ("every index
scanned so far is fine") changes the **goal list**. The invariant holds at `i = 0`, because the
range `0 <= j < 0` is empty. One pass of the body must extend it from `i` to `i + 1`. After the
loop it holds at `i = v.len()`, and then it *is* the `forall` over all of `v`. Without it the
verifier knows nothing after the loop about the elements the loop looked at. The `for i in
0..v.len()` loop adds the rest by itself: the range `0 <= i < v.len()` inside the body (no
`i <= v.len()` invariant to write), the invariant at `i = v.len()` after the loop, and the
termination argument (no `decreases`). Placeholders:
`v: &Vec<u64>`, a running maximum `m: u64`.

| Experiment | Verifier |
|---|---|
| off R2 `forall\|j: int\| 0 <= j < i ==> v[j] <= m,` | ✗ postcondition `forall\|k: int\| 0 <= k < v.len() ==> v[k] <= m,` |
| probe `assert(i < v.len());` | ✓ known |
| probe `assert(forall\|j: int\| 0 <= j < i + 1 ==> v[j] <= m);` | ✗ unknown |
| probe `assert(forall\|j: int\| 0 <= j < v.len() ==> v[j] <= m);` | ✓ known |

The second probe sits at the top of the body: index `i` is not checked yet, so the longer range is
not known. The `if` that follows is what extends it. The last probe sits after the loop, where the
invariant holds with `i` replaced by `v.len()`.

### Leaving early

**R3 · `return e;` inside a loop body** changes the **goal list**. It leaves the loop and the
function at once, so the postcondition becomes a goal right there, proved from what is known at
that point: the invariant, the range of `i`, and the `if` condition that led to the `return`. The
rest of the pass, and the invariant for `i + 1`, need not hold on that path. Placeholders:
`v: &Vec<u64>`, a running total `t: u64` capped at `1000`.

| Experiment | Verifier |
|---|---|
| probe `assert(t <= 1000);` | ✓ known |
| off R3 `return t;` | ✗ overflow `t = t + v[i];` · ✗ invariant maintained `t <= 1000,` · ✘ `tmp% + tmp% < 18446744073709551616` |

Without the `return`, the pass goes on to add an element that is too big: the sum may overflow and
the cap is lost.

The exercise uses all three: R2's loop and invariant shape over R1's `forall`, and R3's
`return false` for the first element that is not below `b`.

## Traps

- **The range is part of the `forall`.** `forall|i: int| v[i] < b` without `0 <= i < v.len()`
  talks about indices outside `v` too, where `v[i]` is some unspecified value; it is a different
  statement from the postcondition's.
- **The invariant's range is half-open,** `0 <= j < i`: index `i` itself is checked in the current
  pass, not yet covered.
- **`return false` needs no extra step.** The postcondition there asks for an index whose element
  is not below `b`; the `if` condition mentions `v[i]`, so the verifier uses `i` as that index by
  itself.
- **`i` exists only inside the loop.** After the loop, the invariant is known with `i` replaced by
  `v.len()`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| "`P` at every index of `v`" | `forall\|i: int\| 0 <= i < v.len() ==> P(v[i])` | R1 |
| a loop over the indices of `v` | `for i in 0..v.len() invariant … { … }` | R2 |
| "every index scanned so far is fine" | `invariant forall\|j: int\| 0 <= j < i ==> P(v[j]),` | R2 |
| stop as soon as the answer is known | `if … { return e; }` inside the loop | R3 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
