# H014 · Two-sum on a sorted Vec: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `while` loops and `for i in 0..n` loops
with invariants, `u64` and `usize`, `Vec` and its view `v@`, `spec fn`, `proof fn`, loop isolation (restate a `requires` in the
invariant). **New here:** `usize` underflow on `v.len() - 1`, two-pointer loops with `decreases`,
comparing a sum without computing it, `Option<(usize, usize)>` results with `match` in the ensures,
multi-triggers on two-index quantifiers, `assert forall … implies … by`, lemma calls in exec code.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H014` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at that return does not imply that clause; with a `match r` ensures, the arm of the returned value | an invariant or `assert` that supplies the missing fact (the window invariant for the final `None`) |
| invariant not satisfied at end of loop body | invariant + guard at the start of the body, then the body, do not give the invariant again | a step in the body (a lemma call, an early return), or a stronger invariant |
| possible arithmetic underflow/overflow | an exec `+ -` may leave its type's range: `v.len() - 1` on an empty Vec, `t - b` with `b > t`, `a + b` | an earlier branch that rules the bad case out (R1, R3) |
| precondition not satisfied | a call's `requires` is not known there: `v[i]` needs `i < v.len()`, a lemma needs its `requires` | the invariant that keeps the index in range (R2), or the restated fact |
| loop must have a decreases clause / decreases not satisfied at end of loop | the loop's termination measure is missing, or a pass does not make it smaller while keeping it `>= 0` | `decreases hi - lo` (R2) |
| assertion failed | the asserted fact is not known there; under `assert forall … by`, the block did not prove the body | the step that would supply it: often a term that wakes up a quantifier (R5) |
| trigger does not cover variable j | a `#[trigger]` set must mention every bound variable | mark both `s[i]` and `s[j]` (R5) |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the trees Verus writes `v.len()` as `spec_vec_len(v)` and `v[k]` as `v.view().index(k)`;
`old(v)` is `v` at the start of the function, and `tmp%` is a value Verus computed on the way.

---

## Part 1 · `two_sum`

Statement: `v` is sorted (`sorted(v@)`: `v[i] <= v[j]` for all `i < j`). Return `Some((i, j))` with
`i < j < v.len()` and `v[i] + v[j] == t` (in spec arithmetic, so no overflow there), or `None` when
no pair `i < j` sums to `t`. The scan uses two pointers, `lo` from the left and `hi` from the right,
in O(n). The milestones give the loop's window invariant `no_pair_outside` and the two lemmas that
keep it when a pointer moves.

### Setting up the pointers

**R1 · exec `n - 1` on `usize`** changes the **goal list**: it adds an underflow goal, `n - 1` must
not go below 0. For `v.len() - 1` that means handling the empty Vec first, with an early `return`;
after it, `v.len() >= 1` is known. Placeholders: `v: &Vec<u64>`, the last index `k: usize`.

| Experiment | Verifier |
|---|---|
| off R1 `return 0;` | ✗ overflow `let k: usize = v.len() - 1;` · ✘ `0 <= tmp% - 1` |
| probe `assert(v.len() >= 1);` | ✓ known |

The two `✘` lines in the tree are Verus checking both possible sizes of `usize` (32 and 64 bits).

**R2 · two pointers: `while lo < hi`, `invariant lo <= hi < n`, `decreases hi - lo`** change the
**goal list**. The invariant keeps both pointers valid indices; after the loop, the invariant and
the negated guard give `lo == hi`. A `while` loop must say why it stops: `decreases hi - lo` adds
the goal that every pass makes the gap smaller and keeps it `>= 0`. Moving one pointer inward by one
does both. Placeholders: `n: usize` with `n > 0`, the pointers `lo hi: usize`.

| Experiment | Verifier |
|---|---|
| off R2 `lo <= hi < n,` | ✗ postcondition `m < n,` |
| off R2 `decreases hi - lo,` | ✗ termination `while lo < hi` |
| probe `assert(lo == hi);` | ✓ known |

Without `decreases` the error is "loop must have a decreases clause", reported before anything else
is verified.

### Comparing with the target

**R3 · comparing a sum without computing it** changes the **goal list**: `a + b` on `u64` may overflow,
so it is never computed. Rule out `b > t` first; in the other branch `t - b` cannot underflow, and
`a <= t - b` (or `a == t - b`, `a < t - b`) says the same as `a + b <= t`. Each exec `-` adds an
underflow goal to the goal list, and the earlier branch discharges it. Placeholders: `a b t: u64`.

| Experiment | Verifier |
|---|---|
| probe `let bad: u64 = a + b;` | ✗ overflow `let bad: u64 = a + b;` · ✘ `a + b < 18446744073709551616` |
| off R3 `return false;` | ✗ overflow `a <= t - b` · ✘ `0 <= t - b` |

### Returning a pair

**R4 · `Option<(usize, usize)>` with `match r { Some((i, j)) => …, None => … }`** changes the **goal
list**: a `return Some((i, j))` must prove the `Some` arm at that `(i, j)`, the final `None` the
`None` arm. An early `return` inside a loop leaves the loop, so the invariant is not needed after it,
and on the pass that falls through the verifier knows the `if` was false. Placeholders:
`v: &Vec<u64>`, the found pair `(i, i + 1)`; `i` is the variable of a `for i in 0..v.len()` loop,
whose invariant holds at the top of each pass.

| Experiment | Verifier |
|---|---|
| off R4 `return Some((i, i + 1));` | ✗ invariant maintained `forall\|k: int\| 0 <= k < i && k + 1 < v.len() ==> #[trigger] v[k] != v[k + 1],` |
| probe `assert(i + 1 < v.len() ==> v[i as int] != v[i + 1]);` | ✓ known |

Without the return, a pass where the two entries are equal falls through, and "every pair scanned is
unequal" is no longer true.

### Quantifiers over two indices

**R5 · a multi-trigger `#[trigger] s[i] < #[trigger] s[j]`** changes what the **context** can use. A
`forall` is used through instances, and Verus makes an instance `(i, j)` only when every marked term
occurs, with those `i, j`, in what is known or asked at that point. With two marked terms, both
`s[i]` **and** `s[j]` must occur. In the guide `s[1]` occurs nowhere, so `rising(s)` (strictly
increasing) gives `s[0] < s[2]` but not the two steps through the middle, until a line mentions
`s[1]`. A trigger set must cover every bound variable: marking only `s[i]` is rejected.
Placeholders: `s: Seq<u64>` with `rising(s)` and `s.len() == 3`.

| Experiment | Verifier |
|---|---|
| probe `pub open spec fn rising1(s: Seq<u64>) -> bool { forall\|i: int, j: int\| 0 <= i < j < s.len() ==> #[trigger] s[i] < s[j] }` | ✗ rejected: trigger does not cover variable j |
| probe `assert(s[0] + 2 <= s[2]);` | ✗ assertion `assert(s[0] + 2 <= s[2]);` |
| off R5 `assert(s[0] < s[1]);` | ✗ postcondition `s[0] + 2 <= s[2],` |

In the exercise, `sorted` and `no_pair_outside` have the same two-term trigger. Inside the loop
`v[lo]` and `v[hi]` occur (the body reads them), which is why Verus can use `sorted` there by itself.

**R6 · `assert forall|i: int, j: int| P(i, j) implies Q(i, j) by { … }`** changes the **context**:
inside the block `i, j` are arbitrary and `P(i, j)` is known; the block proves `Q(i, j)`, and
afterwards `forall|i: int, j: int| P(i, j) ==> Q(i, j)` is known. The block is where the step for one
pair goes: here the middle term `s[m]` (R5), and in the milestones a case split
`if i == lo && j <= hi { … }`. Placeholders: `s: Seq<u64>` with `rising(s)`, a middle index `m`.

| Experiment | Verifier |
|---|---|
| probe `assert(i < m);` | ✓ known |
| off R6 `assert(s[i] < s[m]);` | ✗ assertion `assert forall\|i: int, j: int\| 0 <= i < m < j < s.len() implies` |

**R7 · `proof { l(x); }` in exec code** changes the **context**: the `requires` of the `proof fn l`
at `x` become a goal at the call, and its `ensures` at `x` become known after it. Placeholders:
`v: &Vec<u64>` with `rising(v@)` and `v.len() == 3`, the lemma `r5_middle`.

| Experiment | Verifier |
|---|---|
| off R7 `r5_middle(v@);` | ✗ postcondition `d >= 2,` |

### Worked combination

**W1 · R1 + R2 + R4:** two pointers moving inward look for a mirror pair `i < j`,
`i + j + 1 == v.len()`, with `v[i] != v[j]` (a palindrome check). The invariant is a **window**:
every index outside `[lo, hi]` has been checked against its mirror, and `lo + hi + 1 == v.len()`
ties the pointers together. When the loop stops the window holds at most the middle index, which is
its own mirror, so the window invariant is the `None` arm. Both pointers move on each pass, so the
measure is `hi - lo + 1`: with `hi - lo`, a pass from `hi == lo + 1` would end at `-1`.

| Experiment | Verifier |
|---|---|
| off W1 `return None;` | ✗ overflow `let mut hi: usize = v.len() - 1;` · ✘ `0 <= tmp% - 1` |
| off W1 `lo + hi + 1 == v.len(),` | ✗ precondition `if v[lo] != v[hi] {` · ✗ postcondition `return Some((lo, hi));` |
| off W1 `forall\|k: int\| 0 <= k < v.len() && (k < lo \|\| k > hi) ==> #[trigger] v[k] == v[v.len() - 1 - k],` | ✗ postcondition `None => forall\|k: int\| 0 <= k < v.len() ==> #[trigger] v[k] == v[v.len() - 1 - k],` · ✘ `old(v).view().index(k) == old(v).view().index(spec_vec_len(old(v)) - 1 - k)` |
| off W1 `return Some((lo, hi));` | ✗ invariant maintained `forall\|k: int\| 0 <= k < v.len() && (k < lo \|\| k > hi) ==> #[trigger] v[k] == v[v.len() - 1 - k],` |

The exercise has W1's shape: the empty check, two pointers, a window invariant (there over pairs:
`no_pair_outside`), and an early `return Some(…)`. It moves one pointer per pass, chosen by the R3
comparison, and keeps the window by the reason the milestones state.

## Traps

- **`v[lo] + v[hi]` can overflow `u64`** (R3). Check `v[hi] <= t` first (`b > t` means the sum is too
  big), then compare `v[lo]` with `t - v[hi]`.
- **`v.len() - 1` underflows on an empty Vec** (R1). Return `None` before setting `hi`.
- **`requires` are forgotten inside loops.** Restate `sorted(v@)` in the invariant; without it the
  window invariant cannot be kept, and the lemma calls' preconditions fail.
- **The final `None` needs the window invariant.** After the loop `lo == hi`, so no pair lies inside
  `[lo, hi]`, and `no_pair_outside(v@, t, lo, hi)` says every pair misses `t`.
- **Both terms of a multi-trigger must occur** (R5). If a pair fact you need is not used, mention the
  missing term in an `assert` (`assert(s[j] <= s[hi]);`).
- **Redundant is not wrong.** In this exercise Verus proves the milestone lemmas with empty bodies,
  and the loop without the lemma calls, because every term it needs is already present. The calls
  and the `assert forall` proofs still state the argument, and stay correct if the context changes.
- **`decreases` must stay `>= 0` after the pass.** Moving one pointer per pass, `hi - lo` works; moving
  both (W1) needs `hi - lo + 1`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| an index `v.len() - 1` that cannot underflow | `if v.len() == 0 { return None; }` first | R1 |
| two pointers moving inward | `while lo < hi invariant lo <= hi < v.len(), … decreases hi - lo` | R2 |
| `a + b == t` without overflow | `if b > t { … } else if a == t - b { … }` | R3 |
| return a found pair | `return Some((lo, hi));` against `ensures match r { Some((i, j)) => …, None => … }` | R4 |
| a two-index quantifier Verus can use | `forall\|i: int, j: int\| … ==> #[trigger] s[i] + #[trigger] s[j] != t` | R5 |
| wake up a pair fact | mention the missing term: `assert(s[j] <= s[hi]);` | R5 |
| prove a two-index `forall` | `assert forall\|i: int, j: int\| P(i, j) implies Q(i, j) by { if … { assert(…); } }` | R6 |
| use a lemma in exec code | `proof { lemma_drop_lo(v@, t, lo as int, hi as int); }` | R7 |
| "every pair outside the window is ruled out" | `invariant no_pair_outside(v@, t, lo as int, hi as int)` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
