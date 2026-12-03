# M034 · Palindrome check: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `while` and `for` loops with invariants,
`usize`/`u8`/`u32`, `Vec` and its view `v@`, `Seq`, `spec fn`, `proof fn`, `assert forall`.
**New here:** `decreases` on a loop that counts up, the mirror index `n - 1 - i` on `usize`, a cached
length across a loop, `#[trigger]`, mentioning the mirror term so a forall fires there, and
`return false` for the `false` side of a `<==>` postcondition.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M034` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause, `at this exit` under a `return`) | what the verifier knows at that exit does not imply that clause | an invariant or `assert` that supplies the missing fact |
| precondition not satisfied (on `v[i]`) | the verifier does not know `i < v.len()` there | the fact in the invariant, e.g. the cached length `n == v.len()` (R3) |
| possible arithmetic underflow/overflow (on `n - 1 - i`) | an exec `-` on `usize` may go below 0 | a guard or `requires` giving `i < n` first (R2) |
| invariant not satisfied at end of loop body | invariant + guard at the start of the body, then the body, do not give the invariant for `i + 1` | a missing `return` (R6), a step in the body, or a stronger invariant |
| assertion failed | the asserted fact is not known there | the step that would supply it, often a mention of the mirror term (R5) |
| loop must have a decreases clause | a `while` loop has no termination measure | `decreases m - i` for a loop counting up to `m` (R1) |
| Could not automatically infer triggers for this quantifier | Verus stops before verifying: no term in the `forall` can serve as its trigger by itself | `#[trigger]` on the term to match, here `v[k]` (R4) |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |
| note: automatically chose triggers for this expression … low confidence | information about a `forall`, not an error; only the `verification results:: N verified, M errors` line counts | nothing, or a `#[trigger]` of your own (R4) |

In the trees Verus writes `v.len()` as `spec_vec_len(v)` and `v[k]` as `v.view().index(k)`;
`old(v)` is `v` at the start of the function. `clip(usize, tmp% - 1)` is the exec `v.len() - 1`.

---

## Part 1 · `is_palindrome`

Statement: return `true` exactly when `v[i] == v[v.len() - 1 - i]` for every index `i`, i.e. `v`
reads the same forwards and backwards. The postcondition is `b <==> forall …`: a `true` result
must be justified for every index, a `false` one by a single mismatching pair.

### The loop

**R1 · `decreases m - i` on a `while` loop that counts up** changes the **goal list**: every pass of
the body must make the measure smaller and keep it `>= 0`. For `while i < m { …; i += 1; }` the
measure is `m - i`: the guard gives `m - i > 0`, and `i += 1` shrinks it. Verus rejects a `while`
loop without a `decreases` before it verifies anything. Placeholders: `n: u32`, the bound
`m == n / 3`, the counter `i: u32`.

| Experiment | Verifier |
|---|---|
| off R1 `decreases m - i,` | ✗ termination `while i < m` |
| probe `assert(m - i > 0);` | ✓ known |

The `termination` failure is Verus's "loop must have a decreases clause", pointing at the `while`.

### The mirror index

**R2 · `v[v.len() - 1 - i]` on `usize`** changes the **goal list**: the exec subtraction adds two
underflow obligations (`v.len() - 1` needs `v.len() >= 1`, then `- i` needs `i <= v.len() - 1`),
and the read adds `v.len() - 1 - i < v.len()`. `i < v.len()` in the context gives all three. In spec
code (the `ensures`) the same expression is on `int` and needs nothing. Placeholders: `v: &Vec<u8>`,
`i: usize` with `requires i < v.len()`.

| Experiment | Verifier |
|---|---|
| off R2 `i < v.len(),` | ✗ overflow `v[v.len() - 1 - i]` · ✘ `0 <= clip(usize, tmp% - 1) - i` |
| probe `let bad: usize = v.len() - 2 - i;` | ✗ overflow `let bad: usize = v.len() - 2 - i;` · ✘ `0 <= clip(usize, tmp% - 2) - i` |

Verus reports one error per subtraction: one on `v.len() - 1`, one on `v.len() - 1 - i`. The ✔/✘
tree under the second one splits into the two possible sizes of `usize` (`usize::BITS == 32` and
`usize::BITS == 64`), with the `0 <= … - i` part `✘` in both. The probe shows that `i < v.len()` is
not enough for `v.len() - 2 - i`: the guard must cover the whole expression.

**R3 · a cached length `let n = v.len();` with `invariant n == v.len()`** changes the **context**
inside the loop. Loop isolation forgets every fact from before the loop, even about a variable the
loop never changes. Before the loop `n == v.len()` is known; inside it, without the invariant, the
guard `i < n` says nothing about `v.len()`, so `v[i]` may be out of bounds. Placeholders:
`v: &Vec<u8>`, the counter `i: usize`, a count `c: usize`.

| Experiment | Verifier |
|---|---|
| probe `assert(n == v.len());` | ✓ known |
| off R3 `n == v.len(),` | ✗ precondition `if v[i] > 9 {` |

### The pairs invariant

**R4 · `#[trigger]`** picks the term that makes the verifier use a forall, and so changes what the
**context** yields. With `#[trigger] s[k]`, the fact `forall|k| … ==> s[k] == twice(k)` is applied
at every `j` for which some `s[j]` occurs. Without it Verus picks a trigger itself, here
`twice(k)`, and a goal about `s[j]` alone never brings in `twice(j)`. A forall that reads the
**same** sequence at `k` and at a mirror index (`s[k]` and `s[n - 1 - k]`) gets no trigger from
Verus at all: Verus does not choose a term with arithmetic inside, such as `s[n - 1 - k]`, by
itself, and it will not pick `s[k]` on its own either (matching it against `s[n - 1 - k]` would make
new terms without end). That is the exercise's pairs invariant, so it needs `#[trigger] v[k]`. The
guide puts `#[trigger]` on its own line so that it can be toggled. Placeholders: `s: Seq<int>`,
`n = s.len()`, `j: int` with `0 <= j < n`, the guide's spec fn `twice(k) = k + k`.

| Experiment | Verifier |
|---|---|
| off R4 `#[trigger]` | ✗ postcondition `s[j] == j + j,` |
| probe `forall\|k: int\| 0 <= k < s.len() ==> s[k] + s[s.len() - 1 - k] == 10,` | ✗ unknown (Verus stops before verifying: "Could not automatically infer triggers for this quantifier") |
| probe `assert(s[j] == twice(j));` | ✓ known |

The last probe mentions `twice(j)`, the term Verus would have picked, so the forall fires even
without `#[trigger]`; with it, `s[j]` alone is enough.

### After the loop

**R5 · mentioning the mirror term** changes the **context**: a forall triggered on `a[k]` fires at
the mirror index only where `a[n - 1 - j]` occurs. `b[j]` does not match the trigger `a[k]`. Verus
does not choose `b[n - 1 - k]` by itself (arithmetic inside), and a manual `#[trigger]` on it would
match only terms of that shape, not `b[j]`. An `assert` that mentions
`a[n - 1 - j]` makes both foralls fire there; `n - 1 - (n - 1 - j) == j` is plain arithmetic. In the
exercise the postcondition itself mentions `v[v.len() - 1 - k]`, so the pairs invariant fires at
the mirror index without a step. Placeholders: `a b: Seq<u8>` of equal length `n = a.len()`, with
`a[k] == b[n - 1 - k]` and `a[k] < 10` for every `k`.

| Experiment | Verifier |
|---|---|
| probe `assert(b[j] < 10);` | ✗ unknown |
| off R5 `assert(a[a.len() - 1 - j] == b[j]);` | ✗ postcondition `b[j] < 10,` |

### Returning early

**R6 · `return false;` inside a loop**, for a postcondition `ok <==> forall|k| … ==> P(v[k])`, changes
the **goal list**: on that path the loop ends at once and only the `false` side is checked, i.e.
*not* forall. The verifier proves that from the one index it just read (`v[i]` fires the forall),
and the invariant need not hold for the next pass. The `true` side, at the end, comes from the
invariant. Placeholders: `v: &Vec<u8>`, `P(x) = x < 10`.

| Experiment | Verifier |
|---|---|
| probe `assert(!(forall\|k: int\| 0 <= k < v.len() ==> v[k] < 10));` | ✓ known |
| off R6 `return false;` | ✗ invariant maintained `forall\|k: int\| 0 <= k < i ==> v[k] < 10,` |

Without the `return` the loop goes on with `i + 1` while `v[i] >= 10`, and the invariant breaks.

### Worked combinations

**W1 · R1 + R2 + R3:** build the reversed copy `w` of `v`, `w[k] == v[n - 1 - k]`, with a `while`
loop: `decreases n - i`, the read `v[n - 1 - i]` safe under `i < n` and `n == v.len()`, and the
invariant "`w` has `i` entries, each the mirror entry of `v`".

| Experiment | Verifier |
|---|---|
| off W1 `n == v.len(),` | ✗ precondition `w.push(v[n - 1 - i]);` |
| off W1 `forall\|k: int\| 0 <= k < i ==> #[trigger] w[k] == v[n - 1 - k],` | ✗ postcondition `forall\|k: int\| 0 <= k < v.len() ==> #[trigger] w[k] == v[v.len() - 1 - k],` · ✘ `w.view().index(k) == old(v).view().index(spec_vec_len(old(v)) - 1 - k)` |

**W2 · R5 + `assert forall`:** if `b` is the reverse of `a` and every entry of `a` is below 10, so is
every entry of `b`. `assert forall|j| … implies b[j] < 10 by { … }` takes an arbitrary `j`, and the
block mentions the mirror term `a[n - 1 - j]`.

| Experiment | Verifier |
|---|---|
| off W2 `assert(a[a.len() - 1 - j] == b[j]);` | ✗ assertion `assert forall\|j: int\| 0 <= j < b.len() implies #[trigger] b[j] < 10 by {` |

The exercise combines them: a `while` loop like W1's that reads `v[i]` and its mirror, and a pairs
invariant on `v[k]` and `v[n - 1 - k]` with its own `#[trigger]` (R4). After the loop the right half
of the postcondition follows from the left half at the mirror index, as in W2, except that Verus
finds it alone there.

## Traps

- **`n - 1 - i` on `usize` underflows unless `i < n`** (R2). In the loop the guard `i < n / 2` gives
  it; outside a guard, an exec `v.len() - 1` alone fails on an empty `v`.
- **The pairs invariant needs `#[trigger] v[k]`** (R4). Without it Verus stops with "Could not
  automatically infer triggers": Verus does not choose `v[n - 1 - k]` (arithmetic inside) by itself,
  and it will not pick `v[k]` by itself when the same sequence also appears at a mirror index.
- **A cached `n = v.len()` is forgotten inside the loop** (R3). Restate `n == v.len()` in the
  invariant, or every `v[i]` is "precondition not satisfied".
- **`while` needs `decreases`** (R1): `n / 2 - i` for the exercise's loop.
- **The right half and the middle need no loop pass.** For `k >= n / 2` the postcondition is the
  invariant at `n - 1 - k`; an odd-length `v`'s middle index is its own mirror. Verus sees this from
  the postcondition's own `v[v.len() - 1 - k]` (R5); write an `assert forall` (W2) only if it does not.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a `while` loop counting up to `m` | `while i < m invariant … decreases m - i, { …; i += 1; }` | R1 |
| read the mirror entry in exec code | `v[n - 1 - i]` where `i < n` is known | R2 |
| a cached length inside the loop | `let n = v.len();` and `invariant n == v.len()` | R3 |
| a forall over `v[k]` and its mirror | `forall\|k: int\| 0 <= k < i ==> #[trigger] v[k] == …` | R4 |
| make a forall fire at the mirror index | mention the term: `assert(a[n - 1 - j] == b[j]);` | R5 |
| the `false` side of `b <==> forall …` | `if … { return false; }` at the first counterexample | R6 |
| prove a forall one index at a time | `assert forall\|j: int\| R(j) implies Q(j) by { … }` | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
