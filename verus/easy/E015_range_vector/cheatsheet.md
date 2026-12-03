# E015 · Range vector: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `usize`, `Vec` and its view `v@`,
arithmetic in spec code on `int`. **New here:** `Vec::new`/`push`, `for` loops with an invariant,
the invariant "every entry pushed so far is right", comparing a machine integer with an `int` in
spec code.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E015` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows after the loop does not imply that clause | an invariant that carries the missing fact through the loop (R2, R3) |
| invariant not satisfied at end of loop body | invariant + guard at the start of the body, then the body, do not give the invariant for `i + 1` | the missing push, or a stronger invariant (the length, R3) |
| invariant not satisfied before loop | the invariant is false at the start | fix the start value or the invariant at `i = 0` |
| assertion failed | the asserted fact is not known there | the step that would supply it |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |
| note: recommendation not met (on a `v[j]` in spec code) | information, not an error: the verifier could not see `j < v.len()` for that index | nothing by itself; usually it goes away with the length invariant (R3) |
| note: automatically chose triggers for this expression … low confidence | information about a `forall`, not an error; only the `verification results:: N verified, M errors` line counts | nothing; `#![auto]` on the `forall` silences it |

In the trees Verus writes `v.len()` as `spec_vec_len(v)` and `v[k]` as `v.view().index(k)`;
`old(n)` is the parameter `n` as it was passed in.

---

## Part 1 · `range_vec`

Statement: return a new `Vec<usize>` `v` of length `n` with `v[i] == i` for every index `i`, that
is the Vec `[0, 1, …, n - 1]`.

### Building the result

**R1 · `Vec::new()` and `w.push(x)`** change the **context**. After `Vec::new()`, `w@` is the empty
sequence, so `w.len() == 0`. After `push`, `w@` is the old `w@` with `x` appended: `w.len()` grew by
one, `w[old length] == x`, and every earlier entry is unchanged. Placeholders: `w: Vec<u8>`, the
entries `4` and `2`.

| Experiment | Verifier |
|---|---|
| probe `assert(w.len() == 0);` | ✓ known |
| probe `assert(w.len() == 2);` | ✗ unknown |
| off R1 `w.push(2);` | ✗ postcondition `w.len() == 2` · ✗ postcondition `w[1] == 2` · ✘ `spec_vec_len(w) == 2` |

The second probe sits after the first `push`: the verifier knows `w.len() == 1` there, so it
rejects `2` until the second `push`.

### The loop

**R2 · `for i in lo..hi` with `invariant J`** changes the **goal list**. The verifier knows
`lo <= i < hi` in the body by itself. It proves `J` at `i = lo`, proves that one pass of the body
keeps `J` (from `i` to `i + 1`), and proves the code after the loop from `J` at `i = hi`. Without
`J` it forgets everything the loop changed, even the length of a Vec it pushes to. `w.len() == i`
says how many pushes have happened. Placeholders: `n: usize`, `w: Vec<bool>` filled with `true`.

| Experiment | Verifier |
|---|---|
| off R2 `w.len() == i,` | ✗ postcondition `w.len() == n` |
| probe `assert(i < n);` | ✓ known |

### Entries pushed so far

**R3 · `w.len() == i` and `forall|k: int| 0 <= k < i ==> w[k] == F(k)`** change the **goal list**:
the invariant "every entry pushed so far is right" plus the length. The length says the next push
lands at index `i`, and `push` leaves earlier entries unchanged (R1), so pushing `F(i)` keeps both
for `i + 1`. At the end of the loop `i = n`, and the forall is the postcondition over all of `w`.
In spec code a machine integer compared with an `int` is lifted to `int`: `w[k] == n - k` compares
the `usize` `w[k]` with the `int` `n - k`, so nothing can overflow there. Placeholders:
`n: usize`, `w: Vec<usize>` holding the countdown `n, n - 1, …, 1`, the rule `F(k) = n - k`.

| Experiment | Verifier |
|---|---|
| off R3 `w.len() == i,` | ✗ invariant maintained `forall\|k: int\| 0 <= k < i ==> w[k] == n - k` · ✗ postcondition `w.len() == n` · ✘ `spec_vec_len(w) == old(n)` |
| off R3 `forall\|k: int\| 0 <= k < i ==> w[k] == n - k,` | ✗ postcondition `forall\|k: int\| 0 <= k < n ==> w[k] == n - k` · ✘ `w.view().index(k) == old(n) - k` |
| probe `assert(w[i as int] == n - i);` | ✓ known |

Without the length the verifier does not know where `push` put `n - i`, so the forall cannot be
extended to `k = i`. The exercise needs R1, R2 and R3 together: an empty Vec, a `for` loop that
pushes, and both invariants.

## Traps

- **A loop forgets what it does not state** (R2). Without `v.len() == i` the verifier does not know
  the final length, even though every pass pushed exactly once.
- **The length invariant is needed for the entries invariant too** (R3). Without it the verifier
  cannot tell that the new entry landed at index `i`.
- **Write the invariant for the part built so far:** the second postcondition with the bound `n`
  replaced by `i` (`j < i`, not `j < n`). At `i = n` it becomes the postcondition.
- **`v[j] == j` compares a `usize` with an `int`.** In spec code both sides are lifted to `int`,
  so this is a plain equation; no cast is needed. A `Seq` index such as `v[i as int]` with a
  `usize` variable `i` still needs `as int`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| an empty Vec, then add an entry | `let mut v: Vec<usize> = Vec::new(); v.push(x);` | R1 |
| a loop with i = 0, 1, …, n - 1 | `for i in 0..n invariant … { … }` | R2 |
| the loop remembers how many pushes happened | `invariant v.len() == i` | R2 |
| "every entry pushed so far is right" | `invariant v.len() == i, forall\|j: int\| 0 <= j < i ==> v[j] == …` | R3 |
| compare a `usize` entry with an `int` in spec code | write it directly, e.g. `w[k] == n - k` (both sides become `int`) | R3 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
