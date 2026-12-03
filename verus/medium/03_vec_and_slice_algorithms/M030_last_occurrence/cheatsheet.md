# M030 · Last occurrence: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `while` and `for` loops with invariants,
`usize`/`u8`/`u32`, `Vec` and its view `v@`, overflow checks on exec arithmetic. **New here:** a
`while` loop that counts down with `decreases`, unsigned underflow on `i - 1`, exec indexing versus
spec indexing, the suffix invariant of a backward scan, `return` from inside a loop.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M030` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| loop must have a decreases clause | a `while` loop has no termination measure | `decreases e` with an `e` that every pass makes smaller (R1) |
| possible arithmetic underflow/overflow (✘ `0 <= i - 1`) | an unsigned exec subtraction may go below 0 | subtract only where a test has given `i > 0`: inside `while i > 0`, or after `if i > 0` (R2) |
| precondition not satisfied (at `v[i]`, `failed precondition` in `std_specs/vec.rs`) | the verifier does not know `i < v.len()` there | an invariant `i <= v.len()` for a loop that counts down (R3) |
| postcondition not satisfied (`failed this postcondition`, with `at this exit` under a `return`) | at that return, what the verifier knows does not imply the clause | an invariant that supplies the missing fact (R4); a `return` is checked where it stands (R5) |
| invariant not satisfied at end of loop body | invariant + guard at the start of the body, then the body, do not give the invariant again | often a missing early `return` (R5), or a stronger invariant |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |
| note: automatically chose triggers for this expression … low confidence | information about a `forall`, not an error; only the `verification results:: N verified, M errors` line counts | nothing; `#![auto]` on the `forall` silences it |

In the trees Verus writes `v.len()` as `spec_vec_len(v)` and `v[k]` as `v.view().index(k)`;
`old(v)` is `v` at the start of the function. An underflow tree has two halves,
`usize::BITS == 32` and `usize::BITS == 64`, so `✘ 0 <= n - 1` can appear twice.

---

## Part 1 · `last_index`

Statement: return `Some(i)` where `i` is the largest index with `v[i] == key`, or `None` when no
entry of `v` is `key`. The scan goes from the right end down to index 0.

### The loop that counts down

**R1 · `decreases e` on a `while` loop** changes the **goal list**: every pass of the body must make
`e` smaller and keep it `>= 0`. A loop that counts down, `while i > 0 { i = i - 1; … }`, has the
measure `decreases i`. A `for` loop needs none, since its range ends by itself. After the loop the
negated guard `!(i > 0)` gives `i == 0` for an unsigned `i`. Placeholders: `n: u32`, the counter
`i: u32` going down and `c: u32` going up.

| Experiment | Verifier |
|---|---|
| off R1 `decreases i,` | ✗ termination `while i > 0` |
| probe `assert(i > 0);` | ✓ known |
| probe `assert(i == 0);` | ✓ known |
| probe `let bad: u32 = i - 1;` | ✗ overflow `let bad: u32 = i - 1;` · ✘ `0 <= i - 1` |

Without the measure the message is "loop must have a decreases clause". The first probe is in the
body (the guard is known there); the last two are after the loop, where `i == 0`, so `i - 1` would
go below 0.

**R2 · unsigned subtraction** changes the **goal list**: exec `n - 1` on `usize` adds the goal
`0 <= n - 1`. A test before it (`if n > 0`, the guard of `while n > 0`, or a `requires`) puts
`n > 0` in the context. In spec code `n - 1` is an `int` and never underflows. Placeholders:
`n: usize` with `requires n > 0`.

| Experiment | Verifier |
|---|---|
| off R2 `n > 0,` | ✗ overflow `n - 1` · ✘ `0 <= n - 1` |
| probe `let bad: usize = n - 2;` | ✗ overflow `let bad: usize = n - 2;` · ✘ `0 <= n - 2` |

### Reading the Vec

**R3 · exec indexing `v[i]`** changes the **goal list**: it adds the precondition `i < v.len()`
(with `i: usize`). Spec indexing `v[j]`, in `ensures`, invariants and asserts, takes an `int` and
has no such check. A loop that counts down from `v.len()` keeps `i <= v.len()` as an invariant:
after `i = i - 1` under the guard `i > 0`, that gives `i < v.len()`. Placeholders: `v: &Vec<u8>`,
the counter `i: usize`, a flag `b: bool`.

| Experiment | Verifier |
|---|---|
| off R3 `i <= v.len(),` | ✗ precondition `b = b \|\| v[i] > 9;` |
| probe `assert(i < v.len());` | ✓ known |

### What the scan has seen

**R4 · the suffix invariant `forall|j: int| i <= j < v.len() ==> P(v[j])`** changes the **goal
list**: a backward scan keeps "everything already scanned is P", the part of `v` from `i` on. It
holds at `i = v.len()` (an empty range), and after the loop `i == 0`, so it covers all of `v`. In
`i <= j` the `usize` `i` is widened to `int` by itself. Right after `i = i - 1` the scanned part
starts at `i + 1`, which is what the probe asks. Placeholders: `v: &Vec<u8>`, `P(x) = x < 10`, the
flag `b: bool` that records whether the scanned part is all P.

| Experiment | Verifier |
|---|---|
| off R4 `b == (forall\|j: int\| i <= j < v.len() ==> v[j] < 10),` | ✗ postcondition `b == (forall\|j: int\| 0 <= j < v.len() ==> v[j] < 10)` · ✘ `old(v).view().index(j) < 10` · ✘ `b` |
| probe `assert(b == (forall\|j: int\| i + 1 <= j < v.len() ==> v[j] < 10));` | ✓ known |

### Leaving the loop early

**R5 · `return e;` inside a loop** changes the **goal list**: on that path the loop ends at once.
The postcondition is checked right there, with what is known at that point (the invariant, the
guard, the body's facts so far), and the invariant need not be shown for the next pass. Without the
`return`, the pass goes on and must keep the invariant, which it cannot when it has just found the
element. Placeholders: `v: &Vec<u32>`, "big" means `> 100`, the result `k: usize` (`v.len()` when no
entry is big).

| Experiment | Verifier |
|---|---|
| probe `assert(v[i as int] > 100);` | ✓ known |
| off R5 `return i;` | ✗ invariant maintained `forall\|j: int\| 0 <= j < i ==> v[j] <= 100` |

### Worked combination

**W1 · R1 + R2 + R3 + R4 + R5:** the number of trailing zeros of `v: &Vec<u8>` (how many entries at
the end are 0). Start at `i = v.len()` and count down with `decreases i` (R1). Decrement after the
guard (R2), then read `v[i]` (R3). The suffix from `i` on is all zeros (R4). At the first nonzero
entry return `v.len() - i - 1` at once (R5).

| Experiment | Verifier |
|---|---|
| off W1 `i <= v.len(),` | ✗ precondition `if v[i] != 0 {` · ✗ overflow `return v.len() - i - 1;` |
| off W1 `forall\|j: int\| i <= j < v.len() ==> v[j] == 0,` | ✗ postcondition `return v.len() - i - 1;` · ✗ postcondition `forall\|j: int\| v.len() - r <= j < v.len() ==> v[j] == 0` · ✘ `old(v).view().index(j) == 0` |

Without the suffix invariant the postcondition fails at both exits: at the early `return` and at
the final `v.len()`. The exercise asks a different question with the same loop: which index, not
how many.

## Traps

- **`i - 1` on a `usize` underflows when `i == 0`** (R2). Decrement only after testing `i > 0`:
  inside `while i > 0`, decrement first and then read `v[i]`. With `while i >= 0` the guard gives
  nothing, and `i = i - 1` is "possible arithmetic underflow/overflow".
- **Start at `v.len()`, not `v.len() - 1`.** `v.len() - 1` underflows on an empty `Vec`, and the
  scanned part `[v.len(), v.len())` is empty, so the invariant holds at the start for free.
- **Exec indexing takes `usize`, spec indexing takes `int`** (R3). `v[i]` in the body needs
  `i < v.len()`; in the `ensures` it is written `v[i as int]`.
- **After `i = i - 1` the current index is `i`** and the scanned part is strictly right of it, from
  `i + 1` on. The invariant, stated at the top of the loop, speaks about "from `i` on".
- **The loop forgets what it changes.** Without `i <= v.len()` in the invariant, the verifier does
  not know `v[i]` is in range, even though `i` started at `v.len()`.
- **A `return` inside the loop is checked where it stands** (R5): the postcondition's `Some` branch
  needs "nothing right of `i` is `key`", which the invariant supplies.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a loop that counts down | `while i > 0 invariant … decreases i, { i = i - 1; … }` | R1 |
| `i - 1` on a `usize` | only where `i > 0` is known (loop guard, `if`, `requires`) | R2 |
| read `v[i]` in a down-counting loop | `invariant i <= v.len()`, then decrement first | R3 |
| "everything scanned so far is P" (backward) | `invariant forall\|j: int\| i <= j < v.len() ==> P(v[j])` | R4 |
| stop at the first hit | `if … { return Some(i); }` inside the loop | R5 |
| a spec index from a `usize` | `v[i as int]` | R3 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
