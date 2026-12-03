# E012 · Last element: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `i64`/`usize`, `assert`, and the spec
integer types `int` (the unbounded mathematical integer) and `nat` (an `int` that is `>= 0`).
**New here:** a borrowed `Vec` (`v: &Vec<i64>`) and its view `v@`, the exec index `v[i]` and its
bound, and `usize` subtraction in exec code against `int` subtraction in spec code.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E012` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under the `ensures` clause) | the value returned is not the element the `ensures` names | read the right index with `v[i]` (R1) |
| precondition not satisfied, pointing at `v[i]` | the verifier cannot show `i < v.len()` | a `requires` that gives the bound, or a smaller index (R1) |
| possible arithmetic underflow/overflow on `v.len() - k` | exec `usize` subtraction may go below 0 | a `requires` such as `v.len() >= k` (R2) |
| assertion failed | the asserted fact is not known there | the step that would supply it |

An underflow error shows a ✔/✘ tree with two halves, `usize::BITS == 32 ==>` and
`usize::BITS == 64 ==>`: Verus checks both possible sizes of `usize`. `tmp%` stands for the value
being subtracted from (here `v.len()`), and the `✘` line `0 <= tmp% - 2` is the part not proved.
A failed postcondition about `v@[…]` shows no tree; `note: diagnostics via expansion` repeats the
clause as the verifier sees it, with `old(v)` for the parameter `v` as it was passed in.

---

## Part 1 · `last`

Statement: given a borrowed `Vec<i64>` `v` with at least one element, return its last element:
`r == v@[v@.len() - 1]`, where `v@` is the view of `v`, the mathematical sequence of its elements.

### Reading one element

**R1 · the exec index `v[i]`** changes the **goal list** and the **context**. It adds the goal
`i < v.len()`, a precondition of the indexing: reading past the end is rejected. Afterwards the
value read is known to be `v@[i]`, the element of the view `v@` (a `Seq<i64>`). In spec code
(`ensures`, `assert`) `v.len()` and `v[i]` are shorthands for `v@.len()` and `v@[i]`, and the index
there is an `int`. Placeholders: `v: &Vec<i64>` with `v.len() >= 3`; the result `x` starts as 0,
and the step reads the element at index 2.

| Experiment | Verifier |
|---|---|
| probe `let bad = v[3];` | ✗ precondition `let bad = v[3];` |
| probe `assert(v.len() == v@.len());` | ✓ known |
| probe `assert(x == v[2]);` | ✗ unknown |
| off R1 `x = v[2];` | ✗ postcondition `x == v@[2],` |
| probe `assert(x == v@[2]);` | ✓ known |

`v[3]` fails because `v` may have only 3 elements (indices 0, 1, 2). The probe `x == v[2]` above
the step fails because `x` is still 0; the one below it, written with `v@[2]`, verifies: in spec
code `v[2]` and `v@[2]` are the same element.

### Subtracting from a length

**R2 · exec `usize` subtraction** adds an **underflow** goal to the **goal list**: `v.len() - k`
must not go below 0, so the verifier must know `v.len() >= k` at that point. A `requires` puts that
fact in the **context** for the whole body. In spec code `v@.len() - k` is an `int`: it never
underflows, and it can be negative. Placeholders: `v: &Vec<i64>` with `v.len() >= 2`; the result
`k: usize` is the length minus 2.

| Experiment | Verifier |
|---|---|
| off R2 `v.len() >= 2,` | ✗ overflow `v.len() - 2` · ✘ `0 <= tmp% - 2` |
| probe `let bad = v.len() - 3;` | ✗ overflow `let bad = v.len() - 3;` · ✘ `0 <= tmp% - 3` |
| probe `assert(v@.len() - 3 < v@.len());` | ✓ known |
| probe `assert(v@.len() - 3 >= 0);` | ✗ unknown |

The last two probes are spec code: `v@.len() - 3` is an `int`, so it is always below `v@.len()`,
but it is not known to be `>= 0` (with two elements it is `-1`).

### Worked combinations

**W1 · R2 then R1:** read the `k`-th element from the end of a `Vec<u8>` `s`, at index
`s.len() - k`. Each half needs its own fact in the `requires`: `k <= s.len()` makes the `usize`
subtraction safe (R2), and `k >= 1` puts the index `s.len() - k` below `s.len()`, so the read is
allowed (R1). The value read is then `s@[s@.len() - k]`, the element the `ensures` names.

| Experiment | Verifier |
|---|---|
| off W1 `k <= s.len(),` | ✗ overflow `let i = s.len() - k;` · ✘ `0 <= tmp% - k` |
| off W1 `k >= 1,` | ✗ precondition `s[i]` |
| probe `let bad = s[s.len() - k + 1];` | ✗ precondition `let bad = s[s.len() - k + 1];` |
| probe `assert(i < s.len());` | ✓ known |

With `k >= 1` off, `k` may be 0 and the index is `s.len()`, one past the end. The same error also
shows a `recommendation not met` note on the `ensures`: the spec index `s@[s@.len() - 0]` is outside
the sequence too. The probe `s.len() - k + 1` is one step closer to the end; for `k == 1` it is
`s.len()` again.

The exercise is W1 with `k` fixed to 1: its `requires v.len() > 0` gives both facts at once.

## Traps

- **`v.len() - 1` in exec code is a `usize` subtraction**, checked for underflow (R2). The
  `requires v.len() > 0` covers it; without it, an empty `Vec` would have no last element and no
  last index.
- **The last index is `v.len() - 1`, not `v.len()`.** `v[v.len()]` is a failed precondition on the
  index (R1), and `v.len() - 2` reads the wrong element (and can underflow).
- **Spec and exec arithmetic differ.** In the `ensures`, `v@.len() - 1` is an `int` and cannot
  underflow; the exec `v.len() - 1` in the body is a `usize` and can (R2).
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| read element `i` of a `Vec` in exec code | `v[i]` (needs `i < v.len()`) | R1 |
| what the verifier knows about it | `v[i] == v@[i]` | R1 |
| the elements of `v` as a sequence (spec) | `v@`, with `v@.len()` (a `nat`, an `int` `>= 0`) and `v@[i]` (`i: int`) | R1 |
| subtract from a `usize` length in exec code | `v.len() - k`, with `v.len() >= k` known (a `requires`) | R2 |
| subtraction that never underflows | spec code: `v@.len() - k` is an `int` | R2 |
| the `k`-th element from the end | `s[s.len() - k]`, with `1 <= k <= s.len()` known | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
