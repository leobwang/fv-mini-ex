# E133 · Access inside a memory region: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `let`, `u32`/`u64`, `bool`, `as int`.
**New here:** a `requires` that makes one exec sum safe, a range test that cannot overflow, `&&`
as a guard for a subtraction, and the two directions of a `bool` result specified with `<==>`.
This topic's memory region `[base, base + len)` and its bounds check are introduced here.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E133` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| possible arithmetic underflow/overflow, tree `x + y < 18446744073709551616` ✘ | an exec `+` may pass `u64::MAX` | a `requires` that bounds the sum (R1), or do not add: move one side across the comparison (R2) |
| possible arithmetic underflow/overflow, tree `0 <= e - x` ✘ | an exec `-` may go below 0 (Verus uses the same message for underflow) | a test `x <= e` in front of it, joined with `&&` (R2) |
| postcondition not satisfied on an `r <==> …` clause | the returned `bool` is wrong in at least one case: a conjunct is not tested, or a test is too strict | compare each test with its conjunct, at the boundary (R3) |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts | for an overflow, the `✘` line is the bound that fails; for a wrong `bool` the marks are not reliable, so check the cases by hand |

In the ✔/✘ tree a parameter `addr` appears as `old(addr)`, and `clip(u32, x)` is the exec result
of `x` in `u32`, which equals `x` once the overflow check on `x` has passed.

---

## Part 1 · `in_region`

Statement: the model is InfiniBand Architecture Vol 1, RC transport only, and this problem is the
responder's **bounds check** alone. A **memory region** (MR) is a range of host byte addresses that
an application registered with its NIC (network interface card): `base` is its first address and
`len` its length in bytes, so it covers `[base, base + len)`. An RDMA READ, WRITE or ATOMIC request
names an MR by its **R_Key** (remote key) and asks for `n` bytes starting at `addr`. The responder
NIC serves it only if `[addr, addr + n)` lies inside the MR: `base <= addr` and
`addr + n <= base + len`, added as integers. A zero-length access (`n = 0`) anywhere in
`[base, base + len]` passes. Registration guarantees that the MR does not wrap past `2^64 - 1`
(the `requires`). `addr` and `n` come off the wire, so they can be any `u64`. The R_Key decode and
the access flags come later in this topic, and so does the one-sided WRITE that uses this check.

### The region's end

**R1 · `requires`** changes the **context**: a bound on a sum, written over `int`
(`first as int + count as int <= u32::MAX`), is known in the body, so the exec `first + count` has
no overflow to fear. In spec code `+` on machine integers is already `int` arithmetic and never
overflows; `as int` only makes that visible. The bound is exact: one more `+ 1` is not covered.
Placeholders: a run of pages `first, …, first + count - 1` in a buffer pool, with `first count: u32`.

| Experiment | Verifier |
|---|---|
| off R1 `first as int + count as int <= u32::MAX,` | ✗ overflow `first + count` · ✘ `first + count < 4294967296` |
| probe `assert(first + count <= u32::MAX);` | ✓ known |
| probe `let bad: u32 = first + count + 1;` | ✗ overflow `let bad: u32 = first + count + 1;` · ✘ `clip(u32, first + count) + 1 < 4294967296` |

In the exercise the `requires` covers `base + len`, the MR's end, and nothing else.

### A test that cannot overflow

**R2 · `A && B`** changes the **context** of `B`: `B` is evaluated only when `A` is true, so `B`'s
goals are checked knowing `A`. To test `x + k <= e` without computing the exec `x + k` (which can
overflow), move `x` across: `k <= e - x`. That subtraction underflows when `x > e`, so test
`x <= e` first and join the two tests with `&&`. In the other order the subtraction is evaluated
first, and its goal fails. Placeholders: an end page `e`, a page `x` and a count `k`, all `u32`,
with no `requires`.

| Experiment | Verifier |
|---|---|
| probe `let bad: bool = x + k <= e;` | ✗ overflow `let bad: bool = x + k <= e;` · ✘ `x + k < 4294967296` |
| probe `let bad: bool = k <= e - x && x <= e;` | ✗ overflow `let bad: bool = k <= e - x && x <= e;` · ✘ `0 <= e - x` |
| off R2 `x <= e &&` | ✗ overflow `k <= e - x` · ✘ `0 <= e - x` |

### Both directions of the answer

**R3 · `ensures r <==> (P && Q)`** on a `bool` result adds **two** goals to the **goal list** at
every return: `r ==> P && Q` (never say yes wrongly) and `P && Q ==> r` (never say no wrongly). So
every conjunct needs its own test (drop one and the first goal fails), and no test may be stricter
than its conjunct: `<` for `<=` rejects the boundary case, which the second goal needs. Placeholders:
a closed range of pages `[first, e]` and a page `p`, all `u32`.

| Experiment | Verifier |
|---|---|
| probe `return first <= p && p < e;` | ✗ postcondition `r <==> (first <= p && p <= e),` |
| off R3 `first <= p &&` | ✗ postcondition `r <==> (first <= p && p <= e),` |

The tree under these errors marks `✘` on several parts; for a wrong `bool` result its marks do
not point at the bug. The counterexamples are `p == e` (first row) and `p < first` (second row).

The exercise combines the three: the end from R1, a lower test from R3, and the upper test in R2's
guarded form, with `addr <= end` in R3's closed range (so `n = 0` at `addr == end` passes).

## Traps

- **`addr + n <= base + len` is the bug, not the fix** (R2). The `requires` makes `base + len`
  safe, but `addr + n` is chosen by the remote requester; in C it wraps and a huge `n` passes the
  check. In Verus it is an overflow error.
- **`end - addr` can underflow too** (R2): `addr` may lie past the MR. Test `addr <= end` first, on
  the left of the `&&`.
- **`<=`, not `<`, in `addr <= end`** (R3). A zero-length access at `addr == base + len` is inside
  by the spec.
- **The lower bound is a separate test** (R3). `n <= end - addr` alone accepts an `addr` below
  `base`.
- **The spec adds in `int`.** `addr as int + n as int` in the `ensures` never overflows; only exec
  arithmetic does.
- **Another route works without the end**: `base <= addr && n <= len && addr - base <= len - n`
  compares offsets from `base` instead, with each subtraction guarded on the left.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| an exec sum the `requires` bounds | `requires a as int + b as int <= u64::MAX` · `let e = a + b;` | R1 |
| test `x + k <= e` without overflow | `x <= e && k <= e - x` | R2 |
| a subtraction that needs a fact | put the test on the left of `&&` | R2 |
| a `bool` that is exactly `P && Q` | `ensures r <==> (P && Q)`; one test per conjunct, check the boundary | R3 |
| MR `[base, base + len)` contains `[addr, addr + n)` | `base <= addr && addr as int + n as int <= base as int + len as int` (spec) | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
