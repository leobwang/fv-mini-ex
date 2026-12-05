# E117 · Route a key in a fan-out-3 node: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: exec `fn` with `requires`/`ensures`, `u8`/`u32`/`u64`/`usize`, `assert`,
`if`/`else`. **New here:** what each branch of an if-else chain knows; `<==>` postconditions on an
index result; the half-open separator convention of a B+-tree node; a `requires` as a known fact.

**Terms.** A *B+-tree* is a search tree whose internal nodes hold only *separator keys* and child
pointers; the data sits in the leaves. Its *fan-out* is the maximum number of children of a node:
fan-out 3 means at most 3 children, so at most 2 separators s0 < s1. *Routing* a key k picks the one
child whose key range holds k. A *half-open* range `[a, b)` holds the keys with `a <= k < b`. In this
topic every child range is half-open, `[s(i-1), s(i))`, unbounded at both ends of the node: a key
equal to a separator belongs to the child on its **right**. The later B+-tree problems freeze the
same convention.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E117` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under `r == 1 <==> s0 <= k < s1`) | some branch returns 1 for a key outside `[s0, s1)`, or some key of `[s0, s1)` reaches a branch that returns another index | check which branch each key reaches: the order of the tests and `<` versus `<=` (R1, R3) |
| postcondition not satisfied under two neighbouring clauses at once | a boundary key (equal to a separator) went to the wrong side, so one index is returned for too many keys and its neighbour for too few | make the test strict, `k < s` (R3) |
| cannot use `vstd::prelude::spec_chained_cmp` in executable context | `s0 <= k < s1` was written in exec code (an `if` condition); chained comparisons are spec only | `s0 <= k && k < s1`, or better an else branch that already knows `s0 <= k` (R1) |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only, but see below for `<==>` |

For a failed `<==>` clause the tree prints it as `(r == c) == (…)` and splits it into the two
directions. Its `✘` marks are not reliable for one particular branch (it can mark both directions),
so find the bad branch by asking, for each branch, which keys reach it. In the trees a parameter `k`
is written `old(k)`, and a chained comparison `s0 <= k < s1` appears as
`let tmp%% = old(s0) in … tmp%% <= tmp%% && tmp%% < tmp%%`.

---

## Part 1 · `route3`

Statement: given the separators `s0 < s1` of a fan-out-3 node and a key `k` (all `u64`), return the
child index `r: usize`, with `r < 3`, `r == 0` exactly when `k < s0`, `r == 1` exactly when
`s0 <= k < s1`, and `r == 2` exactly when `s1 <= k`.

### Branches and what each one knows

**R1 · an if-else chain `if c { … } else if d { … } else { … }`** changes the **context** of each
branch. A branch knows its own condition and the **negation of every earlier one**: the
`else if d` branch knows `!c && d`, and the final `else` knows `!c && !d`. So testing the
separators from left to right means each test needs only one comparison: the else branch of
`k < s0` already knows `s0 <= k`. Placeholders: a page's bytes in use, `used: u64`, banded into
empty (0), partly used (1) and full (2).

| Experiment | Verifier |
|---|---|
| probe `assert(used != 0);` | ✓ known |
| off R1 `r = 1;` | ✗ postcondition `0 < used < 128 ==> r == 1` · ✘ `r == 1` |
| probe `assert(128 <= used);` | ✓ known |

The two probes are the negations of the earlier tests. With the step off, `r` keeps its start
value 9 in the middle branch.

### Exactly these keys: `<==>`

**R2 · `ensures r == c <==> P`** changes the **goal list**: it is two goals at every return,
`r == c ==> P` (`c` is returned only where `P` holds) and `P ==> r == c` (wherever `P` holds, `c` is
returned). Three such clauses, one per child, pin the result down completely: a constant return
fails, and so does any branch that answers for the wrong keys. Placeholders: a buffer frame's hit
count `hits: u32`, hot (1) from 8 hits on.

| Experiment | Verifier |
|---|---|
| off R2 `r = 1;` | ✗ postcondition `r == 1 <==> 8 <= hits` |
| probe `r = 1;` | ✗ postcondition `r == 1 <==> 8 <= hits` · ✘ `8 <= old(hits)` |

Both fail on the same clause, one direction each: with the step off, a hot frame gets 0
(`8 <= hits ==> r == 1` fails); with the probe, a cold frame gets 1 (`r == 1 ==> 8 <= hits` fails,
the `✘` on `8 <= old(hits)`).

### Equal keys go right

**R3 · the half-open convention** changes the **goal**: with one separator `s`, child 0 holds
`k < s` and child 1 holds `s <= k`. The clause says `s <= k`, not `s < k`, so a key equal to `s`
belongs to child 1, on the separator's right. A strict test `k < s` sends `k == s` into the else
branch, which is exactly that; `k <= s` would send it left. Placeholders: one separator `s: u64`,
key `k: u64`.

| Experiment | Verifier |
|---|---|
| probe `assert(k == s ==> r == 1);` | ✓ known |
| probe `if k == s { r = 0; }` | ✗ postcondition `r == 0 <==> k < s` · ✗ postcondition `r == 1 <==> s <= k` |

Sending only the boundary key left breaks two clauses at once: child 0 now answers for a key it
does not hold, and child 1 misses one it does.

### The separators are ordered

**R4 · `requires lo < hi`** changes the **context**: the function may assume it from its first
line, so `k < lo` gives `k < hi` without any test of `hi`. In the exercise, the `requires s0 < s1`
is what makes the first branch (`k < s0`, returning 0) satisfy `r == 2 <==> s1 <= k`: that branch
must show `!(s1 <= k)`, and nothing else in it mentions `s1`. Placeholders: a page's key range
`[lo, hi)`, `r` = "k lies before the page".

| Experiment | Verifier |
|---|---|
| off R4 `requires lo < hi,` | ✗ postcondition `r ==> k < hi` · ✘ `old(k) < old(hi)` |
| probe `assert(k < lo ==> k < hi);` | ✓ known |

## Traps

- **Equal keys go right.** `k <= s0` in the first test sends `k == s0` to child 0, and the
  verifier rejects both `r == 0 <==> k < s0` and `r == 1 <==> s0 <= k < s1` (R3). The strict `<`
  is the whole convention.
- **Test the separators in increasing order.** Testing `k < s1` first catches the keys below `s0`
  too and returns 1 for them: "postcondition not satisfied" on the `r == 0` and `r == 1` clauses.
- **No chained comparison in exec code.** `if s0 <= k < s1` stops Verus before verification with
  "cannot use `vstd::prelude::spec_chained_cmp` in executable context". In an `if`, write
  `s0 <= k && k < s1`, or let the else branch carry `s0 <= k` (R1).
- **Each index needs its own branch.** Two branches (`if k < s0 { 0 } else { 2 }`) leave child 1
  unreachable: "postcondition not satisfied" on `r == 1 <==> …` and on `r == 2 <==> s1 <= k`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| three cases on one key | `if k < a { 0 } else if k < b { 1 } else { 2 }` | R1 |
| what a branch knows | its own condition and the negation of every earlier one | R1 |
| "index c for exactly these keys" | `ensures r == c <==> P` (two goals: `==>` and `<==`) | R2 |
| a key equal to a separator | goes right: test `k < s` (strict), never `k <= s` | R3 |
| child i's key range | `[s(i-1), s(i))`, unbounded at both ends of the node | R3 |
| the separators' order | `requires s0 < s1`: known from the first line | R4 |
| a range test in exec code | `a <= k && k < b` (no chained `a <= k < b`) | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
