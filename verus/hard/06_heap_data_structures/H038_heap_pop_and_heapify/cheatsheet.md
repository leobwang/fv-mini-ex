# H038 · Binary heap: pop-min and heapify: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `while` loops with invariants and
`decreases`, `u32`/`u64`, `Vec` and its view `v@`, `v.set`, `spec fn`, `proof fn` with `decreases`;
`old(v)`/`final(v)` on a `&mut` parameter; `Seq::to_multiset` and `broadcast use` (E031); the heap's
`parent`, `is_heap` and `lemma_root_min` (E093); the exchange helper `swap` and the "heap except at
k" invariant of sift-up (M079). **New here:** choosing the smaller of two entries when one may be
missing, a `loop` with several `break`s and a loop `ensures`, an index `2 * k + 1` that must not
overflow, an outer loop that walks down with a claim "from i on", the multiset after `Vec::pop`,
and `assert forall … by` with a lemma call.

- A **binary min-heap** keeps a tree in a sequence: index `0` is the root, and the entry at index
  `i > 0` has its parent at `parent(i) = (i - 1) / 2`, so the children of `k` are `2k + 1` and
  `2k + 2`. An **edge** is a pair `parent(i)`, `i`. `is_heap(s)` says every edge is in order:
  `s[parent(i)] <= s[i]`.
- `heap_from(s, lo)` says the same for the edges whose parent index is `>= lo` only. So
  `heap_from(s, 0)` is `is_heap(s)`, and `heap_from(s, lo)` with `lo >= s.len() / 2` claims
  nothing: no edge starts that far right.
- `s.to_multiset()` is the **multiset** of `s`: which values it holds and how many times each,
  ignoring order. `m.contains(r)` says `r` is in `m`; `m.remove(r)` is `m` with one copy of `r`
  taken out; `m.insert(x)` is `m` with one more copy of `x`.
- **Sift-down** from index `lo`: while the entry at `k` is larger than its smaller child `c`,
  exchange them and continue at `c`. Before, every edge whose parent index is `> lo` is in order
  (`heap_from(s, lo + 1)`); after, every edge whose parent index is `>= lo` is
  (`heap_from(s, lo)`).
- **Bottom-up heapify**: sift down every index that has a child, from the last one
  (`n / 2 - 1`) to the root. **Pop-min**: the root is the smallest entry; exchange it with the last
  entry, pop it off the end, and sift the new root down.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H038` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| invariant not satisfied at end of loop body, on `down_from(v@, lo as int, k as int)` | after the exchange some edge that `down_from` covers is not known to be in order | list the edges the exchange changes; the one no clause speaks about needs its own clause (Part 1, R2) |
| loop invariant not satisfied, pointing at a `break` | at that exit the loop's `ensures` (or an invariant) is not known | the invariant must say enough for the tests that led to the `break` to give the `ensures` (R2) |
| postcondition not satisfied, on an `ensures` about the state after a `loop` | a `loop` with `break`s and no loop `ensures` knows only the invariant afterwards | add a loop `ensures` (R2) |
| possible arithmetic underflow/overflow, on `2 * k + 1` | the size bound from `requires` is not known inside the loop | restate `n < usize::MAX / 2` in the invariant (R3) |
| precondition not satisfied, at a read `v[..]` in a test | the index is not known to be valid there | test `j < n` first: `j < n && v[j] < …` (R1) |
| precondition not satisfied, at `sift_down(v, i)` or `sift_down(v, 0)` | `i < v.len()` or the claim from `i + 1` is not known at the call | the outer invariant (R4); for `pop_min`, guard the call with `v.len() > 0` |
| postcondition not satisfied, on a `.contains(r)` / `.remove(r)` clause | the multiset facts are off, or the popped sequence is not stated as a push | `broadcast use vstd::seq_lib::group_to_multiset_ensures;` and `assert(w =~= v@.push(r));` (R5) |
| assertion failed, on an `assert forall … by { … }` | the block does not prove the body for an arbitrary index | call the lemma for that index inside the block (R6) |
| loop must have a decreases clause | a `loop` or `while` without a measure; reported before verification | `decreases n - k` or `decreases i` |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |
| `(errors above the tail; ./check -v shows everything)`, then lines `error: … --> file:line:column` | plain `./check verus H038` prints the last 25 lines of a failing run; an error that starts above them is listed here by its message and location, so its source lines and ✔/✘ tree can be missing. It hides trigger notes and says how many | read the listed errors first, or rerun as `./check -v verus H038`, which prints the whole output |
| note: automatically chose triggers for this expression … low confidence | information about a `forall`, not an error; only the `verification results:: N verified, M errors` line counts | nothing; or write `#[trigger]` on the terms, as `is_heap` does |
| error: Could not automatically infer triggers for this quantifier | an error, unlike the note above: Verus stops before verifying. The `forall` (or `assert forall`) has no term it picks as a trigger, as when the body reads the same sequence at the bound index and at a fixed one (`s[0] <= s[j]`) | `#[trigger]` on the term with the bound variable: `s[0] <= #[trigger] s[j]`, in the exercise `old(v)@[0] <= #[trigger] old(v)@[i]` (R6) |

In the trees Verus writes `*old(v)` as `mut_ref_current(old(v))` and `*final(v)` as
`mut_ref_future(old(v))`; `v[k]` is `v.view().index(k)`, and `clip(usize, e)` is `e` as a
`usize`. Parameters appear wrapped in `old(…)`: in the guide `old(w)` and `old(b)`, in the
exercise `old(v)`, `old(lo)`, `old(i)`, `old(j)`. Locals and the return value (`k`, `c`, `r`)
appear plain.

---

## Part 1 · `heapify`

Statement: given any `Vec` `v` with fewer than `usize::MAX / 2` entries, rearrange it into a heap
with the same multiset. The milestones `swap` (M079's exchange; its first line is R5's group),
`sift_down(v, lo)` and its loop invariant `down_from(s, lo, k)` do the work.

The guide's objects, used as placeholders in every entry: a tray of eggs `w: Vec<u32>`, where
`w[i]` is the weight in grams of the egg in slot `i`. `capped_from(s, lo)` says every egg from slot
`lo` on weighs at most 60 g.

### The smaller of two, when the second may be missing

**R1 · `if b < w.len() && w[b] < w[a] { c = b; }`** changes the **context** of the branch: both
tests are known inside it, and the read `w[b]` is allowed because `&&` checks `b < w.len()` first.
After the `if`, `c` is `a`, or `b` when `b` exists and is lighter: so `w[c] <= w[a]`, and
`w[c] <= w[b]` when `b` exists. In the exercise `a` and `b` are the two children of `k`.
Placeholders: `w: &Vec<u32>`, two slots `a < w.len()` and `b`.

| Experiment | Verifier |
|---|---|
| off R1 `c = b;` | ✗ postcondition `b < w.len() ==> w[c as int] <= w[b as int],` · ✘ `old(w).view().index(c) <= old(w).view().index(old(b))` |
| probe `let bad = w[b] < w[a] && b < w.len();` | ✗ precondition `let bad = w[b] < w[a] && b < w.len();` |

The probe tests in the other order: the read `w[b]` comes first, when `b < w.len()` is not known.

### A loop with several exits

**R2 · `loop` with `invariant J`, `ensures E` and `break`s** changes the **goal list**: `J` must
hold at the start of every pass, and `E` at every `break`, proved from `J` and the tests that led to
that `break`. After the loop the verifier knows `J` and `E`, and nothing about the tests. Here an
egg rolls right while it is heavier than its right neighbour; it stops at the end of the tray or
at a neighbour that is not lighter. Placeholders: `w: &Vec<u32>`, the slot `k`.

| Experiment | Verifier |
|---|---|
| off R2 `k + 1 < n ==> w[k as int] <= w[k + 1],` | ✗ postcondition `k + 1 < w.len() ==> w[k as int] <= w[k + 1],` · ✘ `old(w).view().index(k) <= old(w).view().index(k + 1)` |
| probe `assert(k + 1 < n);` | ✓ known |

The probe sits after the first `break`: past it, the test that led to that exit is false. In the
exercise the loop `ensures` is `heap_from(v@, lo as int)`, and the invariant that gives it at each
of the two breaks is the milestone `down_from`. Its first clause is M079's "heap except at k"
turned around: the entry being sifted is the **parent** end of its edges, so the edges **out of**
`k` (`parent(i) == k`) are left out. An exchange of `v[k]` and `v[c]` changes every edge that
touches `k` or `c`. Check each one: the first clause, the old heap edges, the choice of the smaller
child and the failed test cover all but one. That one needs its own clause, and it matters only
while `k > lo`.

### An index that must not overflow

**R3 · restating a size bound in the invariant** changes the **goal list**: an exec index such as
`3 * k + 1` adds an **overflow** goal, and inside a loop the `requires` are not known (loop
isolation). With `n < usize::MAX / 3` in the invariant and `k < n`, `3 * k + 1` fits. In the
exercise the index is `2 * k + 1` and the bound `n < usize::MAX / 2`. Placeholders: `w`, the slot
`k`, `n == w.len()`.

| Experiment | Verifier |
|---|---|
| off R3 `n < usize::MAX / 3,` | ✗ overflow `while 3 * k + 1 < n` · ✘ `clip(usize, 3 * k) + 1 < 18446744073709551616` |

Verus checks the bound for both sizes of `usize` (32 and 64 bits), so the tree also has a line with
`4294967296`.

### Worked combination

**W1 · R1 + R2:** an egg rolls right, each time to the lighter of the next two slots (`k + 1` and
`k + 2`, the second may be missing), while that egg is lighter than the one at `k`. Two `break`s:
the end of the tray, or no lighter egg ahead. The loop `ensures` says what each `break` leaves:
the egg at `k` is no heavier than each next slot that exists. Placeholders: `w`, the slot `k`.

| Experiment | Verifier |
|---|---|
| off W1 `k + 1 < n ==> w[k as int] <= w[k + 1],` | ✗ postcondition `k + 1 < w.len() ==> w[k as int] <= w[k + 1],` |
| off W1 `k + 2 < n ==> w[k as int] <= w[k + 2],` | ✗ postcondition `k + 2 < w.len() ==> w[k as int] <= w[k + 2],` |

`sift_down` is this walk with an exchange before each move, on the children `2k + 1` and `2k + 2`.
The exchanges are why it needs `down_from` and the multiset in its invariant, where W1 needs only
`k < n`.

### Walking down with a claim "from i on"

**R4 · `while i > 0` with `invariant capped_from(w@, i as int)`**, `i` starting at `n`, changes the
**goal list**. At the start the claim is about no slot at all, so it holds by itself. Each pass
first lowers `i`, then calls a helper whose `requires` is the claim from `i + 1` and whose `ensures`
is the claim from `i`. At the end `i == 0` and the claim covers the whole tray. Placeholders: `w`,
the helper `cap_one(w, i)`.

| Experiment | Verifier |
|---|---|
| off R4 `capped_from(w@, i as int),` | ✗ precondition `cap_one(w, i);` · ✗ postcondition `capped_from(final(w)@, 0),` |
| probe `assert(capped_from(w@, n as int));` | ✓ known |

In the exercise the claim is `heap_from(v@, i as int)`, the helper is `sift_down`, and `i` starts
at `n / 2`: no edge has its parent there or further right, so the claim holds by itself at the
start, and `i <= n / 2` in the invariant gives `sift_down`'s `i < v.len()`.

## Part 2 · `pop_min`

Statement: given a heap `v` with at least one entry, remove the smallest entry `r` and return it.
The result is a heap, `r` was in the old multiset, the new multiset is the old one with one copy of
`r` removed, and `r` is `<=` every old entry.

### The multiset after a pop

**R5 · `broadcast use vstd::seq_lib::group_to_multiset_ensures;`** puts vstd's `to_multiset` facts
in the **context**, and **`assert(w0 =~= w@.push(x));`** adds the one they need after a pop.
`w.pop()` gives only the sequence facts `w@ == w0.drop_last()` and the value `w0.last()`, where
`w0` is the tray named before the pop with `let ghost w0 = w@;`. The multiset fact is about
`push`, so the step restates `w0` as the popped tray plus `x`. Then the old multiset is the new one
with `x` inserted: `x` was in it, and removing `x` gives the new one. Placeholders: `w`, the egg `x`.

| Experiment | Verifier |
|---|---|
| off R5 `broadcast use vstd::seq_lib::group_to_multiset_ensures;` | ✗ postcondition `old(w)@.to_multiset().contains(x),` · ✗ postcondition `final(w)@.to_multiset() == old(w)@.to_multiset().remove(x),` |
| probe `assert(w@ == w0.drop_last());` | ✓ known |
| off R5 `assert(w0 =~= w@.push(x));` | ✗ postcondition `final(w)@.to_multiset() == old(w)@.to_multiset().remove(x),` · ✘ `(mut_ref_future(old(w))).view().to_multiset() =~= (mut_ref_current(old(w))).view().to_multiset().remove(x)` |

`w.pop()` returns an `Option`; on a non-empty `w` it is `Some`, so `.unwrap()` is allowed. In the
exercise the pop comes right after `swap(v, 0, n - 1)`, so the value popped is the old root.

### A lemma for every index

**R6 · `assert forall|j: int| R(j) implies s[0] <= #[trigger] s[j] by { lemma(j); }`** changes the
**context**: inside the block `j` is arbitrary and `R(j)` is known, the lemma call gives the body,
and afterwards the whole `forall` is known. It turns a lemma about one index into a fact about all
of them. The `#[trigger]` is required here: `s[0]` has no bound variable, and Verus does not pick
`s[j]` by itself when the body also reads `s` at a fixed index, so without the mark it stops
before verifying with "Could not automatically infer triggers for this quantifier" (second probe).
Here the lemma
says that in a tray that steps up, slot 0 is the lightest. Placeholders: `s: Seq<u32>` with
`steps_up(s)`, the lemma `lemma_first_lightest(s, j)`.

| Experiment | Verifier |
|---|---|
| probe `assert(forall\|j: int\| 0 <= j < s.len() ==> s[0] <= #[trigger] s[j]);` | ✗ unknown |
| probe `assert forall\|j: int\| 0 <= j < s.len() implies s[0] <= s[j] by { lemma_first_lightest(s, j); }` | ✗ unknown (Verus stops before verifying: "Could not automatically infer triggers for this quantifier") |
| off R6 `lemma_first_lightest(s, j);` | ✗ assertion `assert forall\|j: int\| 0 <= j < s.len() implies s[0] <= #[trigger] s[j] by {` |

The first probe (a plain `assert`) shows the gap: the fact needs induction, which only the
lemma does. The second is the `assert forall` without `#[trigger]`. In the exercise the lemma is the given `lemma_root_min(old(v)@, i)`, and the
`assert forall` is about `old(v)`, so it can stand anywhere in the body. `old(v)` inside a body is
the Vec at the call, also after `swap` and `pop` changed `v`.

## Traps

- **Guard the bridge clause with `k > lo`.** At `k == lo` the edge into `k` starts below `lo`, so
  `heap_from` makes no claim about it; and spec `/` rounds down, so `parent(0) == -1` and `v@[-1]` is
  some unknown value.
- **`while` with a plain `invariant` forgets a `break`'s test.** `sift_down` has two exits; use
  `loop` with a loop `ensures` (R2), or `while` with `invariant_except_break` and `ensures`.
- **Test the right child's index before reading it** (R1): `l + 1 < n && v[l + 1] < v[l]`, not the
  other order.
- **`2 * k + 1` can overflow** unless `n < usize::MAX / 2` is restated in the loop's invariant (R3):
  the `requires` are not known inside the loop.
- **Start heapify's `i` at `n / 2` and decrement first.** `n / 2 - 1` is the last index with a
  child, but in `usize` `n / 2 - 1` underflows when `n < 2` (`n / 2 == 0`);
  `while i > 0 { i = i - 1; sift_down(v, i); }` does not.
- **`pop_min` on a one-entry heap leaves `v` empty.** `sift_down(v, 0)` requires `0 < v.len()`, so
  guard it with `if v.len() > 0`; the empty Vec is a heap by itself.
- **Call `swap`; do not exchange inline in the loop.** `swap`'s `ensures` carries the multiset fact
  into the loop (M079).
- **`final(v)` is a reference:** in `ensures` write `final(v)@` or `*final(v)`, never `final(v)`
  alone.
- **Mark the trigger in pop_min's `assert forall`.** `old(v)@[0] <= old(v)@[i]` without
  `#[trigger]` on `old(v)@[i]` stops Verus before verifying ("Could not automatically infer
  triggers"); the low-confidence notes are harmless, this error is not (R6).
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| the smaller of two, the second may be missing | `if b < n && w[b] < w[a] { b } else { a }` | R1 |
| a loop with several exits | `loop invariant J, ensures E, decreases … { … if … { break; } … }` | R2 |
| `2 * k + 1` cannot overflow | `invariant n < usize::MAX / 2, k < n,` | R3 |
| one more index per pass, walking down | `while i > 0 invariant P(i) … { i = i - 1; step(i); }`, `step` from `P(i + 1)` to `P(i)` | R4 |
| the multiset facts | `broadcast use vstd::seq_lib::group_to_multiset_ensures;` (first line) | R5 |
| the multiset after `pop` | `let ghost w0 = w@; let x = w.pop().unwrap(); assert(w0 =~= w@.push(x));` | R5 |
| a lemma at every index | `assert forall\|j: int\| R(j) implies s[0] <= #[trigger] s[j] by { lemma(j); }` (the `#[trigger]` is required) | R6 |
| the root is the minimum | `lemma_root_min(s, i)` (E093), inside an `assert forall` | R6 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
