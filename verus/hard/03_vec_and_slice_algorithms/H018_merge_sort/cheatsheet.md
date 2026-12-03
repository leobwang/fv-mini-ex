# H018 · Merge sort: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `while` and `for` loops with invariants,
`u32`/`u64`/`usize`, `Vec` and its view `v@`, `Seq` and `subrange`, `spec fn`, `proof fn`, lemma calls
in `proof { … }` blocks, sequence extensionality `assert(s =~= t);`. **New here:** multisets of
sequences (`to_multiset`, `add`, `insert`), `lemma_multiset_commutative`, `broadcast use` of a vstd
lemma group (and its scope), `decreases` on exec loops and on recursive exec functions, the last
element `s.last()`, the overflow-safe midpoint.

A **multiset** is a set that counts repetitions: `s.to_multiset().count(x)` is how many times `x`
occurs in `s`. `m1.add(m2)` is the union that adds the counts, and `m.insert(x)` is `m` with one more
`x`. Two sequences have the same multiset exactly when one is a permutation of the other, which is
why a sort spec asks for it.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H018` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the end does not imply that clause | an `assert`, a lemma call or an invariant that supplies the missing fact |
| invariant not satisfied before loop | the invariant is false at the start | a fact needed at `i = 0` (for multisets: `broadcast use`, R2) |
| invariant not satisfied at end of loop body | invariant + guard at the start of the body, then the body, do not give the invariant again | a step in the body (R3, `broadcast use` in the body), or a stronger invariant (R5) |
| loop must have a decreases clause | an exec `while` loop has no termination measure | `decreases e` after the invariants (R4) |
| recursive function must have a decreases clause | an exec fn calls itself and has no termination measure | `decreases e` in the signature (R6) |
| possible arithmetic underflow/overflow | an exec `+ - *` may leave its type's range | `lo + (hi - lo) / 2` instead of `(lo + hi) / 2` (R6) |
| assertion failed | the asserted fact is not known there | the step that would supply it |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved. A multiset equality shows `=~=` and "datatype is opaque here" | look at the `✘` part only |
| note: automatically chose triggers for this expression … low confidence | information about a `forall`, not an error; only the `verification results:: N verified, M errors` line counts | nothing |

In the trees Verus writes `v.len()` as `spec_vec_len(v)`, `v@` as `v.view()` and `v[k]` as
`v.view().index(k)`; `old(v)` is `v` at the start of the function.

---

## Part 1 · `merge_sort`

Statement: return a new `Vec<u64>` `r` that is sorted (`s[i] <= s[j]` whenever `i <= j`) and has the
same multiset as `v`. The milestones split the work: `lemma_split_multiset` (the multiset of a range
is the union of the multisets of its two halves), `merge` (two sorted Vecs into one), and
`sort_range` (sort `v[lo..hi)` recursively). `merge_sort` is then `sort_range` on all of `v`.

### The multiset of a concatenation

**R1 · `vstd::seq_lib::lemma_multiset_commutative(a, b);`** changes the **context**: afterwards
`(a + b).to_multiset() == a.to_multiset().add(b.to_multiset())` is known. The verifier never derives
this alone; it is a proof by induction inside vstd. To use it on a range, first show with `=~=` that
the range IS a concatenation of two smaller ranges (W1). Placeholders: `a b: Seq<u8>`, `x: u8`.

| Experiment | Verifier |
|---|---|
| probe `assert((a + b).to_multiset() =~= a.to_multiset().add(b.to_multiset()));` | ✗ unknown |
| off R1 `vstd::seq_lib::lemma_multiset_commutative(a, b);` | ✗ postcondition `(a + b).to_multiset().count(x) == a.to_multiset().count(x) + b.to_multiset().count(x)` |

The probe sits before the call, so it asks what is known without the lemma: nothing.

### Multisets of growing prefixes

**R2 · `broadcast use vstd::seq_lib::group_to_multiset_ensures;`** changes the **context** for the
rest of the function: `s.push(x).to_multiset() == s.to_multiset().insert(x)` (one more `x`) and
`s.to_multiset().len() == s.len()` (so an empty sequence has the empty multiset), for every `s`, `x`.
A loop body does **not** see a `broadcast use` written before the loop; write it again in the body
(W2 shows both). Placeholders: `s: Seq<u8>`, `x: u8`.

| Experiment | Verifier |
|---|---|
| off R2 `broadcast use vstd::seq_lib::group_to_multiset_ensures;` | ✗ postcondition `s.push(x).to_multiset().count(x) == s.to_multiset().count(x) + 1` |
| probe `assert(Seq::<u8>::empty().to_multiset().len() == 0);` | ✓ known |

**R3 · `assert(s.subrange(0, k + 1) =~= s.subrange(0, k).push(s[k]));`** changes the **context**. R2
speaks about `push`, but a loop's invariant speaks about prefixes `subrange(0, k)`. Equal sequences
have equal multisets, so first show that the longer prefix IS the shorter one with `s[k]` pushed
(element by element, `=~=`); then R2's push fact applies to it. Placeholders: `s: Seq<u8>`, `k: int`
with `0 <= k < s.len()`.

| Experiment | Verifier |
|---|---|
| probe `assert(s.subrange(0, k + 1).to_multiset().len() == k + 1);` | ✓ known |
| off R3 `assert(s.subrange(0, k + 1) =~= s.subrange(0, k).push(s[k]));` | ✗ postcondition `s.subrange(0, k + 1).to_multiset() == s.subrange(0, k).to_multiset().insert(s[k])` |

The probe shows that R2 alone already gives the length of the longer prefix's multiset (its
`len` fact needs no `push`), but not which element was added.

### A loop with two cursors

**R4 · `while i < n || j < m` with `decreases n + m - i - j`** changes the **goal list**: an exec
`while` loop must have a termination measure `e`, and each pass must keep `e >= 0` and make it
smaller. With two cursors that each pass advances one of, the measure is the work left. After the
loop, the negated guard `i >= n && j >= m` and the invariant `i <= n, j <= m` give `i == n` and
`j == m`. Placeholders: `n m: u32`, cursors `i j: u32`, a step counter `c: u64`.

| Experiment | Verifier |
|---|---|
| off R4 `decreases n + m - i - j,` | ✗ termination `while i < n \|\| j < m` |
| probe `assert(i == n && j == m);` | ✓ known |

### Staying sorted

**R5 · `w.len() > 0 ==> w@.last() <= m`** in the invariant changes the **goal list**: one more
invariant to keep, and in exchange pushing a value `>= m` keeps the Vec in order, since everything
already in `w` is `<=` its last element. `w@.last()` is `w@[w.len() - 1]`; it means something only
when `w.len() > 0`, hence the guard. In the guide, `m` is a running maximum and the order is
`ascending` (`i < j`). Placeholders: `v: &Vec<u64>`, the result `w: Vec<u64>`, `m: u64`.

| Experiment | Verifier |
|---|---|
| off R5 `w.len() > 0 ==> w@.last() <= m,` | ✗ invariant maintained `ascending(w@)` |
| probe `assert(w@.last() == m);` | ✓ known |

### Recursion in exec code

**R6 · `decreases hi - lo` on a recursive exec fn** changes the **goal list**: an exec fn that calls
itself must have a measure in its signature, and each recursive call must make it smaller (and keep
it `>= 0`). Recursing on the halves `[lo, mid)` and `[mid, hi)` with `mid = lo + (hi - lo) / 2`,
the measure `hi - lo` shrinks on both calls as long as `hi - lo >= 2`. `(lo + hi) / 2` computes
`lo + hi` in `usize`, which can overflow. Placeholders: `v: &Vec<u64>`, `lo hi: usize` with
`lo < hi <= v.len()`.

| Experiment | Verifier |
|---|---|
| off R6 `decreases hi - lo,` | ✗ termination `fn r6_range_max(v: &Vec<u64>, lo: usize, hi: usize) -> (r: u64)` |
| probe `let bad: usize = (lo + hi) / 2;` | ✗ overflow `let bad: usize = (lo + hi) / 2;` · ✘ `lo + hi < 4294967296` · ✘ `lo + hi < 18446744073709551616` |

The two `✘` lines are Verus checking both possible sizes of `usize` (32 and 64 bits).

### Worked combinations

**W1 · R1 twice + `=~=`:** rotating a sequence (moving its first `k` elements to the back) keeps
its multiset. Show that `s` IS its front followed by its back, then R1 on both concatenations.

| Experiment | Verifier |
|---|---|
| off W1 `assert(s =~= s.subrange(0, k) + s.subrange(k, s.len() as int));` | ✗ postcondition `(s.subrange(k, s.len() as int) + s.subrange(0, k)).to_multiset() == s.to_multiset()` |
| off W1 `vstd::seq_lib::lemma_multiset_commutative(s.subrange(0, k), s.subrange(k, s.len() as int));` | ✗ postcondition `(s.subrange(k, s.len() as int) + s.subrange(0, k)).to_multiset() == s.to_multiset()` |
| off W1 `vstd::seq_lib::lemma_multiset_commutative(s.subrange(k, s.len() as int), s.subrange(0, k));` | ✗ postcondition `(s.subrange(k, s.len() as int) + s.subrange(0, k)).to_multiset() == s.to_multiset()` |

**W2 · R2 + R3 + R4:** append `b` after `a` into a new Vec `w` with one loop and two cursors, and
prove that `w`'s multiset is `a`'s plus `b`'s. Invariant: `w`'s multiset is the union of the two
prefixes consumed so far. The multiset facts are needed twice: before the loop (the invariant at the
start) and in the body (which does not see the first). In the body, R3's `=~=` on the prefix that
grows; after the loop, each prefix is the whole Vec.

| Experiment | Verifier |
|---|---|
| off W2 `proof { broadcast use vstd::seq_lib::group_to_multiset_ensures; }` | ✗ invariant on entry `w@.to_multiset() == a@.subrange(0, i as int).to_multiset().add(b@.subrange(0, j as int).to_multiset())` |
| off W2 `w@.to_multiset() == a@.subrange(0, i as int).to_multiset().add(b@.subrange(0, j as int).to_multiset()),` | ✗ postcondition `w@.to_multiset() == a@.to_multiset().add(b@.to_multiset())` |
| off W2 `broadcast use vstd::seq_lib::group_to_multiset_ensures;` | ✗ invariant maintained `w@.to_multiset() == a@.subrange(0, i as int).to_multiset().add(b@.subrange(0, j as int).to_multiset())` |
| off W2 `assert(a@.subrange(0, i + 1) =~= a@.subrange(0, i as int).push(a[i as int]));` | ✗ invariant maintained `w@.to_multiset() == a@.subrange(0, i as int).to_multiset().add(b@.subrange(0, j as int).to_multiset())` |
| off W2 `assert(b@.subrange(0, j + 1) =~= b@.subrange(0, j as int).push(b[j as int]));` | ✗ invariant maintained `w@.to_multiset() == a@.subrange(0, i as int).to_multiset().add(b@.subrange(0, j as int).to_multiset())` |
| off W2 `assert(a@.subrange(0, a.len() as int) =~= a@);` | ✗ postcondition `w@.to_multiset() == a@.to_multiset().add(b@.to_multiset())` |
| off W2 `assert(b@.subrange(0, b.len() as int) =~= b@);` | ✗ postcondition `w@.to_multiset() == a@.to_multiset().add(b@.to_multiset())` |

`merge` is W2's loop with a different choice of which head to take (the smaller one) and R5's
invariant on top, so that the output is sorted as well.

## Traps

- **Recursion in exec code needs its own `decreases` clause, just like a loop** (R6). Without it
  Verus refuses the function before verifying anything.
- **Exec `while` loops need `decreases` too** (R4); the measure for two cursors is the work left.
- **A `broadcast use` before a loop is not seen inside the loop body** (R2, W2). Write it again as
  the first line of the body, or the multiset invariant is "not satisfied at end of loop body".
- **`to_multiset` does not see through `subrange`** (R3). Rewrite the longer prefix as the shorter
  one with `push` (`=~=`) before each push in the loop.
- **When a result IS a range, compare sequences, not multisets.** In `sort_range`'s base cases one
  `=~=` between the range and the result's sequence makes the multisets equal at once.
- **`(lo + hi) / 2` can overflow** in `usize`; write `lo + (hi - lo) / 2` (R6).
- **`s.last()` needs `s.len() > 0`.** Guard the last-element invariant with `r.len() > 0 ==> …`
  (R5), and guard each head with `i < a.len()` / `j < b.len()`.
- **`requires` are forgotten inside loops:** restate `sorted(a@)` and `sorted(b@)` in `merge`'s
  invariant, or the last-element invariant cannot be kept.
- **After a loop the prefix is not yet the whole sequence:** `assert(a@.subrange(0, a.len() as int) =~= a@);`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| multiset of a concatenation | `vstd::seq_lib::lemma_multiset_commutative(a, b);` | R1 |
| a range as two halves | `assert(s.subrange(lo, hi) =~= s.subrange(lo, mid) + s.subrange(mid, hi));` | W1 |
| multiset facts for `push` and `len` | `broadcast use vstd::seq_lib::group_to_multiset_ensures;` (again inside each loop body) | R2 |
| the multiset of a prefix that grew | `assert(s.subrange(0, k + 1) =~= s.subrange(0, k).push(s[k]));` | R3 |
| a loop over two Vecs | `while i < a.len() \|\| j < b.len() invariant … decreases a.len() + b.len() - i - j` | R4 |
| pushing keeps the Vec sorted | `invariant w.len() > 0 ==> w@.last() <= next` | R5 |
| a recursive exec fn | `decreases hi - lo` in the signature | R6 |
| the midpoint without overflow | `let mid = lo + (hi - lo) / 2;` | R6 |
| the multiset of two consumed prefixes | `invariant w@.to_multiset() == a@.subrange(0, i as int).to_multiset().add(…)` | W2 |
| a prefix that is the whole Vec | `assert(a@.subrange(0, a.len() as int) =~= a@);` | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
