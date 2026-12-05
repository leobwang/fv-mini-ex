# M159 · Index range scan returns the table-scan rows: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` and `proof fn` with `requires`/`ensures`, `for` loops with
invariants, `Vec` and its view `v@`, `Vec::new`/`push`, `spec fn`, `forall`/`exists`, and the Seq
operations `drop_last`, `subrange`, `push`, `contains`. The M037 unfolding step (R6 there) is used
again (R4 here).
**New here:** an induction lemma (a `proof fn` that calls itself), a `while` loop that stops early
on a `&&` guard, a sortedness `forall` with a two-term trigger, a lemma called inside
`assert forall … by { }`, and a witness assert for an `exists` goal.

**The table and its index (frozen in the exercise).** A heap file
`heap: Vec<Option<(u64, u64)>>` stores a table's rows by record id: `rid` is the position, and
`heap[rid] == Some((key, payload))` is a live row, `None` a free slot. A secondary index on the key
column, `idx: Vec<(u64, u32)>`, lists `(key, rid)` pairs.

- `sorted(idx)`: for positions `a < b`, `idx[a]` comes before `idx[b]` in (key, rid) order
  (key first, then rid). Keys may repeat (several rows with one key); pairs may not.
- `consistent(heap, idx)`: for every `(k, r)`, `idx.contains((k, r))` exactly when `r < heap.len()`,
  `heap[r]` is `Some`, and its key `(heap[r]->0).0` is `k`. (`o->0` is the value inside a `Some`.)
- `scan(s, lo, hi)`: walk `s` in order and keep `s[i].1` (the rid) whenever
  `lo <= s[i].0 < hi`. It peels off the **last** pair, like M037's `sum`.
- A **table scan** reads every row of `heap`. An **index range scan** walks `idx` in key order and
  stops at the first key `>= hi`. The second `ensures` of `range_scan` says the two find the same
  rows. (A real engine also seeks to the first key `>= lo` with a B+-tree descent; here the walk
  starts at position 0 and skips keys `< lo`. The spec pins the result, not the access path: a pass
  over all of `idx` also verifies, but stopping early is what makes it an index scan.)
- `lemma_scan_contains` (given, already proved): `scan(s, lo, hi).contains(rid)` exactly when
  `exists|k: u64| lo <= k < hi && s.contains((k, rid))`.

```
 idx (sorted):  (3,7) (5,2) (5,9) (8,1) (12,4) (12,6)      lo = 5, hi = 12
                skip   keep  keep  keep  stop: 12 >= hi, every later key is >= 12 too
 result: [2, 9, 1]  == scan(idx, 5, 12)
```

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M159` checks that.
To try a checkpoint on the exercise itself, work on a copy and run `tools/check-file <copy>`.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (in a lemma) | the lemma's `ensures` does not follow from what is known at the end | the induction hypothesis (R1), or an `=~=` that lines up two sequences (R2) |
| postcondition not satisfied (in `range_scan`) | the clause marked `failed this postcondition` is not known at the return | the invariant that carries it out of the loop (R4), or a lemma call after the loop (W2) |
| invariant not satisfied at end of loop body | one pass of the body does not keep the invariant | the unfolding step (R4) |
| precondition not satisfied (at a lemma call) | the lemma's `requires` is not known there | an invariant that supplies it, such as `j <= idx.len()` (R3) |
| assertion failed (on an `assert forall … by { }`) | the block does not prove the body for an arbitrary value | a lemma call in the block (R6), or a witness (R7) |
| a ✔/✘ tree under a failed `<==>` | the two directions split out; the marks are not reliable for one direction | try each direction as a probe |
| note: function body check: not all errors may have been reported | Verus stopped listing failures in that function (it appears when the scan invariant or the `lemma_scan_cut` call is missing) | fix the listed errors and rerun |
| note: automatically chose triggers … low confidence | information about a `forall`, not an error | nothing |

In the trees Verus writes `v.len()` as `spec_vec_len(v)`, `v[k]` as `v.view().index(k)`, and
`old(v)` for a parameter as passed in.

---

## Part 1 · `lemma_scan_cut`

Statement: when every pair of `s` from position `j` on has key `>= hi`, cutting that tail off does
not change the scan: `scan(s, lo, hi) == scan(s.subrange(0, j), lo, hi)`. `decreases s.len()` is
given, so the proof is an induction on `s`.

### The induction hypothesis

**R1 · a recursive call of the lemma, on `s.drop_last()`,** changes the **context**: the lemma's
`ensures` at `s.drop_last()` is known after the call. That is the induction hypothesis. The verifier
unfolds a recursive spec fn one level by itself (here `early(s, t)` into `early(s.drop_last(), t)`,
maybe with a push), but it never does induction: the fact about the shorter sequence must come from
the call. `decreases s.len()` makes the call legal, since `s.drop_last()` is shorter. The call's
`requires` are goals at the call, as for any lemma. Placeholders: the guide's sensor log
`s: Seq<(u32, u8)>` of (timestamp, sensor id), and `early(s, t)`, the sensor ids of readings with
timestamp `< t`.

| Experiment | Verifier |
|---|---|
| off R1 `r1_len(s.drop_last(), t);` | ✗ postcondition `early(s, t).len() <= s.len(),` |

### Lining up two sequences

**R2 · `assert(x =~= y);`** between two sequences built in different ways changes the **context**:
`x` and `y` are compared element by element, and afterwards `x == y` is known, so `early(x, t)` and
`early(y, t)` are known equal. Without it the verifier does not see that `s.subrange(0, s.len())` is
`s`: the equality is needed inside a spec fn argument, where `==` is not compared element by
element. In the exercise you need it twice: `s.subrange(0, j)` is `s` when `j == s.len()`, and
`s.drop_last().subrange(0, j)` is `s.subrange(0, j)` when `j < s.len()`. Placeholders: `s`, `t` as
in R1.

| Experiment | Verifier |
|---|---|
| probe `assert(s.subrange(0, s.len() as int).len() == s.len());` | ✓ known |
| off R2 `assert(s.subrange(0, s.len() as int) =~= s);` | ✗ postcondition `early(s.subrange(0, s.len() as int), t) == early(s, t),` |

The lengths agree, which the probe shows; equality of the sequences still needs the `=~=`.

### Worked combination

**W1 · R1 + R2:** readings that are all late, appended to a log, add nothing to `early`:
`early(s + u, t) == early(s, t)` when every `u[k].0 >= t`. Induction on `u`: the hypothesis (R1) is
about `s + u.drop_last()`, the goal unfolds `(s + u).drop_last()`, and one `=~=` says they are the
same sequence (R2). The base case (`u` empty) needs no step: for an empty `u` the verifier already
knows `s + u == s`, a built-in Seq fact. It does not know `s.subrange(0, s.len()) == s` that way.

| Experiment | Verifier |
|---|---|
| off W1 `w1_late_tail(s, u.drop_last(), t);` | ✗ postcondition `early(s + u, t) == early(s, t),` |
| off W1 `assert((s + u).drop_last() =~= s + u.drop_last());` | ✗ postcondition `early(s + u, t) == early(s, t),` |

The exercise is W1 with the tail kept inside `s`: write `s.subrange(0, j)` where W1 has `s`, and
recurse on `s.drop_last()` while `s.len() > j`.

## Part 2 · `range_scan`

Statement: given a sorted index `idx` consistent with `heap`, return `r` with
`r@ == scan(idx@, lo, hi)` (the rids in index order, repeats and all), and prove that a rid is in `r`
exactly when it is a live row of `heap` whose key lies in `[lo, hi)`.

### A loop that stops early

**R3 · `while j < v.len() && v[j].0 < t`** changes the **goal list** and the **context**. `&&`
tests its right side only when the left one holds, so the read `v[j]` is in bounds. The loop can
stop early, at the first late reading. After the loop the guard is false: `j == v.len()`, or
`v[j].0 >= t`. That says nothing about `j <= v.len()`, so that goes into the invariant. A `while`
needs `decreases`: `v.len() - j` shrinks on every pass. Placeholders: `v: &Vec<(u32, u8)>`,
`t: u32`, the counter `j: usize`.

| Experiment | Verifier |
|---|---|
| off R3 `j <= v.len(),` | ✗ postcondition `j <= v.len(),` · ✘ `j <= spec_vec_len(old(v))` |
| probe `assert(v[j as int].0 < t);` | ✓ known |
| probe `assert(j == v.len() \|\| v[j as int].0 >= t);` | ✓ known |

The first probe sits in the body (the guard holds there), the second after the loop (the guard
failed).

### What the loop has kept

**R4 · `w@ == early(v@.subrange(0, j as int), t)`** as a loop invariant changes the **goal list**:
"`w` is the filter of the readings scanned so far". Keeping it needs the M037 unfolding step,
`assert(v@.subrange(0, j + 1).drop_last() =~= v@.subrange(0, j as int));`: the longer prefix without
its last reading is the shorter prefix. The filter keeps a reading or skips it, and an `if` around
the push does the same. In the exercise the filter tests `lo <= key < hi`, but the loop has already
checked `key < hi` in its guard, so the `if` tests only `lo <= idx[j].0`. Placeholders: `v`, `t` as
in R3, a bound `n <= v.len()`.

| Experiment | Verifier |
|---|---|
| off R4 `w@ == early(v@.subrange(0, j as int), t),` | ✗ postcondition `w@ == early(v@.subrange(0, n as int), t),` |
| off R4 `assert(v@.subrange(0, j + 1).drop_last() =~= v@.subrange(0, j as int));` | ✗ invariant maintained `w@ == early(v@.subrange(0, j as int), t),` |

### Sortedness gives the rest of the index

**R5 · a sortedness `forall` with trigger `s[a], s[b]`** changes the **context** with no step of
yours. It fires wherever two reads `s[x]` and `s[y]` both appear. To prove a goal
`forall|k| j <= k < s.len() ==> s[k].0 >= t`, the verifier takes an arbitrary `k`; the terms `s[j]`
(from the `requires`) and `s[k]` fire the `forall`, giving `s[j].0 <= s[k].0`. So "every reading from
`j` on is late" follows from one late reading. In the exercise the same happens at the
`lemma_scan_cut(idx@, lo, hi, j as int)` call: its `requires` is such a `forall`, and the loop's exit
supplies `idx[j].0 >= hi`. `sorted` orders (key, rid) pairs, so `j < k` gives
`idx[j].0 <= idx[k].0` either way (a smaller key, or the same key with a smaller rid). Placeholders: `s: Seq<(u32, u8)>` with `in_time_order(s)` (timestamps never
go down).

| Experiment | Verifier |
|---|---|
| off R5 `in_time_order(s),` | ✗ postcondition `forall\|k: int\| j <= k < s.len() ==> (#[trigger] s[k]).0 >= t,` |
| probe `assert(s[s.len() - 1].0 >= t);` | ✓ known |

### One lemma call per value

**R6 · a lemma call inside `assert forall|x| P(x) by { lemma(x); }`** changes the **context**. In the
block `x` is arbitrary, the call gives the lemma's `ensures` at that `x`, and afterwards the `forall`
is known. A lemma called once gives its fact at one argument only. In the exercise:
`assert forall|rid: u32| … by { lemma_scan_contains(idx@, lo, hi, rid); … }`. Placeholders: `s` as in
R1, and R1's lemma `r1_len`, called for every `t`.

| Experiment | Verifier |
|---|---|
| off R6 `r1_len(s, t);` | ✗ assertion `assert forall\|t: u32\| (#[trigger] early(s, t)).len() <= s.len() by {` |

### A witness for `exists`

**R7 · `assert(cards.contains((b0, sl)));`** changes the **context** and supplies a witness. A goal
`exists|b| b < lim && cards.contains((b, sl))` is proved only when a term `cards.contains((x, sl))`
is already around for some `x`; the verifier does not search for `b`. The assert writes that term with
`x` = the book on the shelf. It also fires `agree`'s `forall`, whose trigger is `cards.contains(..)`,
so the assert itself verifies. In the exercise, `consistent` plays `agree`'s part, and the witness
is `idx@.contains(((heap[rid as int]->0).0, rid))`. Placeholders: the guide's library: `shelf[sl]` is
`Some(isbn)` when slot `sl` holds a book; the card catalog `cards` lists `(isbn, slot)` pairs;
`agree(cards, shelf)` says a card `(b, sl)` exists exactly when slot `sl` holds book `b`.

| Experiment | Verifier |
|---|---|
| probe `assert(exists\|b: u64\| b < lim && cards.contains((b, sl)));` | ✗ unknown |
| off R7 `assert(cards.contains((shelf[sl as int]->0, sl)));` | ✗ postcondition `exists\|b: u64\| b < lim && cards.contains((b, sl)),` |

The probe sits above the step, so it shows the gap the step closes.

### Worked combinations

**W2 · R3 + R4 + R5 + W1:** collect the readings before `t`, stopping at the first late one. The
loop has the `&&` guard (R3), the filter-so-far invariant and the unfolding step (R4). After the
loop, the rest of the log `u = v@.subrange(j, v.len())` is late (R5, no step); one `=~=` splits `v@`
into the scanned prefix plus `u`, and W1 drops `u`.

| Experiment | Verifier |
|---|---|
| off W2 `w@ == early(v@.subrange(0, j as int), t),` | ✗ postcondition `w@ == early(v@, t),` |
| off W2 `assert(v@.subrange(0, j + 1).drop_last() =~= v@.subrange(0, j as int));` | ✗ invariant maintained `w@ == early(v@.subrange(0, j as int), t),` |
| off W2 `assert(v@ =~= v@.subrange(0, j as int) + u);` | ✗ postcondition `w@ == early(v@, t),` |
| off W2 `w1_late_tail(v@.subrange(0, j as int), u, t);` | ✗ postcondition `w@ == early(v@, t),` |

**W3 · R7 inside a `<==>`:** under `agree`, slot `sl` is listed below `lim` exactly when it holds a
book below `lim`. The `==>` direction needs nothing: the `exists` in `listed_below` gives a card, and
`agree` turns it into the shelf fact. The `<==` direction needs the witness card (R7), under an `if`
on the right-hand side.

| Experiment | Verifier |
|---|---|
| off W3 `assert(cards.contains((shelf[sl as int]->0, sl)));` | ✗ assertion `assert forall\|sl: u32\| #[trigger] listed_below(cards, lim, sl) <==>` · ✘ `listed_below(cards, lim, sl)` |

The tree marks both directions `✘` here; only the `<==` direction is really missing.

The exercise's step 5 is W3 with the lemma call of R6 first: `listed_below`'s body is known to the
verifier, but `scan`'s membership is known only through `lemma_scan_contains`.

## Traps

- **The verifier never does induction.** `scan(s.drop_last(), …)` facts come from a recursive call
  of the lemma (R1), not from unfolding.
- **`==` inside a spec fn argument is not compared element by element.** `scan(x, …) == scan(y, …)`
  needs `assert(x =~= y);` first (R2), even when `x` and `y` are clearly the same sequence.
- **The `while` guard does not keep `j <= idx.len()`.** Put it in the invariant (R3), or the
  `lemma_scan_cut` call fails its `requires 0 <= j <= s.len()`.
- **`subrange` takes `int`.** Write `idx@.subrange(0, j as int)`; `j + 1` in spec code is already an
  `int`, so `idx@.subrange(0, j + 1)` needs no cast. The lemma call takes `j as int`: a bare `j`
  is rustc error E0308, "mismatched types", reported before verification.
- **No exec chained comparison.** In the body write `lo <= idx[j].0`; `lo <= idx[j].0 < hi` is
  spec-only ("cannot use `vstd::prelude::spec_chained_cmp` in executable context").
- **`->0.0` does not parse** (`0.0` is read as a float): write `(heap[rid as int]->0).0`.
- **One lemma call proves one instance.** The second `ensures` is a `forall` over `rid`, so the call
  goes inside `assert forall … by { }` (R6).
- **The witness must be written out** (R7). Without
  `assert(idx@.contains(((heap[rid as int]->0).0, rid)));` the `<==` direction fails.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| the induction hypothesis | `lemma(s.drop_last(), …);` inside `if s.len() > … { }` | R1 |
| two sequences equal inside a spec fn argument | `assert(s.drop_last().subrange(0, j) =~= s.subrange(0, j));` | R2 |
| a loop that stops at the first key `>= hi` | `while j < idx.len() && idx[j].0 < hi invariant j <= idx.len(), … decreases idx.len() - j` | R3 |
| "r is the filter of the prefix" | `invariant r@ == scan(idx@.subrange(0, j as int), lo, hi)` plus the unfolding `=~=` in the body (only `j` needs `as int`) | R4 |
| every later key is `>= hi` | nothing: `sorted` fires on `idx[j]` and `idx[k]` | R5 |
| call a lemma after the loop | `proof { lemma_scan_cut(idx@, lo, hi, j as int); }`: the `usize` `j` needs `as int` for an `int` parameter (without it: rustc E0308 "mismatched types", before verification) | R5 |
| a lemma at every value | `assert forall\|x: T\| P(x) by { lemma(x); }` | R6 |
| prove an `exists` / `contains` goal | `assert(s.contains(witness));` | R7 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
