# M079 · Binary heap push by sift-up: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `while` loops with invariants and
`decreases`, `u32`/`u64`, `Vec` and its view `v@`, `v.set`, `spec fn`; `old(v)`/`final(v)` on a
`&mut` parameter; `Seq::to_multiset` and `broadcast use` (E031); the heap's `parent` and `is_heap`
(E093). **New here:** the multiset after `push` and after an exchange, a `&mut Vec` helper whose
`ensures` carries the multiset, a loop condition that reads the `Vec` with a halving index, and an
invariant that holds everywhere except at the index the loop is working on.

- A **binary min-heap** keeps a tree in a sequence: index `0` is the root, and the entry at index
  `i > 0` has its parent at `parent(i) = (i - 1) / 2`, so the children of `k` are `2k + 1` and
  `2k + 2`. `is_heap(s)` says every **edge** (a pair `parent(i)`, `i`) is in order:
  `s[parent(i)] <= s[i]`.
- `s.to_multiset()` is the **multiset** of `s`: which values it holds and how many times each,
  ignoring order. `m.insert(x)` is `m` with one more copy of `x`.
- **Sift-up**: put the new value at the end, then exchange it with its parent while the parent is
  larger. Each exchange moves it one level up.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M079` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied, with `✘` on a `….to_multiset() =~= …` line | the multiset facts are not known in this fn | `broadcast use vstd::seq_lib::group_to_multiset_ensures;` as the body's first line (R1) |
| invariant not satisfied before loop, on the multiset invariant | after `push`, the verifier does not know the new multiset | the same `broadcast use` line, before the `push` (R1) |
| invariant not satisfied at end of loop body, on the multiset invariant | the loop body exchanged two entries inline, and the multiset was lost | call the helper whose `ensures` states the multiset (R2, W1) |
| invariant not satisfied at end of loop body, on the except-at-k invariant | after the exchange, some edge that the invariant covers is out of order, or not known to be in order | find which edge the exchange changed that no clause speaks about, and add a clause for it (R4) |
| precondition not satisfied, at a read `v[..]` in the loop condition | the index is not known to be valid: the condition sees only the invariant | `k < v.len()` in the invariant (R3) |
| loop must have a decreases clause | a `while` loop without a measure; reported before verification | `decreases k,` after the invariants (R3) |
| postcondition not satisfied, at a loop with `break` | a `while` with a `break` and a plain `invariant` knows nothing after a `break` | put the stop test in the `while` condition (R3), or use `invariant_except_break` plus a loop `ensures` |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |
| `(errors above the tail; ./check -v shows everything)`, then lines `error: … --> file:line:column` | plain `./check verus M079` prints the last 25 lines of a failing run; an error that starts above them is listed here by its message and location, so its source lines and ✔/✘ tree can be missing. It hides trigger notes and says how many | read the listed errors first, or rerun as `./check -v verus M079`, which prints the whole output |
| note: automatically chose triggers for this expression … low confidence | information about a `forall`, not an error; only the `verification results:: N verified, M errors` line counts | nothing; or write `#[trigger]` on the terms, as `is_heap` does |

In the trees Verus writes `*old(v)` as `mut_ref_current(old(v))` and `*final(v)` as
`mut_ref_future(old(v))`; `v[k]` is `v.view().index(k)`. The parameters appear as `old(k)`,
`old(t)`.

---

## Part 1 · `swap`

Statement: exchange `v[i]` and `v[j]` in place, for valid indexes `i`, `j`. The `ensures` gives the
new `v@` as two updates of the old one, and says the multiset is unchanged.

The guide's objects, used as placeholders in every entry: a row of mugs `w: Vec<u32>`, where `w[i]`
is the temperature of the mug at place `i`. A mug is **cold** when its temperature is below 100.
`w@.to_multiset()` is which mugs are on the counter, ignoring their places.

### The multiset after a push

**R1 · `broadcast use vstd::seq_lib::group_to_multiset_ensures;`** changes the **context**: vstd's
`to_multiset` facts become known in this fn. Without it, `w.push(t)` gives only the sequence fact
`w@ == old(w)@.push(t)`; with it, also that the multiset gained one copy of `t` (`.insert(t)`).
Write it as the first line of the body. Placeholders: `w: &mut Vec<u32>`, the new mug `t`.

| Experiment | Verifier |
|---|---|
| off R1 `broadcast use vstd::seq_lib::group_to_multiset_ensures;` | ✗ postcondition `final(w)@.to_multiset() == old(w)@.to_multiset().insert(t),` · ✘ `(mut_ref_future(old(w))).view().to_multiset() =~= (mut_ref_current(old(w))).view().to_multiset().insert(old(t))` |
| probe `assert(w@ == old(w)@.push(t));` | ✓ known |

### Exchanging two places

**R2 · read both values, then two `w.set` calls** change the **context**: `w@` is the old `w@` with
two updates, place `k - 1` gets the old `w[k]` and place `k` the old `w[k - 1]`. The verifier gets
that sequence fact from the two sets by itself. The multiset is unchanged, but only with R1's group
switched on: it says how each update changes the multiset, and that the value taken out was there.
A fn whose `ensures` states both facts is the form a loop can use (W1). Placeholders: `w`, a place
`0 < k < w.len()`.

| Experiment | Verifier |
|---|---|
| off R2 `broadcast use vstd::seq_lib::group_to_multiset_ensures;` | ✗ postcondition `final(w)@.to_multiset() == old(w)@.to_multiset(),` · ✘ `(mut_ref_future(old(w))).view().to_multiset() =~= (mut_ref_current(old(w))).view().to_multiset()` |
| off R2 `w.set(k, a);` | ✗ postcondition `final(w)@ == old(w)@.update(k - 1, old(w)@[k as int]).update(k as int, old(w)@[k - 1]),` · ✗ postcondition `final(w)@.to_multiset() == old(w)@.to_multiset(),` |

Without the second set, place `k` keeps its old value, so neither the sequence nor the multiset is
right.

## Part 2 · `push`

Statement: given a heap `v` with fewer than `usize::MAX` entries, add `x` so that the result is a
heap and its multiset is the old one plus one copy of `x`. `*old(v)` is the heap at the call,
`*final(v)` the heap at the return.

### A loop condition that reads the Vec

**R3 · `while k > 0 && w[k / 2] >= 100` with `invariant k < w.len()` and `decreases k`** changes
the **goal list**. The reads `w[..]` in the condition are index goals, and the condition is checked
with only the invariant known, so the invariant must make the indexes valid. `decreases k` is the
loop's measure: each pass must make `k` smaller, and `k / 2 < k` for `k > 0`. After the loop the
verifier knows the condition is false: `k == 0`, or the mug at `k / 2` is cold. In the exercise the
index read is the parent's, `(k - 1) / 2` on a `usize`; the verifier matches it with the spec
`parent(k)` by itself. Placeholders: `w: &Vec<u32>`, a start place `k0 < w.len()`.

| Experiment | Verifier |
|---|---|
| off R3 `k < w.len(),` | ✗ precondition `while k > 0 && w[k / 2] >= 100` · ✗ postcondition `k < w.len(),` |
| off R3 `decreases k,` | ✗ termination `while k > 0 && w[k / 2] >= 100` |
| probe `assert(!(k > 0 && w[(k / 2) as int] >= 100));` | ✓ known |

Without `decreases k,` Verus says "loop must have a decreases clause" and does not verify the fn.

### An invariant with one exception

**R4 · `forall|i: int| 0 <= i < w.len() && i != k ==> w[i] < 100`** changes the **goal list**: it
says "every place is fine except `k`", where `k` is the place the loop is working on. The loop then
has to keep the property only at places it is done with, and when `k` moves, the place it leaves
must have become fine. Here one hot mug at `k` is passed to the end of the row; every other mug is
cold, and at the end `k` is the last place. Placeholders: `w`, the hot mug's place `k`.

| Experiment | Verifier |
|---|---|
| off R4 `forall\|i: int\| 0 <= i < w.len() && i != k ==> w[i] < 100,` | ✗ postcondition `forall\|i: int\| 0 <= i < final(w).len() - 1 ==> final(w)[i] < 100,` · ✘ `(mut_ref_future(old(w))).view().index(i) < 100` |
| probe `assert(forall\|i: int\| 0 <= i < w.len() ==> w[i] < 100);` | ✗ unknown |
| probe `assert(w[k as int] < 100);` | ✓ known |

The first probe (inside the loop) shows why the exception is needed: place `k` holds the hot mug.
The second, after the exchange and before `k = k + 1`, shows that the place being left is fine.

In the mugs the property is about one place at a time. In a heap it is about **edges**, pairs
`parent(i)`, `i`: "heap except at k" leaves out the one edge into `k`. An exchange of `v[p]` and
`v[k]` (with `p = parent(k)`) changes every edge that touches `p` or `k`, not only the edge between
them. Check each one: the except-at-k clause, the old heap edges and the loop condition cover all
but one kind. That kind needs its own clause, and it matters only while `k > 0`.

### Worked combination

**W1 · R1 + R2 + R4:** put a mug of any temperature `t` at the end of the row, then pass it to the
front with R2's exchange. The invariant keeps the multiset (the old mugs plus `t`), kept by each call
to R2's fn, and "every mug but the one at `k` is cold". When the loop stops, `k == 0`.

| Experiment | Verifier |
|---|---|
| off W1 `w@.to_multiset() == old(w)@.to_multiset().insert(t),` | ✗ postcondition `final(w)@.to_multiset() == old(w)@.to_multiset().insert(t),` · ✘ `(mut_ref_future(old(w))).view().to_multiset() =~= (mut_ref_current(old(w))).view().to_multiset().insert(old(t))` |
| off W1 `forall\|i: int\| 0 <= i < w.len() && i != k ==> w[i] < 100,` | ✗ postcondition `forall\|i: int\| 0 < i < final(w).len() ==> final(w)[i] < 100,` · ✘ `(mut_ref_future(old(w))).view().index(i) < 100` |

`old(w)` inside the loop is still the row at the call, so the multiset invariant compares with the
start, not with the previous pass. The exercise adds the heap's relation between places: the
condition stops early (R3), and the except-at-k clause is about edges.

## Traps

- **Call `swap`, do not inline it in `push`'s loop.** Two inline `v.set` calls in the loop body,
  with the group switched on, still give "invariant not satisfied at end of loop body" on the
  multiset invariant. `swap`'s `ensures` carries the multiset fact into the loop.
- **Heap except at k is not enough by itself.** With only `k < v.len()`, the multiset and the
  except-at-k clause, the except-at-k clause is "not satisfied at end of loop body". List the edges
  the exchange touches (R4's last paragraph).
- **Guard any clause about `parent(k)` with `k > 0`.** Spec `/` rounds down, so `parent(0) == -1`,
  and `v@[-1]` is some unknown value: an unguarded clause about it is "not satisfied at end of loop
  body" once `k` reaches the root.
- **A `break` with a plain `invariant` forgets everything.** Putting the stop test inside the body
  as `if v[p] <= v[k] { break; }` gives "postcondition not satisfied" on `is_heap(final(v)@)`. Put
  the test in the `while` condition (R3), or use `invariant_except_break` with a loop `ensures`.
- **`requires` are not known inside the loop.** The loop needs none of them here: `is_heap(old(v)@)`
  is about the old Vec, and the invariant's except-at-k clause at the start is that fact for the
  entries `push` did not touch.
- **`final(v)` is a reference:** in `ensures` write `final(v)@` or `*final(v)`, never `final(v)`
  alone.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| the multiset after `push` or `set` | `broadcast use vstd::seq_lib::group_to_multiset_ensures;` (first line) | R1 |
| exchange two places | `let a = w[i]; let b = w[j]; w.set(i, b); w.set(j, a);` | R2 |
| keep the multiset across a loop | call a fn whose `ensures` states it; `invariant w@.to_multiset() == old(w)@.to_multiset().insert(t)` | R2, W1 |
| a loop that stops early on a read | `while k > 0 && w[..] … invariant k < w.len() … decreases k` | R3 |
| "fine everywhere except at k" | `forall\|i: int\| 0 <= i < w.len() && i != k ==> P(i)` | R4 |
| a clause about `parent(k)` | `k > 0 ==> …` | R4 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
