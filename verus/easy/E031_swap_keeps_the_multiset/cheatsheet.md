# E031 · Swap keeps the multiset: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `spec fn`, `proof fn` with `requires`/`ensures`, `assert`, and `Seq`
(`s[i]`, `s.len()`, `s.push(x)`, `s.remove(i)`). **New here:** multisets, `s.update(i, x)`,
`broadcast use` of a vstd lemma group, and calling one of vstd's broadcast lemmas directly.

- A **multiset** is a collection where order does not matter but copies do: `{1, 1, 2}` is not
  `{1, 2}`. `s.to_multiset()` is the multiset of `s`'s elements; `m.count(x)` is how many copies of
  `x` the multiset `m` holds.
- `m.insert(x)` is `m` with one more copy of `x`. `m.remove(x)` is `m` with one copy of `x` fewer;
  a count that is already 0 stays 0.
- `m.len()` is the total number of copies in `m`, so `s.to_multiset().len() == s.len()`.
- Two more Seq operations appear only in the name list of R1's group: `s.insert(i, a)` is `s` with
  `a` placed at position `i` (not the multiset `insert`), and `s.contains(a)` says `a` occurs in `s`.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E031` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under the `ensures`) | the multiset facts in force do not give the clause | `broadcast use vstd::seq_lib::group_to_multiset_ensures;` (R1) |
| assertion failed | the asserted fact is not known there | the step that would supply it; an `assert` above a `broadcast use` line runs without the group |
| `datatype is opaque here` under `note: diagnostics via expansion` | the clause is an equality of two multisets (shown as `=~=`), and nothing is known about `to_multiset` | switch on the lemma group (R1) |

In the tree, `old(s)` is the parameter `s` as passed in, `s.index(i)` is `s[i]`, and an `==` between
two multisets is shown as `=~=` (equal counts for every value).

---

## Part 1 · `swap_multiset`

Statement: swapping positions `i` and `j` of `s`, written as two updates
`s.update(i, s[j]).update(j, s[i])`, gives a sequence with the same multiset as `s`: every value
occurs in it as many times as in `s`. That is what "a permutation of `s`" means. `i` and `j` may be
equal.

### Switching on the multiset lemmas

**R1 · `broadcast use vstd::seq_lib::group_to_multiset_ensures;`** changes the **context**: from
that line to the end of the block, vstd's lemmas about `s.to_multiset()` are known (multisets,
`count`, `insert`, `remove` and `len` are defined under **New here**). Each lemma fires whenever
its trigger term (such as `s.push(x).to_multiset()`) appears. The group covers the `to_multiset`
of `s.push(x)`, `s.remove(i)`, the Seq `s.insert(i, a)` and `s.update(i, x)`, plus the facts about
its `len` and `contains`. Without it `to_multiset` is opaque and nothing about it is known. Inside
a `by { … }` block the group is in force only in that block; written at module level (outside any
`fn`) it is in force in the whole file.
Placeholders: `s: Seq<int>`, `x: int`.

| Experiment | Verifier |
|---|---|
| probe `assert(s.push(x).to_multiset() == s.to_multiset().insert(x));` | ✗ unknown |
| probe `assert(s.push(x).to_multiset() == s.to_multiset().insert(x)) by { broadcast use vstd::seq_lib::group_to_multiset_ensures; }` | ✓ known |
| off R1 `broadcast use vstd::seq_lib::group_to_multiset_ensures;` | ✗ postcondition `s.push(x).to_multiset().count(x) == s.to_multiset().count(x) + 1,` |
| probe `assert(s.to_multiset().len() == s.len());` | ✓ known |

The first probe sits above the `broadcast use` line, so the group is not in force yet.

### One update

**R2 · `s.update(i, x)` and `to_multiset_update`** change the **context**. `s.update(i, x)` is `s`
with position `i` replaced by `x`. vstd's lemma `to_multiset_update`, one member of R1's group,
can also be called like any lemma: `vstd::seq_lib::to_multiset_update(s, i, x);` adds
`s.update(i, x).to_multiset() == s.to_multiset().insert(x).remove(s[i])`: one copy of `x` in
(multiset `insert`), one copy of `s[i]` out (multiset `remove`). It does **not** say that `s` held a copy of `s[i]` to take out
(`count(s[i]) > 0`); that is another member, `to_multiset_contains`. The probe shows the gap;
a second call, `vstd::seq_lib::to_multiset_contains(s, s[i]);`, closes it. The group gives both.
Placeholders: `s: Seq<int>`, `i: int` with `0 <= i < s.len()`, `x: int` with `s[i] != x`.

| Experiment | Verifier |
|---|---|
| off R2 `vstd::seq_lib::to_multiset_update(s, i, x);` | ✗ postcondition `s.update(i, x).to_multiset().count(x) == s.to_multiset().count(x) + 1,` |
| probe `assert(s.update(i, x).to_multiset().count(s[i]) + 1 == s.to_multiset().count(s[i]));` | ✗ unknown |

### Worked combinations

**W1 · R1 on a chain of two operations:** `to_back(s, i) = s.remove(i).push(s[i])` has the same
multiset as `s`. The group fires once on the `push` (one copy of `s[i]` in) and once on the
`remove` (one copy out), and its `contains` lemma says `s` had that copy. One line does it all.

| Experiment | Verifier |
|---|---|
| off W1 `broadcast use vstd::seq_lib::group_to_multiset_ensures;` | ✗ postcondition `to_back(s, i).to_multiset() == s.to_multiset(),` |

The exercise is the same shape: a chain of two `update`s instead of `remove` and `push`.

## Traps

- **The lemmas exist but are off.** An empty body fails although vstd has every fact needed; one
  `broadcast use` line switches them on (R1).
- **One lemma is not enough here.** `broadcast use vstd::seq_lib::to_multiset_update;` alone fails
  on the exercise: taking `s[i]` out also needs "`s` contains `s[i]`" (R2's probe). Use the group.
- **`broadcast use` acts from its line on**, to the end of its block (R1's first probe). Inside a
  proof body it covers the rest of that body; at module level it covers the whole file, even the
  functions above it.
- **`i == j` needs no case split.** The group's facts hold for any valid positions.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| "a permutation of `s`" | `t.to_multiset() == s.to_multiset()` | R1 |
| switch on vstd's `to_multiset` lemmas | `broadcast use vstd::seq_lib::group_to_multiset_ensures;` | R1 |
| `s` with position `i` replaced by `x` | `s.update(i, x)` | R2 |
| one update's multiset fact, at given arguments | `vstd::seq_lib::to_multiset_update(s, i, x);` | R2 |
| a chain of `push`/`remove`/`update` keeps the multiset | the group, one line | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
