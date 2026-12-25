# E114 · B+-tree leaf split (copy-up): cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is function or lemma **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: functions with `requires`/`ensures`, `if-then-else` expressions,
sequences, `s + t`, `|s|` and `x in s`. **New here:** a tuple result and the destructuring
`var (l, sep, r) := e; F` in an `ensures`, slices `s[..k]` and `s[k..]` and the facts they come
with, using an all-pairs order fact on a slice, and the B+-tree model that the B+-tree problems
of the storage topic share: fan-out 3, leaves of 1 or 2 strictly sorted keys, and copy-up.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails), or the error it causes |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny E114` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: one conjunct of the `ensures`) | the tuple returned breaks that conjunct. Only the first failing conjunct of a `&&` chain is reported; fix it and the next one may appear | the right slice or the right separator for that part (R2) |
| lower bound out of range | a slice `s[k..]` where `0 <= k <= \|s\|` is not known | a cut point inside the sequence (R2) |
| upper bound below lower bound or above length of sequence | a slice `s[..k]` where `0 <= k <= \|s\|` is not known | the same |
| assertion might not hold | the asserted fact is not known there (or is false) | the step that would supply it |

---

## Part 1 · `SplitLeaf`

Statement: a **B+-tree** is a search tree used as a database index. All keys live in the
**leaves**; an internal node holds only **separators**, and a search for key `k` goes to the child
left of a separator `sep` when `k < sep` and to the right when `k >= sep`. The **fan-out** (the
maximum number of children of a node) is 3 here, so a leaf holds 1 or 2 keys, in strictly
increasing order: `StrictlySorted(s)` says `s[i] < s[j]` for every pair of positions `i < j`.
Inserting a third key **overflows** the leaf, and it splits in two. `SplitLeaf(keys)` takes the 3
sorted keys and returns the triple `(l, sep, r)`: the left leaf `l`, the separator `sep` for the
parent, and the right leaf `r`. The `ensures` pins it down: `l + r == keys` (no key lost,
duplicated or reordered), each leaf has 1 or 2 keys, `sep == r[0]`, and every key of `l` is below
`sep`. That is **copy-up**: the separator is a copy of `r`'s first key, which stays in `r`, since
in a B+-tree the data is in the leaves only. A **B-tree** splits the other way (**push-up**, W1):
the middle key moves up and is in neither half. Two answers satisfy the `ensures` (cut after the
first key or after the second); the B+-tree problems of this topic use the same fan-out-3 model,
and the hard insert problem uses this split for leaves and the push-up split for internal nodes.

### Returning three values

**R1 · a tuple result and `var (lo, hi) := e; F`** changes the **context**. A function can return
several values as one tuple, built with `(x, y)` and read with `p.0`, `p.1`. Writing
`var (lo, hi) := p;` (as a statement, or inside an `ensures` followed by `;` and a formula) names
the parts: afterwards `lo == p.0` and `hi == p.1` are known. The names follow the **order** of the
parts, not their meaning. Placeholders: `R1_MinMax(x, y)` returns the pair (smaller, larger); the
probes are in the lemma `R1_tuple(x, y)` after `var (lo, hi) := p;`.

| Experiment | Verifier |
|---|---|
| probe `assert lo == p.0 && hi == p.1;` | ✓ known |
| probe `assert lo <= hi;` | ✓ known |
| probe `assert p == (hi, lo);` | ✗ unknown |

The second probe is `R1_MinMax`'s `ensures`, read through the names. The third probe swaps the
order: a tuple in the wrong order is a different value.

### Cutting the keys

**R2 · slices `s[..k]` and `s[k..]`** change the **goal**: each adds `0 <= k <= |s|` where it is
written. They change the **context** too, with no step: the lengths are known,
`s[..k] + s[k..] == s`, and the first element of `s[k..]` is `s[k]`. Cutting at `k` and also
dropping `s[k]` (taking `s[..k]` and `s[k + 1..]`) loses an element. Placeholders: `s: seq<int>`,
`k` with `0 <= k < |s|`, in the lemma `R2_slices(s, k)`.

| Experiment | Verifier |
|---|---|
| probe `assert s[..k] + s[k..] == s;` | ✓ known |
| probe `assert \|s[..k]\| == k && \|s[k..]\| == \|s\| - k;` | ✓ known |
| probe `assert s[k..][0] == s[k];` | ✓ known |
| probe `assert s[..k] + s[k + 1..] == s;` | ✗ unknown |
| probe `var t := s[k + 2..];` | ✗ "lower bound out of range" |

The first and third probes are the whole of copy-up: two slices at one cut point give the keys
back, and the right slice starts with the key at the cut. The fourth is push-up's shape. The last
fails on the slice itself: `k + 2` may be past the end.

### Keys below the separator

**R3 · an all-pairs order fact on a slice** changes the **context**. With `Ascending(s)` (every
pair of positions in order, like the exercise's `StrictlySorted`), every element of `s[..k]` is
below `s[k]`, and `s[k]` is the smallest element of `s[k..]`, both with no step: `x in s[..k]`
gives a position `j < k` with `s[j] == x`, and the `forall` compares positions `j` and `k`.
Placeholders: `s: seq<int>`, `0 <= k < |s|`, the lemma `R3_below(s, k)`.

| Experiment | Verifier |
|---|---|
| off R3 `requires Ascending(s)` | ✗ postcondition `ensures forall x :: x in s[..k] ==> x < s[k]` |
| probe `assert forall x :: x in s[k..] ==> s[k] <= x;` | ✓ known |
| probe `assert forall x :: x in s[k..] ==> s[k] < x;` | ✗ unknown |

The two probes are the B+-tree search rule: `s[k]` is itself in `s[k..]`, so the keys right of the
separator are `>=` it, not `>`. In the exercise, `StrictlySorted(keys)` in the `requires` plays the
role of the R3 step.

### Worked combination

**W1 · R1 + R2 + R3:** the B-tree split (push-up). A B-tree keeps keys in internal nodes too, so a
node `s` of 3 sorted keys splits into two one-key nodes `a` and `b`, and the middle key `m` moves
up and is in **neither** half: `a + [m] + b == s`. Slices for the halves (R2), one tuple for the
result (R1), the order of the halves from `Ascending` (R3). `Node` is `seq<int>`, the keys of one
node. The probes are in the lemma `W1_contrast(s)`, after `var (a, m, b) := W1_PushUp(s);`.

| Experiment | Verifier |
|---|---|
| off W1 `requires Ascending(s)` | ✗ postcondition `(forall x :: x in a ==> x < m)` · ✗ postcondition `(forall x :: x in b ==> m < x)` |
| probe `assert a + [m] + b == s;` | ✓ known |
| probe `assert a + b == s;` | ✗ unknown |
| probe `assert m in b;` | ✗ unknown |

The last two probes are where push-up and copy-up part. The exercise's `ensures` asks for
`l + r == keys` and `sep == r[0]`: the separator is copied up and stays in the right leaf, so the
right half starts at the cut point itself instead of one past it.

## Traps

- **Push-up is not copy-up.** `(keys[..1], keys[1], keys[2..])` is a correct B-tree split and
  fails here: "a postcondition could not be proved", related location `l + r == keys`, because
  the middle key is in neither leaf.
- **The separator comes from the right leaf.** Taking the largest key of the left leaf,
  `(keys[..2], keys[1], keys[2..])`, fails at `sep == r[0]`. With that convention a search would
  have to send `k <= sep` left, which is not the rule here (`k < sep` left, `k >= sep` right).
- **Only the first failing conjunct is reported.** The `ensures` is one `&&` chain, so the stub
  `([], 0, [])` reports only `l + r == keys`, although `1 <= |l|` and `1 <= |r|` fail too. Fix one
  conjunct and look again.
- **Tuple order matters.** The `ensures` names the parts `(l, sep, r)` in that order. Returning
  `(keys[2], keys[..2], keys[2..])` is rejected before verification: "Function body type mismatch
  (expected (`seq<int>`, int, `seq<int>`), got (int, `seq<int>`, `seq<int>`))".
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| return three values | `(l, sep, r)` with result type `(seq<int>, int, seq<int>)` | R1 |
| name the parts of a tuple | `var (l, sep, r) := F(x); …` (then `l == F(x).0`, …) | R1 |
| the first k elements / the rest | `s[..k]` / `s[k..]`, only where `0 <= k <= \|s\|` is known | R2 |
| the two slices give s back | `s[..k] + s[k..] == s` (known, no step) | R2 |
| first element of the right part | `s[k..][0] == s[k]` (known, no step) | R2 |
| prefix below the cut key | from an all-pairs order fact, no step | R3 |
| B+-tree leaf split (copy-up) | separator = first key of the right leaf, and it stays there | R2, R3 |
| B-tree node split (push-up) | `(s[..1], s[1], s[2..])`: the middle key leaves both halves | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
