# M239 · Warp shuffle-down reduction: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `spec fn`, `proof fn` with `requires`/`ensures`, `int` and `nat`; `Seq`
with `s[i]`, `s.len()`, `subrange`, `+` (concatenation), `drop_last` and `Seq::new`; recursive spec
fns with `decreases`; `=~=` and the "peel off the last entry" unfolding (M037). **New here:** using
a given lemma about a concatenation on a contiguous range (R1); a lemma whose `requires` is a
pointwise `forall`, which the verifier proves from `Seq::new` and `subrange` index facts once the
right sequences are chosen (R2); unfolding a recursive spec fn one level further by mentioning the
inner call (R3); induction over powers of two with `decreases o` and a recursive call at `o / 2`
(R4); and the warp model this problem uses: a warp is a `Seq<int>` of 32 lane values, and a
shuffle round is a pure function of the values from before the round. **Banned:**
`reveal_with_fuel`, and `reveal_hide_`, the call it expands to. With fuel 6 for `reduce` and 33
for `sum` the verifier unfolds all five rounds and all 32 additions and closes `warp_reduce` by
brute force; `./check` reports either name as FAIL.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M239` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the end does not imply that clause | the missing lemma call (R1, R2), the missing mention (R3), or the missing recursive call (R4) |
| precondition not satisfied (on a lemma call) | the callee's `requires` are not known at the call; for a pointwise `forall` requires, the three sequences do not fit | pick the sequences that make it true (R2); the ✔/✘ tree shows the entry that fails |
| assertion failed (on a plain `assert`) | the fact is not known at that point | the step that would supply it, placed above the assert |
| could not prove termination (on a recursive call) | the `decreases` measure does not go down at that call | recurse at `o / 2` under `o > 1`, with `decreases o` (R4) |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` marks a part not proved | look at the `✘` part only |
| `note: recommendation not met` under `reduce(v, 16)[0]`, pointing into `seq.rs` | not an error: indexing recommends `0 <= 0 < reduce(v, 16).len()`, which the verifier does not see without unfolding `reduce`. It shows up only next to a real error (the empty stub prints it) | fix the real error; the note goes with it |
| `banned for this problem: reveal_with_fuel` or `reveal_hide_` (from `./check`) | the proof uses a banned name | prove it by induction instead (R4, W2) |

In the trees Verus writes `s[i]` as `s.index(i)` and an argument that was computed first as `tmp%`;
it writes every parameter as `old(x)`, also for a by-value parameter: `old(v)` is just `v`.

---

## Part 1 · `lemma_round_halves`

Statement: one round at offset `o` (with `1 <= o <= 16`) moves the total of the first `2 * o`
lanes into the first `o` lanes. In `round(v, o)`, lane `l` adds what it receives from lane `l + o`.
For `l < o` that lane exists, since `l + o < 2 * o <= 32`, so lane `l` ends with `v[l] + v[l + o]`:
the first `o` lanes after the round are the low half `v[0 .. o)` and the high half
`v[o .. 2 * o)` added entry by entry. (Lanes `o` and up hold other partial sums, some counted
twice; the lemma says nothing about them.)

### Gluing two ranges

**R1 · `assert(x + y =~= s);`** changes the **context**: afterwards `x + y == s` is known, so a
lemma stated about a concatenation `x + y` now speaks about `s`. To the verifier `peak(x + y)` and
`peak(s)` are different terms until it knows `x + y == s`, and it compares two sequences element by
element only when asked (`=~=`). In the guide the lemma is `lemma_peak_concat(x, y)`, which gives
`peak(x + y) == mx(peak(x), peak(y))`; the exercise's `lemma_sum_concat` is the same shape for
`sum`. Placeholders: `mx(x, y)`, the larger of `x` and `y`; `peak(s)`, the largest entry of
`s: Seq<nat>` (0 for an empty `s`); a cut point `j` with `0 <= j <= s.len()`.

| Experiment | Verifier |
|---|---|
| off R1 `lemma_peak_concat(s.subrange(0, j), s.subrange(j, s.len() as int));` | ✗ postcondition `peak(s) == mx(peak(s.subrange(0, j)), peak(s.subrange(j, s.len() as int))),` |
| probe `assert(peak(s.subrange(0, j) + s.subrange(j, s.len() as int)) == peak(s));` | ✗ unknown |
| off R1 `assert(s.subrange(0, j) + s.subrange(j, s.len() as int) =~= s);` | ✗ postcondition `peak(s) == mx(peak(s.subrange(0, j)), peak(s.subrange(j, s.len() as int))),` |

The probe sits between the two steps: after the lemma call alone, the verifier still does not
connect the concatenation with `s`.

### A lemma with a pointwise requires

**R2 · a call to a lemma whose `requires` is a `forall`** adds that `forall` to the **goal list**.
In the guide, `lemma_peak_pointwise(c, a, b)` needs equal lengths and
`forall|i| 0 <= i < c.len() ==> c[i] == mx(a[i], b[i])`, and gives
`peak(c) == mx(peak(a), peak(b))`; the exercise's `lemma_sum_add(c, a, b)` is the same shape with
`c[i] == a[i] + b[i]`. When `c` is built with `Seq::new` (or is a `subrange` of one) and `a`, `b` are
subranges, the verifier proves the `forall` by itself from `Seq::new(n, f)[i] == f(i)` and
`s.subrange(lo, hi)[i] == s[lo + i]` (first probe). The work is choosing `a`, `b`, `c` so that it is
true: with the wrong ones, the call fails (second probe). Placeholders: `fold(s, k)`, the `k`
entries `mx(s[i], s[i + k])`; `s` of length `2 * k`.

| Experiment | Verifier |
|---|---|
| probe `assert(forall\|i: int\| 0 <= i < k ==> fold(s, k)[i] == mx(s.subrange(0, k)[i], s.subrange(k, 2 * k)[i]));` | ✓ known |
| probe `lemma_peak_pointwise(fold(s, k), s.subrange(0, k), s.subrange(0, k));` | ✗ precondition `forall\|i: int\| 0 <= i < c.len() ==> #[trigger] c[i] == mx(a[i], b[i]),` · ✘ `tmp%.index(i) == mx(tmp%.index(i), tmp%.index(i))` |
| off R2 `lemma_peak_pointwise(fold(s, k), s.subrange(0, k), s.subrange(k, 2 * k));` | ✗ postcondition `peak(fold(s, k)) == mx(peak(s.subrange(0, k)), peak(s.subrange(k, 2 * k))),` |

### Worked combination

**W1 · R2 + R1:** one fold keeps the peak: `peak(fold(s, k)) == peak(s)` for `s` of length
`2 * k`. Entry by entry, `fold(s, k)` is the larger of the lower half and the upper half (R2), and
the two halves glued back are `s` (R1: the concatenation lemma, then `=~=`).

| Experiment | Verifier |
|---|---|
| off W1 `lemma_peak_pointwise(fold(s, k), s.subrange(0, k), s.subrange(k, 2 * k));` | ✗ postcondition `peak(fold(s, k)) == peak(s),` |
| off W1 `lemma_peak_concat(s.subrange(0, k), s.subrange(k, 2 * k));` | ✗ postcondition `peak(fold(s, k)) == peak(s),` |
| off W1 `assert(s.subrange(0, k) + s.subrange(k, 2 * k) =~= s);` | ✗ postcondition `peak(fold(s, k)) == peak(s),` |

In the exercise the pointwise sequence is not built directly: it is the first `o` lanes of a
32-lane round, and its glued halves form a prefix of `v`, not all of it.

## Part 2 · `warp_reduce`

Statement: the kernel's loop, rounds at offsets 16, 8, 4, 2, 1, leaves `sum(v)` in lane 0:
`reduce(v, 16)[0] == sum(v)`. Why it holds: each round moves the total of the first `2 * o`
lanes into the first `o` lanes (Part 1), so after the round at 1 the first lane holds the total of
the first 2 lanes before it, which hold that of the first 4 before that, and so on up to all 32.
The rounds change the whole warp, and lanes past the prefix hold leftovers, so the induction is
over a general fact about any length-32 warp and only the prefix that lane 0 still depends on.

### Unfolding one level further

**R3 · `assert(f(inner) == …);`** where `inner` is the argument of the recursive call inside
`f(t)`, changes the **context**: it makes the verifier unfold `f` at `inner` too. By itself the
verifier unfolds a recursive spec fn one level at a term that appears (first probe), but not the
recursive call that unfolding produces. For a one-entry `t`, `peak(t)` unfolds to
`mx(peak(t.drop_last()), t[0])`, and `peak(t.drop_last())`, the peak of the empty rest, stays an
unknown number until it is mentioned. The same holds for a recursive fn on a number: `f(w, 1)`
unfolds to `f(…, 0)` and stops there (W2). Placeholders: `t: Seq<nat>` with `t.len() == 1`.

| Experiment | Verifier |
|---|---|
| probe `assert(peak(t) == mx(peak(t.drop_last()), t[0]));` | ✓ known |
| probe `assert(peak(t) == t[0]);` | ✗ unknown |
| off R3 `assert(peak(t.drop_last()) == 0);` | ✗ postcondition `peak(t) == t[0],` |

### Induction over powers of two

**R4 · a recursive proof fn with `decreases o` and a call at `o / 2`** is induction over halvings.
The call adds its `requires` (at `o / 2`) and `o / 2 < o` to the **goal list**, and its `ensures`
(at `o / 2`) to the **context**. A `requires` that lists the powers of two as a disjunction
(`o == 1 || o == 2 || …`) is kept by `o / 2` when `o > 1`, which the verifier sees by itself
(probe), and it also says that `o` is even there, so `2 * (o / 2) == o`. That is what makes the
statement true: for an odd `o` it would fail. Placeholders: `levels(o)`, how many times `o` halves
before it reaches 1; `exp2(k) == 2^k`; the claim `exp2(levels(o)) == o`.

| Experiment | Verifier |
|---|---|
| probe `assert(o / 2 == 1 \|\| o / 2 == 2 \|\| o / 2 == 4 \|\| o / 2 == 8);` | ✓ known |
| off R4 `r4_halving(o / 2);` | ✗ postcondition `exp2(levels(o)) == o,` |

### Worked combination

**W2 · R4 + R3 + W1:** the top of a max tree is the peak. `tree(s, k)` folds `s` at `k`
(`fold(s, k)` has `k` entries), then the result at `k / 2`, and so on down to 1:
`tree(s, k)[0] == peak(s)` for `s` of length `2 * k` and `k` in `{1, 2, 4, 8}`. Each step makes a
new sequence, so the fact proved by induction is about any `s` of length `2 * k`. The tree unfolds
one level by itself (first probe); then W1 for this fold, and the recursive call on `fold(s, k)` at
`k / 2` (R4). At `k == 1` there is no call, and R3 is needed twice: `tree(s, 1)` unfolds to
`tree(fold(s, 1), 0)` (second probe) and stops there, and the peak of the one-entry `fold(s, 1)`
stops at the empty rest.

| Experiment | Verifier |
|---|---|
| probe `assert(tree(s, k) == tree(fold(s, k as int), k / 2));` | ✓ known |
| off W2 `w1_fold_keeps_peak(s, k as int);` | ✗ postcondition `tree(s, k)[0] == peak(s),` |
| probe `assert(tree(s, 1) == tree(fold(s, 1), 0));` | ✓ known |
| off W2 `assert(tree(fold(s, 1), 0) == fold(s, 1));` | ✗ postcondition `tree(s, k)[0] == peak(s),` |
| off W2 `assert(peak(fold(s, 1).drop_last()) == 0);` | ✗ postcondition `tree(s, k)[0] == peak(s),` |
| off W2 `w2_tree_top(fold(s, k as int), k / 2);` | ✗ postcondition `tree(s, k)[0] == peak(s),` |

The exercise differs in one way that matters: a round keeps all 32 lanes, so the sequence does not
shrink, and the helper speaks about the sum of a prefix, `w.subrange(0, 2 * o)`, not about all
of `w`. `warp_reduce` then uses the helper once, at 16, plus one `=~=` (R1) for "the first 32
entries of `v` are `v`".

## Traps

- **`reveal_with_fuel` is banned here,** and so is `reveal_hide_`, the call the macro expands to.
  With fuel 6 for `reduce` and 33 for `sum` the verifier proves `warp_reduce` with no induction
  at all, so `./check` reports either name as FAIL.
- **Unrolling the rounds by hand is allowed.** One `lemma_round_halves` call per round, plus one
  mention of `reduce` per round and the R3 mentions at the end, also proves `warp_reduce`. The
  induction (R4, W2) is the route the SKELETON takes: the same helper works for any number of
  rounds.
- **The helper must be about any warp `w`, not about `v`.** `reduce(v, 16)` is
  `reduce(round(v, 16), 8)`: the recursive call is on a different sequence. A helper that fixes
  `v` cannot be called there.
- **Only a prefix matters.** After a round, lanes `o` and up hold leftovers (some values counted
  twice), and later rounds still read them. The helper's claim names the prefix lane 0 depends on,
  `w.subrange(0, 2 * o)`, and nothing about the other lanes.
- **The base case is `o == 1`, not `o == 0`.** `reduce(w, 0)[0]` is `w[0]`, not the sum of an empty
  prefix, so the claim is false at 0. At `o == 1` both recursive spec fns stop one level short (R3):
  mention `reduce` at `(round(w, 1), 0)`, and `sum` at the empty rest of the one-lane prefix.
  Without either mention the helper's `ensures` fails with "postcondition not satisfied".
- **`reduce` takes a `nat`, `round` and `subrange` take `int`.** Inside a helper with `o: nat`,
  write `round(w, o as int)` and `w.subrange(0, 2 * o as int)`; `o / 2` is a `nat` already.
- **`lemma_sum_add` needs the right three sequences** (R2): the round's first `o` lanes, the low
  half, the high half. The low half twice gives "precondition not satisfied" on the call.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| use a lemma about `x + y` on a range of `s` | `lemma_peak_concat(s.subrange(0, j), s.subrange(j, n)); assert(s.subrange(0, j) + s.subrange(j, n) =~= s.subrange(0, n));` | R1 |
| the first `n` entries of `s` are `s` | `assert(s.subrange(0, s.len() as int) =~= s);` | R1 |
| a lemma whose `requires` is a pointwise `forall` | call it with sequences that make it true; `Seq::new` and `subrange` index facts prove it | R2 |
| a combination of two halves keeps the total | the pointwise lemma on (combined, low half, high half), the concatenation lemma, `=~=` | W1 |
| unfold a recursive spec fn one level further | `assert(f(inner) == value);` at the inner call's argument | R3 |
| a last-entry spec fn of a one-entry sequence | mention it at the empty rest: `assert(f(t.drop_last()) == 0);` | R3 |
| induction over `o` in `{1, 2, 4, …}` | `requires o == 1 \|\| o == 2 \|\| …`, `decreases o`, `if o > 1 { lemma(…, o / 2); }` | R4 |
| a reduction tree's top is the total | a helper about any sequence and the prefix still needed; recursive call on the next level's sequence | W2 |
| one round at offset `o` | `round(v, o)[l] == v[l] + (if l + o < 32 { v[l + o] } else { v[l] })` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
