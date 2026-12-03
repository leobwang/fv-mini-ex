# M012 · Counting three ways: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `spec fn` with `decreases`, `proof fn` with `requires`/`ensures`,
`assert`, a lemma call; a recursive `proof fn` with `decreases s.len()` as an induction on a `Seq`
(M004, M005); the unfolding `assert(s.push(y).drop_last() =~= s);` (E078); the to_multiset lemma
group (E031). **New here:** vstd's `Seq` lemmas called as methods (`lemma_filter_push`,
`lemma_reverse_to_multiset`), the opaque `Seq::filter` and its closure argument, rebuilding `s` as
`s.drop_last().push(s.last())` so that push-shaped library facts apply to it, and transporting a
fact through an equivalent view (the multiset) instead of a new induction.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M012` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under the `ensures`) | what the verifier knows at the end does not imply the clause | the missing step: the induction call, a library lemma (R1, R4), the group (R2), the rebuild assert (R3) |
| assertion failed | the asserted fact is not known at that point | the lemma call or `broadcast use` that supplies it |
| recursive function must have a decreases clause | a `proof fn` calls itself and has no `decreases`; nothing is verified | add `decreases s.len(),` after END SPEC, before `{` |
| error[E0425]: cannot find function `lemma_filter_push` in module `vstd::seq_lib` | the lemma is a method of `Seq`, not a free function | `t.lemma_filter_push(e, p);` (or `Seq::lemma_filter_push(t, e, p);`) |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only; `old(s)` is `s` at the start |

---

## Part 1 · `lemma_count_filter`

Statement: `count(s, x) == s.filter(|y: int| y == x).len()`. `count` peels the last element;
`s.filter(p)` keeps, in order, the elements `y` of `s` with `p(y)`, so the length of the filter
with `p = |y: int| y == x` is another way to count `x`.

### Library lemmas are methods

**R1 · `t.lemma_filter_push(e, p);`** changes the **context** with its `ensures` at `(t, e, p)`:
`t.push(e).filter(p)` is `t.filter(p).push(e)` when `p(e)`, and `t.filter(p)` otherwise. vstd's
`Seq` lemmas are methods: the sequence comes first, before the dot. `Seq::filter` is opaque
(`#[verifier::opaque]`). Without such a lemma the verifier has only vstd's default facts about a
filter (it is no longer than `t`, its elements satisfy `p` and occur in `t`, and it distributes
over `+`), and none of them says what filtering does to a push. The fact is about the closure `p` as
written: `|y: int| y >= 1` means the same as `|y: int| y > 0`, but to the verifier it is another
function. Placeholders: `s: Seq<int>`, `e: int`, the predicate `|y: int| y > 0`.

| Experiment | Verifier |
|---|---|
| off R1 `s.lemma_filter_push(e, \|y: int\| y > 0);` | ✗ postcondition `s.push(e).filter(\|y: int\| y > 0).len() == s.filter(\|y: int\| y > 0).len() + if e > 0 { 1int } else { 0int }` |
| probe `assert(s.push(e).filter(\|y: int\| y >= 1).len() == s.filter(\|y: int\| y >= 1).len() + if e > 0 { 1int } else { 0int });` | ✗ unknown |

### Seeing s as a push

**R3 · `assert(s.drop_last().push(s.last()) =~= s);`** changes the **context**: `s` is now known
to *be* a push, so every fact stated for `t.push(e)` (R1's filter fact, R2's multiset fact)
applies to `s` itself. The verifier does not see that by itself; `=~=` makes it compare the two
sequences element by element. It is E078's unfolding read the other way: there a pushed sequence
was taken apart, here `s` is put together. Placeholders: `s: Seq<int>` with `s.len() > 0`.

| Experiment | Verifier |
|---|---|
| probe `assert(s.drop_last().push(s.last()).to_multiset() == s.drop_last().to_multiset().insert(s.last()));` | ✓ known |
| off R3 `assert(s.drop_last().push(s.last()) =~= s);` | ✗ postcondition `s.to_multiset() == s.drop_last().to_multiset().insert(s.last())` |

The probe shows that the fact is already known for the push; what is missing is that the push is
`s`.

### Worked combination

**W1 · induction + R1 + R3:** `total(s) <= total(s.filter(|y: int| y > 0))`, where `total(s)` is
the sum of `s`, peeling the last element. With `t = s.drop_last()`: the call `w1_total_pos(t)` is
the induction hypothesis; `t.lemma_filter_push(s.last(), …)` says what the filter of
`t.push(s.last())` is (R1); the `=~=` assert makes that push `s` (R3). The fourth line is E078's
unfolding, so that `total` of the pushed filter unfolds one level. The exercise's
`lemma_count_filter` has the first three lines and does not need the fourth, since `count` of the
filter never appears.

| Experiment | Verifier |
|---|---|
| off W1 `w1_total_pos(t);` | ✗ postcondition `total(s) <= total(s.filter(\|y: int\| y > 0))` |
| off W1 `t.lemma_filter_push(s.last(), \|y: int\| y > 0);` | ✗ postcondition `total(s) <= total(s.filter(\|y: int\| y > 0))` |
| off W1 `assert(t.push(s.last()) =~= s);` | ✗ postcondition `total(s) <= total(s.filter(\|y: int\| y > 0))` |
| off W1 `assert(t.filter(\|y: int\| y > 0).push(s.last()).drop_last() =~= t.filter(\|y: int\| y > 0));` | ✗ postcondition `total(s) <= total(s.filter(\|y: int\| y > 0))` |

## Part 2 · `lemma_count_multiset`

Statement: `count(s, x) == s.to_multiset().count(x)`, where `s.to_multiset()` is the multiset (bag)
of the elements of `s` and `m.count(x)` the number of copies of `x` in `m`.

### The multiset lemma group

**R2 · `broadcast use vstd::seq_lib::group_to_multiset_ensures;`** changes the **context** for the
rest of the body: vstd's facts about `to_multiset` fire wherever their trigger terms appear. Among
them: `t.push(e).to_multiset() == t.to_multiset().insert(e)`, `t.to_multiset().len() == t.len()`,
and `t.contains(a) <==> t.to_multiset().count(a) > 0`. vstd's default facts then give the count of
an `insert`. E031 used the same group. Placeholders: `s: Seq<int>`, `a: int`.

| Experiment | Verifier |
|---|---|
| off R2 `broadcast use vstd::seq_lib::group_to_multiset_ensures;` | ✗ postcondition `s.push(a).to_multiset().count(a) == s.to_multiset().count(a) + 1` |
| probe `assert(s.push(a).to_multiset().len() == s.len() + 1);` | ✓ known |

The exercise's second lemma is Part 1's induction with R2 in place of R1: the group at the top of
the body, the call at `s.drop_last()`, and R3.

## Part 3 · `lemma_count_reverse`

Statement: `count(s.reverse(), x) == count(s, x)`, where `s.reverse()` is `s` back to front. An
induction on `s` is awkward here: `count(s.reverse(), x)` peels the last element of `s.reverse()`,
which is the *first* element of `s`. The multiset is a view in which reversing changes nothing.

### Reversing keeps the multiset

**R4 · `s.lemma_reverse_to_multiset();`** changes the **context** with
`s.reverse().to_multiset() =~= s.to_multiset()`. It is a method too (R1), with no argument besides
`s`. Placeholders: `s: Seq<int>`, `a: int`.

| Experiment | Verifier |
|---|---|
| probe `assert(s.reverse().len() == s.len());` | ✓ known |
| off R4 `s.lemma_reverse_to_multiset();` | ✗ postcondition `s.reverse().to_multiset().count(a) == s.to_multiset().count(a)` |

### Worked combination

**W2 · R2 + R4, transport:** `s.reverse().contains(a) <==> s.contains(a)`, with no induction. The R2
group links `contains` to the multiset (`t.contains(a) <==> t.to_multiset().count(a) > 0`), and R4
makes the two multisets equal. The last assert names the bridging terms, the two multiset counts,
so the `contains` facts fire on both sides: a broadcast fact fires only on terms that appear. In the
exercise your own `lemma_count_multiset`, called at `s` and at `s.reverse()`, is the link, and the
calls themselves put the bridging terms in the context.

| Experiment | Verifier |
|---|---|
| off W2 `broadcast use vstd::seq_lib::group_to_multiset_ensures;` | ✗ postcondition `s.reverse().contains(a) <==> s.contains(a)` · ✘ `old(s).contains(old(a))` · ✘ `old(s).reverse().contains(old(a))` |
| off W2 `s.lemma_reverse_to_multiset();` | ✗ assertion `assert(s.reverse().to_multiset().count(a) == s.to_multiset().count(a));` |
| probe `assert(s.reverse().contains(a) <==> s.contains(a));` | ✗ unknown |
| off W2 `assert(s.reverse().to_multiset().count(a) == s.to_multiset().count(a));` | ✗ postcondition `s.reverse().contains(a) <==> s.contains(a)` · ✘ `old(s).contains(old(a))` |

The probe sits after the R4 call and still fails: the multisets are equal, but nothing has yet
mentioned their counts.

## Traps

- **The closure must match the `ensures`.** `s.drop_last().lemma_filter_push(s.last(), |y: int| x == y)`
  leaves `lemma_count_filter` with "postcondition not satisfied": `x == y` and `y == x` are
  different closures to the verifier. Renaming the bound variable (`|z: int| z == x`) is fine.
- **vstd's `Seq` lemmas are methods.** `vstd::seq_lib::lemma_filter_push(…)` does not resolve
  (error E0425). Write `t.lemma_filter_push(e, p)`; the path form `Seq::lemma_filter_push(t, e, p)`
  also works.
- **The empty case needs nothing.** vstd's default lemmas give `filter(…).len() <= 0` for an
  empty sequence, and the multiset group gives `len() == 0`. Write the body as
  `if s.len() > 0 { … }`.
- **`decreases s.len(),` goes after END SPEC.** Without it Verus stops with "recursive function
  must have a decreases clause" and verifies nothing.
- **Don't induct for the reverse lemma.** Two calls of `lemma_count_multiset` and R4 do it.
  `count(s.reverse(), x)` does not unfold in step with `count(s, x)`.
- **Alternatives that also verify:** `broadcast use Seq::lemma_filter_push;` in place of the method
  call, or vstd's `t.lemma_filter_len_push(p, e)`, which states the length directly (note its
  argument order: predicate first).
- **`rlimit` is banned:** `#[verifier::rlimit(N)]` on a function would override the checker's limit.
- **`reveal` and `reveal_with_fuel` are banned.** vstd defines `filter` by peeling the last element,
  as `count` does, so `reveal(Seq::filter);` plus the induction call proves `lemma_count_filter`
  with neither R1 nor R3. That works only because this opaque definition happens to have the right
  shape; the exercise practises the general route, the library's lemmas about the operation.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| what filter does to a push | `t.lemma_filter_push(e, \|y: int\| …);` (closure exactly as in the goal) | R1 |
| vstd's multiset facts (push, len, contains) | `broadcast use vstd::seq_lib::group_to_multiset_ensures;` | R2 |
| make push-shaped facts apply to `s` | `assert(s.drop_last().push(s.last()) =~= s);` | R3 |
| reversing keeps the multiset | `s.lemma_reverse_to_multiset();` | R4 |
| induction along a last-element spec fn | `decreases s.len(),` then `if s.len() > 0 { lemma(s.drop_last(), …); … }` | W1 |
| a fact about `s.reverse()` without induction | prove it in a view that reversing keeps (the multiset), then link both sides | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
