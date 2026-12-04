# H029 · Sort price levels with a comparator closure: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there, and **Wn**
is **wn_…**. Toggle its step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, loops with invariants, `Vec` and its
view `v@`, `spec fn`, `proof fn`; E031: a swap keeps the multiset; E091: a closure literal with
`requires`/`ensures`, `f.requires((x,))`, `f.ensures((x,), r)`; M070: a comparator closure tied
to a ghost spec function, and closure facts restated in a loop invariant.
**New here:** a two-argument closure `F: Fn(T, T) -> bool` whose arguments go in as a pair; the
laws of an order (totality, transitivity) as quantified `requires` on a ghost relation, with a
multi-trigger for transitivity; an in-place swap on a `&mut Vec<T>` with the multiset kept
through a loop; getting membership out of equal multisets; a two-parameter closure literal and a
matching ghost spec closure at the call.

A **relation** `sle: spec_fn(T, T) -> bool` is a mathematical yes/no function of two values,
usable only in specs and proofs; read `sle(a, b)` as "a may come before b". It is a **total
preorder** when it is total (`sle(a, b) || sle(b, a)` for all `a, b`, which also gives
`sle(a, a)`) and transitive (`sle(a, b)` and `sle(b, c)` give `sle(a, c)`). Unlike a total order
it allows ties: two different levels with the same price are each before the other.
`s.to_multiset()` is the multiset of `s`: how many times each value occurs, ignoring positions.
Two sequences with the same multiset are permutations of each other.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H029` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| Call to non-static function fails to satisfy `callee.requires(args)` (under a direct call `le(a, b)`) | the verifier does not know `le.requires((a, b))` at this call | restate `le.requires` on every pair in the loop invariant (R5) |
| precondition not satisfied, pointing into `ask2`'s `f.requires((x, y))` (in the guide) | the same failure, for a call through the guide's helper `ask2(&f, x, y)` | the same (R1, R5) |
| precondition not satisfied at a call of a generic fn, pointing at its tie `forall\|a, b, r\| le.ensures((a, b), r) ==> …` | the closure passed in does not promise that its answers are the relation: no `ensures`, or a ghost relation that does not match it | give the closure literal the `ensures` the tie asks for, and pass the matching spec closure (R8) |
| precondition not satisfied at a call, pointing at `total_preorder(sle)` (or a law in the guide) | the ghost relation passed in is not total or not transitive (`>` instead of `>=`). Verus reports one failed `requires` per call: if the spec closure also differs from the closure's `ensures`, the tie fails too, unreported | pass a relation that has the law and is exactly the closure's `ensures` (R8) |
| precondition not satisfied at the call of `min_index` from the outer loop | the outer loop forgot one of the three closure facts | restate `total_preorder(sle)`, `le.requires` and the tie in the outer invariant (R5) |
| invariant not satisfied at end of loop body, on a region invariant | the body's step needs a fact the invariant does not carry: the tie, a law, or a stronger region | restate the tie and the laws (R5); in the exercise, add "the prefix is below the rest" |
| postcondition not satisfied, ✘ `… .to_multiset() =~= … .to_multiset()` | nothing says how `to_multiset` changes under `set` | `broadcast use vstd::seq_lib::group_to_multiset_ensures;` (R6) |
| assertion failed on `s.contains(…)`, or on the `implies` clause of an `assert forall` about a permutation | equal multisets give no positions until a `count` term appears | `assert(t.to_multiset().count(t[k]) > 0);` (R7) |
| error[E0282]: type annotations needed | an `ensures` (or `requires`) keyword on a closure with no clause after it | delete the keyword, or write the clause |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |
| note: recommendation not met, under an index such as `s[0]` or `final(book)[0]` | printed only next to a real error: Verus rechecks the failed function's specs for indices it cannot show in range (the book may be empty) | nothing; it is not an error, and goes away with the real one |
| note: Verus printed one or more automatically chosen quantifier triggers (low confidence) | a `forall` you wrote has no `#[trigger]`, and Verus picked one; it is not an error | nothing, or mark the term with `#[trigger]` |

In the trees, `old(r)(old(x), old(y))` is `r(x, y)`: every parameter is written with `old`, and a
spec function value is applied like a function. `tmp%` is a value passed at the call, shown
without its name: `tmp%(a, c)` is the spec closure passed as the ghost relation, applied to
`a, c`. Which values keep their names varies. In the guide the closure stays `by_due`
(`ClosureEns(by_due, (a, c), o)`). At the exercise's call of `sort_by(book, ge, Ghost(best))` both
are `tmp%` (`ClosureEns(tmp%, (a, b), r) ==> r == tmp%(a, b)`), while at the call of
`lemma_head_is_first(…, best)` the spec closure is `best` (`total_preorder(best) ✘`,
`best(b, a) ✘`). `mut_ref_current(old(w))` and `mut_ref_future(old(w))` are `old(w)` and
`final(w)`.

---

## Part 1 · `sort_by`

Statement: sort `v: &mut Vec<T>` in place so that `sle` holds for every pair of positions `i < j`,
keeping the multiset. The body knows `sle` only through the closure `le`: `le(a, b)` may be called
on any pair, and every answer it gives is `sle(a, b)` (the tie). It knows `sle`'s laws only through
`total_preorder(sle)`. The milestones split selection sort: `min_index` finds a least element of
`v[lo..)`, and `lemma_swap_multiset` says a swap keeps the multiset.

### Asking a two-argument closure

**R1 · a call `f(x, y)` of a closure `F: Fn(E, E) -> bool`** changes the **goal**, then the
**context**: first `f.requires((x, y))` must be known, afterwards `f.ensures((x, y), b)` is. The two
arguments go in as one pair, `(x, y)` (a one-argument closure takes the one-element tuple `(x,)`).
A `requires` about every pair, `forall|a: E, c: E| #[trigger] f.requires((a, c))`, gives the first
for any two values, in either order. The guide calls `f` through `ask2(&f, x, y)`, whose contract
is exactly that of a call `f(x, y)`; a direct call (as in the exercise) reports the failure as
"Call to non-static function fails to satisfy `callee.requires(args)`". Placeholders: a generic
element type `E`, values `x y: E`, `f: F`.

| Experiment | Verifier |
|---|---|
| off R1 `forall\|a: E, c: E\| #[trigger] f.requires((a, c)),` | ✗ precondition `let b1 = ask2(&f, x, y);` · ✗ precondition `let b2 = ask2(&f, y, x);` |
| probe `assert(f.requires((y, x)));` | ✓ known |

### The tie between the closure and the relation

**R2 · the tie `forall|a, c, o| #[trigger] f.ensures((a, c), o) ==> o == r(a, c)`** changes the
**context**: after `let b = ask2(&f, x, y);` the verifier knows `f.ensures((x, y), b)`, and through
the tie, `b == r(x, y)`. `f.ensures` is a relation, so the tie says that *every* answer `f` may
give is the right one; it never assumes `f` is deterministic. `r` is a ghost parameter,
`Ghost(r): Ghost<spec_fn(E, E) -> bool>`: exec code cannot read it. Placeholders: the ghost
relation `r` plays the part of `sle`.

| Experiment | Verifier |
|---|---|
| off R2 `forall\|a: E, c: E, o: bool\| #[trigger] f.ensures((a, c), o) ==> o == r(a, c),` | ✗ postcondition `b == r(x, y),` · ✘ `old(r)(old(x), old(y))` · ✘ `b` |
| probe `assert(f.ensures((x, y), b));` | ✓ known |

### The laws: totality

**R3 · a law as a quantified `requires` on the ghost relation** changes the **context**.
Totality, `forall|a, c| #[trigger] r(a, c) || r(c, a)`, is what a `false` answer is worth: the tie
gives `!r(x, y)`, and totality then gives `r(y, x)`. At `a == c` it gives `r(x, x)`, so a total
relation is reflexive. A law is never assumed: the caller of the fn must prove it for the relation
it passes (R8). Placeholders: `r3_ordered` returns `x, y` in an order `r` accepts.

| Experiment | Verifier |
|---|---|
| off R3 `forall\|a: E, c: E\| #[trigger] r(a, c) \|\| r(c, a),` | ✗ postcondition `r(p.0, p.1),` |
| probe `assert(r(x, x));` | ✓ known |
| probe `assert(r(y, x));` | ✓ known |

In `min_index` this is the step for an answer `le(v[m], v[k]) == false`: `v[k]` is then before
`v[m]`, so `k` becomes the new `m`.

### The laws: transitivity and its multi-trigger

**R4 · transitivity with a multi-trigger,
`forall|a, b, c| #[trigger] r(a, b) && #[trigger] r(b, c) ==> r(a, c)`,** changes the **context**.
The two marked terms form one trigger: an instance fires when `r(x, y)` and `r(y, z)`, sharing the
middle value, are both in the context, and then `r(x, z)` is known. Neither term alone mentions
all three variables, which is why both are marked. Placeholders: values `x y z: E`.

| Experiment | Verifier |
|---|---|
| off R4 `forall\|a: E, b: E, c: E\| #[trigger] r(a, b) && #[trigger] r(b, c) ==> r(a, c),` | ✗ postcondition `r(x, z),` |
| probe `assert(r(z, x));` | ✗ unknown |

The probe fails: transitivity chains forwards only, and `r` is not symmetric. In `min_index`, the
new `v[k]` is before the old `v[m]`, which is before every scanned element, so the new `v[k]` is
before every scanned element: one instance per scanned element, found by itself.

### The loop forgets the closure facts and the laws

**R5 · loop isolation** changes the **context** inside a loop for closure facts and laws too: the
function's `requires` are not known there. Restate `f.requires` on every pair and the tie in the
invariant, each with its `#[trigger]`, and the laws the body needs. Without the first the body may
not call `f`; without the second it learns nothing from the answer. Placeholders: `r5_all_after`
checks that `x` is before every element of `v`, and keeps the region "`x` is before every element
scanned so far".

| Experiment | Verifier |
|---|---|
| off R5 `forall\|a: E, c: E\| #[trigger] f.requires((a, c)),` | ✗ precondition `if !ask2(&f, x, v[i]) {` |
| off R5 `forall\|a: E, c: E, o: bool\| #[trigger] f.ensures((a, c), o) ==> o == r(a, c),` | ✗ invariant maintained `forall\|k: int\| 0 <= k < i ==> r(x, v[k]),` |

`min_index` keeps a region of this shape with `v[m]` in place of `x`, plus `total_preorder(sle)`;
the outer loop needs all three facts only to call `min_index`.

### A swap that keeps the multiset

**R6 · a swap with two temporaries and two `v.set` calls, and
`broadcast use vstd::seq_lib::group_to_multiset_ensures;`** change the **context**. `v.swap(i, j)`
is not supported; `let a = v[i]; let b = v[j]; v.set(i, b); v.set(j, a);` is. Each `set` is an
`update` of `v@`, and the group says how `to_multiset` changes under `update`, so the two sets keep
the multiset (E031). Placeholders: `w: &mut Vec<u8>` with at least two entries; the first and last
entries are swapped.

| Experiment | Verifier |
|---|---|
| off R6 `broadcast use vstd::seq_lib::group_to_multiset_ensures;` | ✗ postcondition `final(w)@.to_multiset() == old(w)@.to_multiset(),` · ✘ `(mut_ref_future(old(w))).view().to_multiset() =~= (mut_ref_current(old(w))).view().to_multiset()` |

In the exercise the milestone `lemma_swap_multiset` states this for a `Seq` and an arbitrary pair
`i, j`. Call it in a proof block before the two sets, on `v@`.

### Worked combinations

**W1 · R1 + R2 + R4 + R5:** is `v` sorted by `r`? The loop checks neighbours only, and transitivity
extends a sorted prefix by one element: `r(v[i], v[k - 1])` from the prefix and `r(v[k - 1], v[k])`
from the answer give every new pair `(i, k)`. Invariant: the closure facts and the law, restated,
and "the prefix `v[0..k)` is sorted by `r`".

| Experiment | Verifier |
|---|---|
| off W1 `forall\|a: E, b: E, c: E\| #[trigger] r(a, b) && #[trigger] r(b, c) ==> r(a, c),` | ✗ invariant maintained `forall\|i: int, j: int\| 0 <= i < j < k ==> r(v[i], v[j]),` |
| off W1 `forall\|i: int, j: int\| 0 <= i < j < k ==> r(v[i], v[j]),` | ✗ postcondition `b ==> forall\|i: int, j: int\| 0 <= i < j < v.len() ==> r(v[i], v[j]),` |

The exercise's outer loop keeps a sorted prefix of the same shape. What extends it is not a
neighbour check but the least element of the rest; the second region you write says why that
element fits after every prefix element.

**W2 · R6 in a loop:** reverse `w` in place. Invariant: the length (each `set` keeps it, but the
loop forgets it) and the multiset so far, `w@.to_multiset() == old(w)@.to_multiset()`; in an
invariant `old(w)` is `w` at the start of the function, not of the loop.

| Experiment | Verifier |
|---|---|
| off W2 `w.len() == n,` | ✗ precondition `let a = w[i];` · ✗ precondition `let b = w[n - 1 - i];` |
| off W2 `w@.to_multiset() == old(w)@.to_multiset(),` | ✗ postcondition `final(w)@.to_multiset() == old(w)@.to_multiset(),` |
| off W2 `broadcast use vstd::seq_lib::group_to_multiset_ensures;` | ✗ invariant maintained `w@.to_multiset() == old(w)@.to_multiset(),` |

## Part 2 · `best_bid_first`

Statement: a book is a `Vec<Level>`, where `Level { price_ticks: u32, lots: u32 }` is one price
level (price in integer ticks, quantity in lots). Sort it best bid first, by descending price, with
one call of `sort_by`, keeping the multiset. The last `ensures`: the first level's price is at
least every price of the old book. That needs the milestone `lemma_head_is_first`: the head of a
sorted permutation of `t` is before every element of `t`.

### Membership from equal multisets

**R7 · `assert(t.to_multiset().count(t[k]) > 0);`** changes the **context**. Equal multisets say
nothing about positions by themselves. The group `group_to_multiset_ensures` has the lemma
"`s.contains(x)` exactly when `s.to_multiset().count(x) > 0`", whose trigger is the `count` term:
the assert puts that term in the context for `t`, and since the multisets are equal, the same
count for `s`, which gives `s.contains(t[k])`. Placeholders: sequences `s t: Seq<E>` with equal
multisets, a position `k` of `t`.

| Experiment | Verifier |
|---|---|
| probe `assert(s.contains(t[k]));` | ✗ unknown |
| off R7 `assert(t.to_multiset().count(t[k]) > 0);` | ✗ postcondition `s.contains(t[k]),` |

`s.contains(y)` is `exists|j| 0 <= j < s.len() && s[j] == y`. Inside an `assert forall … implies …
by { … }` over `k`, that witness `j` is enough to fire a `forall` fact about `s[j]` (`sorted_by`),
with no `choose`.

### A two-parameter closure literal and its spec closure

**R8 · a closure literal `|a: Task, b: Task| -> (ok: bool) ensures ok == (a.due <= b.due) { … }`
and the ghost spec closure `Ghost(|a: Task, b: Task| a.due <= b.due)`** change the **context** where
they are passed. The closure's `ensures` is the callee's tie. The verifier applies the spec closure
by itself, so the callee's law becomes a fact about `<=` on `u32`, which linear arithmetic proves
with no lemma. The closure needs no `requires`: comparing two `u32` cannot fail. The two probes
break the call in two different ways. The first keeps `by_due` (answering `<=`) and passes the
spec closure `<`: the tie fails, since at equal due dates `by_due` answers `true` and `<` says
`false` (✘ `o == tmp%(a, c)`), and totality fails, since `<` is false both ways at equal dates
(✘ `tmp%(c, a)`). The second passes a closure and a spec closure that both say `<`: the tie
holds, and only totality fails. Placeholders: `Task { due: u32, id: u8 }`, the closure `by_due`.

| Experiment | Verifier |
|---|---|
| off R8 `ensures ok == (a.due <= b.due),` | ✗ precondition `r3_ordered(t1, t2, by_due, Ghost(\|a: Task, b: Task\| a.due <= b.due))` · ✘ `o == tmp%(a, c)` |
| probe `let bad = r3_ordered(t1, t2, by_due, Ghost(\|a: Task, b: Task\| a.due < b.due));` | ✗ precondition `let bad = r3_ordered(t1, t2, by_due, Ghost(\|a: Task, b: Task\| a.due < b.due));` · ✘ `o == tmp%(a, c)` · ✘ `tmp%(c, a)` |
| probe `let bad = r3_ordered(t1, t2, \|a: Task, b: Task\| -> (ok: bool) ensures ok == (a.due < b.due) { a.due < b.due }, Ghost(\|a: Task, b: Task\| a.due < b.due));` | ✗ precondition `forall\|a: E, c: E\| #[trigger] r(a, c) \|\| r(c, a),` · ✘ `tmp%(c, a)` |

In the client, bind the spec closure once, `let ghost best = |a: Level, b: Level| …;`, and pass
`Ghost(best)` to `sort_by` and `best` to `lemma_head_is_first`, so both speak of the same relation.

## Traps

- **The body never runs `le` in the proof** (R2). It knows `le`'s answer only through
  `le.ensures`, and `sle` only through the tie. A `false` answer is useful only with totality (R3).
- **Loops forget closure facts and laws** (R5). Restate `total_preorder(sle)`, `le.requires` on
  every pair and the tie in both loops. In the outer loop their absence shows up only as
  "precondition not satisfied" at the call of `min_index`.
- **A sorted prefix is not enough.** The outer loop also needs "every prefix element is before
  every element of the rest"; without it the sorted-prefix invariant is "not satisfied at end of
  loop body".
- **`v.swap` is not supported.** Swap with two temporaries and two `v.set` calls (R6), and keep the
  length `v.len() == n` in the invariant (W2).
- **A swap keeps the multiset only with the lemma group in scope** (R6). The milestone
  `lemma_swap_multiset` packages it; calling it before the two sets is enough.
- **Equal multisets do not give positions by themselves** (R7). Assert a `count(…) > 0` first.
- **The closure literal needs its `ensures`, and the spec closure must match it** (R8). A relation
  that is not total (`>` instead of `>=`) fails `total_preorder` at the call. If only the spec
  closure says `>`, the tie fails as well, but the call reports only `total_preorder`: make the
  spec closure the closure's `ensures`. An `ensures` keyword with no clause is "type annotations
  needed".
- **Stability is not part of the spec.** Levels with equal prices may come out in any order.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| ask a two-argument closure | `le(a, b)`, with `le.requires((a, b))` known | R1 |
| "le may be called on every pair" | `forall\|a: T, b: T\| #[trigger] le.requires((a, b))` | R1 |
| tie the answers to a ghost relation | `forall\|a: T, b: T, r: bool\| #[trigger] le.ensures((a, b), r) ==> r == sle(a, b)` | R2 |
| what a `false` answer means | totality: `sle(b, a)` from `!sle(a, b)` | R3 |
| chain two facts | transitivity with the multi-trigger `#[trigger] sle(a, b) && #[trigger] sle(b, c)` | R4 |
| closure facts and laws inside a loop | restate all three in the invariant | R5 |
| swap two entries | `let a = v[i]; let b = v[m]; v.set(i, b); v.set(m, a);` | R6 |
| a swap keeps the multiset | `broadcast use vstd::seq_lib::group_to_multiset_ensures;` | R6 |
| the multiset through a loop | `invariant v.len() == n, v@.to_multiset() == old(v)@.to_multiset()` | W2 |
| a sorted prefix | `forall\|a: int, b: int\| 0 <= a < b < i ==> sle(v[a], v[b])` | W1 |
| an element of `t` occurs in `s` | `assert(t.to_multiset().count(t[k]) > 0);` | R7 |
| a comparator closure literal | `\|a: Task, b: Task\| -> (ok: bool) ensures ok == (a.due <= b.due) { a.due <= b.due }` | R8 |
| the matching ghost relation | `let ghost best = \|a: Task, b: Task\| a.due <= b.due;` then `Ghost(best)` | R8 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
