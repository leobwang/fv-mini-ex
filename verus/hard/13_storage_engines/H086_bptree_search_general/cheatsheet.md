# H086 · B+-tree search at any height: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, loops with invariants and `decreases`,
`Vec` and `v@`, `Seq`, `spec fn`, `proof fn`, `forall`/`exists`, `assert forall … implies … by`,
`Option` and `r matches Some(v)`; enums and `match`; induction with a `proof fn` that calls itself;
M161's routing loop over separators (`while c < seps.len() && seps[c] <= k`, with its two
invariants) and its leaf scan. **New here:** a recursive enum whose children sit in a
`Vec<Box<Node>>`; reading spec fns that call each other with tuple (lexicographic) `decreases`
(the spec has them; you do not write one); induction on a child index (`decreases nkids(n) - i`)
and on the tree (`decreases n`); `choose`; membership in a concatenation; an exec fn that calls
itself (`decreases self`); `Ghost` parameters; a loop invariant that keeps a loop in step with a
recursive spec fn.

**Terms.** A *B+-tree* keeps its (key, value) pairs only in its leaves; an *internal node* holds
*separator* keys `seps` that send a search to one child. With `seps.len() + 1` children, child `i`
covers the keys from `seps[i - 1]` (inclusive) to `seps[i]` (exclusive): `child_lo` and `child_hi`
in the spec, with the node's own `lo` before the first separator and `hi` after the last. A key
equal to a separator belongs to the child on its right (E116's convention). `flat(n)` is the
sequence of all pairs in `n`, leaf by leaf from left to right. `route_from(seps, k, c)` starts at
`c` and moves on past each separator at or below `k`; `route_from(seps, k, 0)` is the child a
search descends to. `reached_leaf(n, k)` is the pairs of the leaf that descent reaches, one child
per level. `s.contains(x)` means `x` occurs in
`s`: `exists|i| 0 <= i < s.len() && s[i] == x`. A *ghost* value exists only for the proof: it is
erased from the compiled program, and exec code may not read it.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H086` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| recursive function must have a decreases clause | an exec fn or a `proof fn` calls itself and has no `decreases`; nothing is verified | `decreases self,` (search), `decreases n,` or `decreases nkids(n) - i,` (the lemmas), between the `ensures` and the body (R2, R5, R7) |
| could not prove termination (at a recursive call) | the call's argument is not shown to be smaller: for `children[c].search(…)`, `c` is not known to be a valid index; for a lemma call on `*children[j]`, `j` is not known to be in range | the bound that makes the index valid: the routing loop's `c <= seps.len()`, or the concatenation milestone that gives `0 <= j < children.len()` |
| precondition not satisfied (at a call, with the callee's `requires` line as the related location) | that clause of the callee's `requires` is not known at the call | the fact it names: a loop invariant, or an earlier lemma call |
| postcondition not satisfied | what the verifier knows at the end does not imply that clause | the missing lemma call (R2–R6), witness (R1) or loop invariant (R8: the `reached_leaf` clause) |
| assertion failed (at an `assert forall`) | the body does not prove the statement for an arbitrary value | the lemma call inside the body (R4) |
| note: recommendation not met: cannot prove that there exists values that satisfy the condition of the choose expression | a `choose` whose `exists` is not known; it comes with a real error, and its `j` means nothing | the call that supplies the `exists` before the `choose` (R6) |
| note: recommendation not met (at `vals[j as int]` in spec code) | not an error by itself: a spec index not known to be in range | it goes away with the real error's fix |
| note: automatically chose triggers … low confidence | information about a `forall`, not an error | nothing |

In the trees Verus writes `v[k]` as `v.view().index(k)` and `*subs[j]` as `subs.view().index(j)`;
`old(self)` is `self` as passed in. A `tmp%` in a tree is a value Verus named for the error message.

---

## Part 1 · `search`

Statement: given `bounded(*self, lo, hi)`, return `Some(v)` only when `(k, v)` is in
`reached_leaf(*self, k)` and in `flat(*self)`, and `None` only when no pair of `flat(*self)` has
the key `k`. The last clause is the converse: whenever `(k, v)` is in `flat(*self)`, the result is
`Some(v)`. So `r == Some(v)` holds exactly when `(k, v)` is in `flat(*self)`. The `reached_leaf`
clause makes it a B+-tree search: the value must come from the one leaf the routing reaches. The four milestones state the facts
the proof uses: the leaf scan, membership in `flat_from` (concatenation), the bounds lemma, and the
routing lemma.

### Reading the spec

`Node` is recursive through `Vec<Box<Node>>`: `*children[i]` is child `i` as a `Node` (in spec code a
`Box` is transparent, and `children[i]` reads the Vec's view). `flat` and `flat_from` call each
other, so each `decreases` a tuple, compared left to right: `flat(n)` has `(n, 1)` and calls
`flat_from(n, 0)` at `(n, 0, …)`; `flat_from(n, i)` calls `flat_from(n, i + 1)` (the last entry
shrinks) and `flat(*children[i])` (the first entry shrinks, since a child is a part of `n`). With
plain `decreases n` on both, Verus reports "could not prove termination" at `flat_from(n, 0)` and at
`flat_from(n, i + 1)`. `bounded` calls itself inside a `forall` on each child, with that child's own
bounds. `route_from` takes exactly the routing loop's step (`seps[c] <= k`, then `c + 1`), and
`reached_leaf` follows `route_from(seps@, k, 0)` down one child per level. In the milestones,
`n is Internal` tests the variant and `n->children` reads its field. The guide's archive has the same shape: `stamps` and `stamps_from` play `flat` and `flat_from`.

### The witness for `contains`

**R1 · `assert(s[j] == x);`** changes the **context**. `s.contains(x)` is an `exists` over
positions, and the verifier proves it only from a term `s[j]` it can try as the witness. For a
sequence built with `Seq::new`, no line mentions `s[j]` until you write it; the assert does, and
its value comes from the `Seq::new` body. In the exercise this is search_leaf's `Some` return:
`leaf_pairs(keys@, vals@)` is a `Seq::new`, and the witness is position `j`. Placeholders:
`tagged(ts)`, the timestamps of a chunk paired with their positions, and `0 <= j < ts.len()`.

| Experiment | Verifier |
|---|---|
| probe `assert(tagged(ts).contains((j, ts[j])));` | ✗ unknown |
| off R1 `assert(tagged(ts)[j] == (j, ts[j]));` | ✗ postcondition `tagged(ts).contains((j, ts[j])),` |

The other direction needs no step: search_leaf's `None` clause follows from the scan invariant by
itself, since `!s.contains(x)` is a `forall` that the invariant's `keys[jj]` instances cover.
search's converse clause needs no step in a leaf either: `bounded` says the leaf's keys strictly
increase, so only one position holds `k`, and its value is the one search_leaf returned.

### Induction on a child index

**R2 · a `proof fn` with `decreases nsubs(a) - i` that calls itself at `i + 1`** changes the **goal
list**: induction on the index, from the last child back to `i`. The verifier unfolds
`stamps_from(a, i)` once, into child `i`'s part plus `stamps_from(a, i + 1)`; the recursive call
gives the fact about the second part. The call sits under `if i < nsubs(a)`, where the measure
`nsubs(a) - i` is positive and shrinks. In the exercise this is lemma_flat_from_contains, with
`decreases nkids(n) - i`. Placeholders: the archive `a` (a `Dir`), `total_from(a, i)`, the number
of timestamps in sub-archives `i, i + 1, …`.

| Experiment | Verifier |
|---|---|
| off R2 `r2_count(a, i + 1);` | ✗ postcondition `stamps_from(a, i).len() == total_from(a, i),` |

### Membership in a concatenation

**R3 · `vstd::seq_lib::lemma_seq_concat_contains_all_elements(x, y, e);`** changes the **context**:
it adds `(x + y).contains(e) <==> x.contains(e) || y.contains(e)`. The verifier does not know it by
itself: a position in `x + y` has to be matched with one in `x` or one in `y`. The full path is
needed because the problem imports only `vstd::prelude::*`. In the exercise it is called at
`flat(*n->children[i])`, `flat_from(n, i + 1)` and `p`, the two parts `flat_from(n, i)` unfolds to.
Placeholders: `x y: Seq<u64>`, `e: u64` with `y.contains(e)`.

| Experiment | Verifier |
|---|---|
| probe `assert((x + y).contains(e));` | ✗ unknown |
| off R3 `vstd::seq_lib::lemma_seq_concat_contains_all_elements(x, y, e);` | ✗ postcondition `(x + y).contains(e),` |

### A lemma call for every value

**R4 · `assert forall|e: u64| A implies Q(e) by { lemma(.., e); }`** changes the **goal list**: a
lemma call gives a fact for one value, while `Q` must hold for every `e`. Inside `by { }`, `e` is a
fresh value with `A` assumed; the call there proves `Q(e)`, and afterwards the whole `forall` is in
the context. In the exercise the converse clause is such a statement, `forall|v: u64|
#[trigger] flat(*self).contains((k, v)) ==> r == Some(v)`, with lemma calls for each `v` in the
body. One `assert forall` covers both cases of `r`, and the `None` clause follows from it: no `v`
makes `None == Some(v)`. Placeholders:
`x y: Seq<u64>`, a cap `m: u64` that neither part reaches.

| Experiment | Verifier |
|---|---|
| off R4 `vstd::seq_lib::lemma_seq_concat_contains_all_elements(x, y, e);` | ✗ assertion `assert forall\|e: u64\| e >= m implies !(x + y).contains(e) by {` |

### Induction on the tree

**R5 · a `proof fn` with `decreases a` that calls itself on `*subs[j]`** changes the **goal list**:
structural induction. A value inside the Vec of Boxes of `a` is smaller than `a`, so the call
terminates when `j` is a valid index. In the guide the call is needed for every child, so it sits in
an R4 `assert forall`. In the exercise lemma_keys_in_bounds needs it for one child only, the `j` from
R6, with that child's bounds `child_lo(seps@, lo, j)` and `child_hi(seps@, hi, j)`. Placeholders:
the archive `a`, `capped(a, m)`: every timestamp in `a` is below `m`.

| Experiment | Verifier |
|---|---|
| off R5 `r5_raise(*subs[j], m, m2);` | ✗ assertion `assert forall\|j: int\| 0 <= j < subs.len() implies capped(*subs[j], m2) by {` · ✘ `capped(subs.view().index(j), m2)` |

### Naming a witness

**R6 · `let j = choose|j: int| P(j);`** changes the **context**: when `exists|j| P(j)` is known, it
names one such `j`, with `P(j)` known. With a name, a lemma can be called at that witness, which an
`exists` alone does not allow. In the exercise lemma_flat_from_contains at `i = 0` gives "some child
`j` holds `p`"; `choose` names that child for the recursive call (lemma_keys_in_bounds) or for
lemma_route_excludes (search's converse clause). Write the `choose` with the same condition as the
`exists` the lemma gave. In the guide, the line `let j: int = 0;` before the `choose` stands for
any index you could write without it: with the `choose` commented out, `j` is `0`, and nothing is
known about sub-archive `0`. Placeholders: a `Dir` archive `a` with some sub-archive capped at `m`.

| Experiment | Verifier |
|---|---|
| off R6 `let j = choose\|j: int\| 0 <= j < nsubs(a) && capped(*a->subs[j], m);` | ✗ precondition `r5_raise(*a->subs[j], m, m + 1);` · ✘ `capped(subs.view().index(j), m)` |
| probe `assert(capped(*a->subs[j], m + 1));` | ✗ unknown |
| probe `assert(capped(*a->subs[choose\|i: int\| 0 <= i < nsubs(a) && capped(*a->subs[i], m - 1)], m - 1));` | ✗ unknown |

The first probe asks for the lemma's fact before the lemma is called. The second chooses at a
condition no known `exists` backs (capped at `m - 1`): Verus accepts the `choose`, but its value
means nothing, so the assert fails, and Verus adds "note: recommendation not met: cannot prove
that there exists values that satisfy the condition of the choose expression" at the `choose`.

### Recursion in exec code, with ghost arguments

**R7 · `decreases self` on an exec fn that calls itself, and `Ghost(m): Ghost<int>` parameters**
change the **goal list**: every recursive call must be on a smaller value, such as `*subs[0]` (or
`children[c]`, whose index must be known valid). A ghost parameter is declared
`Ghost(m): Ghost<int>`; the `requires` may mention `m`, and the caller passes `Ghost(e)` for any spec
expression `e`, here `child_lo(seps@, lo, c as int)`, which exec code could not compute as an
`int`. The callee's `requires` are checked at the ghost values passed. Placeholders: the archive's
method `first(&self, Ghost(m))`, which returns the first timestamp, below `m` when
`capped(*self, m)`.

| Experiment | Verifier |
|---|---|
| off R7 `decreases self,` | ✗ termination `fn first(&self, Ghost(m): Ghost<int>) -> (r: Option<u64>)` |
| probe `let bad = subs[0].first(Ghost(m - 1));` | ✗ precondition `let bad = subs[0].first(Ghost(m - 1));` |
| probe `let again = self.first(Ghost(m));` | ✗ termination `let again = self.first(Ghost(m));` |

The second probe passes a ghost cap the sub-archive does not satisfy; the third recurses on `self`
itself, which is not smaller.

### A loop in step with a spec fn

**R8 · a loop invariant `f(c) == f(0)`, for a spec fn `f` that takes the loop's own step,**
changes the **context** after the loop: there `c == f(0)`. Each pass of the loop unfolds `f(c)`
once (the loop test is `f`'s `if` test, so `f(c)` is `f(c + 1)`), which keeps the invariant; when
the loop stops the test is false, and `f(c)` unfolds to `c` itself. In the exercise `f` is
`route_from(seps@, k, ·)`: write `route_from(seps@, k, c as int) == route_from(seps@, k, 0)`
(`c` is a `usize`, so the first argument needs `as int`; `0` needs nothing). After the loop
`reached_leaf(*self, k)` unfolds to child `c`'s, with no step. Placeholders: `skip_from(ts, m, c)`,
the first position at or after `c` whose timestamp is at least `m`.

| Experiment | Verifier |
|---|---|
| off R8 `skip_from(ts@, m, c as int) == skip_from(ts@, m, 0),` | ✗ postcondition `c == skip_from(ts@, m, 0),` |
| probe `assert(skip_from(ts@, m, c as int) == c);` | ✓ known |

The probe sits after the loop: the test is false there, so `skip_from` at `c` is `c` with no step.

### Worked combination

**W1 · R7 + R3: a recursive exec call, then a proof about its result.** `first_stamp` returns the
first timestamp and proves it is one of the archive's stamps. After the recursive call, a
`proof { }` block reasons about its result `r`: `match r` in proof code is fine (`r` is an exec
value; it is ghost values that may not steer exec code). In a `Dir`, the stamps are
`stamps(*subs[0]) + stamps_from(*self, 1)`, so R3 carries `r`'s membership up from the first part.
search's step 5 is the same shape: `Some(v)` from child `c` is carried up by
lemma_flat_from_contains. After the `match`, an R4 `assert forall` with R6 inside proves the
converse for both cases.

| Experiment | Verifier |
|---|---|
| off W1 `vstd::seq_lib::lemma_seq_concat_contains_all_elements(stamps(*subs[0]), stamps_from(*self, 1), x);` | ✗ postcondition `r matches Some(x) ==> stamps(*self).contains(x),` |

## Traps

- **`decreases self` is yours to write** (R7). The signature in the spec has none; without it
  search fails with "recursive function must have a decreases clause" before anything is verified.
  The milestones need `decreases nkids(n) - i` and `decreases n` the same way.
- **The routing loop needs a bound invariant.** `c <= seps.len()` is not a fact from before the
  loop: it is a new invariant, and after the loop it is what makes `children[c]` a valid child.
  Without it the recursive call reports both "precondition not satisfied" and "could not prove
  termination".
- **`<=` in the routing test.** `seps[c] <= k` passes a separator equal to `k`, so `k` goes to the
  right child. With `<`, the `k < n->seps[c]` requirement of lemma_route_excludes fails at its call,
  and so does the `reached_leaf` postcondition: the loop then stops before `route_from` does.
- **The converse is for `Some` too.** An `assert forall` in the `None` case alone leaves
  "postcondition not satisfied" on the last clause: when child `c` returns `Some`, another child
  could still hold `k` with a different value. Write the `assert forall` after the `match`, with
  `implies r == Some(v)`.
- **`choose` needs its `exists` first** (R6). Call lemma_flat_from_contains before the `choose`;
  otherwise Verus adds "note: recommendation not met: cannot prove that there exists values …".
- **Casts.** `c` is a `usize`: `child_lo(seps@, lo, c as int)` and `lemma_route_excludes(…, c as int,
  …)` need `as int`; `j` from `choose|j: int|` is already an `int`. In spec code `seps@` is the
  `Seq<u64>` the spec fns take.
- **The bounds are ghost.** Exec code cannot compute `lo`/`hi` (they are `int`, possibly `2^64`):
  pass `Ghost(child_lo(…))` and `Ghost(child_hi(…))` straight from spec expressions.
- **One child per level.** A search that recurses into every child and returns the first `Some`
  fails "postcondition not satisfied" on `r matches Some(v) ==> reached_leaf(*self, k).contains((k,
  v))`: the value has to come from child `c`, the one `route_from` picks.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| prove `s.contains(x)` for a `Seq::new` sequence | `assert(s[j] == x);` at the witness position (search_leaf: `leaf_pairs(keys@, vals@)[j as int]`; `j` is a `usize`, so `as int`) | R1 |
| induction on a child index | `decreases nkids(n) - i,` then `if i < nkids(n) { lemma(n, i + 1, ..); }` | R2 |
| membership in `x + y` | `vstd::seq_lib::lemma_seq_concat_contains_all_elements(x, y, e);` | R3 |
| a lemma's fact for every `v` with `A(v)` | `assert forall\|v: u64\| A(v) implies Q(v) by { lemma(.., v); }` (search: `A` is `#[trigger] flat(*self).contains((k, v))`, `Q` is `r == Some(v)`) | R4 |
| induction on the tree | `decreases n,`, `match n { … }`, then `lemma(*children[j], ..)` with the child's bounds | R5 |
| a name for an `exists` witness | `let j = choose\|j: int\| 0 <= j < children.len() && P(j);` (`j` is already `int`) | R6 |
| an exec fn that calls itself | `decreases self,` after the `ensures`, before `{` | R7 |
| after the routing loop, `c == route_from(seps@, k, 0)` | invariant `route_from(seps@, k, c as int) == route_from(seps@, k, 0),` (only `c` needs `as int`) | R8 |
| pass a ghost argument | `children[c].search(k, Ghost(child_lo(seps@, lo, c as int)), Ghost(…))` (`c` is a `usize`, so `as int`) | R7 |
| reason about a call's result | `proof { match r { Some(v) => { … }, None => { … } } }` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
