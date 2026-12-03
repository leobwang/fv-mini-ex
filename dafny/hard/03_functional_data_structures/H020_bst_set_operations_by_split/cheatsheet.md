# H020 · Join-based set operations on BSTs: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is the function or lemma **Rn_…**
there. Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: datatypes and `match`, recursive functions, lemmas, `requires`/`ensures`,
sets (`+`, `*`, `-`, `<=`, `in`), and a `ghost function` (a definition for specifications only,
which compiled code cannot call). **New here:** a bridge lemma between a predicate defined by
recursion and a quantifier over the contents, lemma calls inside function bodies, three-part
tuple results with set-comprehension `ensures`, the default termination measure of a function
on two trees, and a pivot assert that makes a `requires` over pairs fire.

The exercise's symbols: `Contents(t)` is the set of keys of `t`. `AllLess(t, b)`: every key of
`t` is `< b`; `AllGreater(t, b)`: every key is `> b`. Both recurse on the tree. `BST(t)`: at
every node `Node(l, k, r)`, `AllLess(l, k)` and `AllGreater(r, k)`. Union, intersection and
difference of sets are written `A + B`, `A * B` and `A - B`.

The guide's objects: `BT` is a binary tree (`Tip` or `Bin(lo, val, hi)`) and `Vals(t)` the set of
its values (a `ghost function`, like `Contents`). `AtMost(t, b)` says every value is `<= b`, by
recursion on `t`, as `AllLess` does. `Heap(t)` is a max-heap built from it: below every node, all
values are `<=` the node's value.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails) |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny H020` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | on that branch, what the verifier knows does not imply that `ensures` | a lemma call before the value (R2), or a stronger `ensures` on the function called there (R3) |
| … + related location: this proposition could not be proved (a conjunct of `BST`, then of `AllLess`) | the `ensures` is the invariant, and Dafny names the part that failed: usually `AllLess(L, k)` of a node you built | call the bridge lemma on that subtree (R1, R2), after the facts about its contents are known |
| function precondition could not be proved (+ related location: a `requires`) | a function is applied where its `requires` is not known; for `Join2`, its quantifier over pairs | give the verifier the term that fires the quantifier (R5), or the bounds on both sides (R2) |
| cannot prove termination; try supplying a decreases clause | a recursive call does not shrink the default measure, the parameters in order (R4) | put the shrinking tree first, or write `decreases` on it |
| assertion might not hold | the asserted fact is not known at that point | the lemma call or step that supplies it |
| a call to a ghost function is allowed only in specification contexts | compiled code (a function's value, an `if` condition) uses `Contents`, `AllLess` or `BST` | compute with the keys and with `Split`'s found flag; keep ghost functions in specs, asserts and lemmas |

---

## Part 1 · `Union`

Statement: for two BSTs, `Union` returns a BST whose keys are the keys of both. The suggested
algorithm: split `t2` at the root key `k` of `t1` into the keys below `k` and the keys above `k`
(milestone `Split`), take the union of each side with the matching subtree of `t1`, and put `k`
back on top. The proofs are about `AllLess` and `AllGreater`, through the milestone `Bounds`.

### The bridge lemma

**R1 · a bridge lemma between a recursive predicate and a quantifier** changes the **context** for
every caller. `AtMost(t, b)` and "every `x` in `Vals(t)` is `<= b`" say the same thing, but the
verifier never turns one into the other by itself (R2's probe). The lemma states both directions,
one `ensures` each. Its proof is an induction on `t`: the lemma on `lo` and on `hi`. In the
direction from the quantifier to `AtMost`, the root needs `v <= b`, and the quantifier gives that
only at a term `v in Vals(t)`; the assert writes that term down. In the exercise, the milestone
`Bounds` is this lemma for `AllLess` and for `AllGreater` at once (four `ensures`), and its proof
has the same three lines. Placeholders: `t: BT`, `b: int`.

| Experiment | Verifier |
|---|---|
| off R1 `R1_AtMostOk(lo, b);` | ✗ postcondition `ensures AtMost(t, b) ==> forall x :: x in Vals(t) ==> x <= b` |
| off R1 `R1_AtMostOk(hi, b);` | ✗ postcondition `ensures AtMost(t, b) ==> forall x :: x in Vals(t) ==> x <= b` |
| off R1 `assert v in Vals(t);` | ✗ postcondition `ensures (forall x :: x in Vals(t) ==> x <= b) ==> AtMost(t, b)` (3 times, one per conjunct of `AtMost`) |

Without a recursive call only the first `ensures` fails. The second still verifies because of
Dafny's **automatic induction**: on a lemma about a datatype it adds the lemma's own `ensures`
for smaller values (here `lo` and `hi`) as hypotheses, and those prove the direction from the
quantifier to `AtMost` with no call (the assert is still needed, for the root). They do not
prove the first direction, from `AtMost` to the quantifier: that is what the two calls are for.
With both calls removed, too, only the first `ensures` fails; with `{:induction false}` on the
lemma and no calls, both fail. Without the assert, only the second fails.

In the exercise the same split holds for `Bounds`: its second and fourth `ensures` (into
`AllLess` and `AllGreater`) need only the assert; its first and third (out of them) need the
calls. Without one call, Dafny shows one error, on the first `ensures`. The third fails as well,
but at that return path Dafny reports the first only: replace the first `ensures` by `true` and
the error moves to the third.

### Lemma calls in function bodies

**R2 · a lemma call inside a function body, `L(x); e`,** changes the **context**: `L`'s `ensures`
at `x` are known while `e` is checked, and while the function's own `ensures` are proved for the
value `e`. In the guide, `Heap(Bin(t, v, Tip))` needs `AtMost(t, v)`, and the `requires` states the
same thing as a quantifier over `Vals(t)`. A lemma call cannot go in an `ensures`, only in the
body. Placeholders: `t: BT`, `v: int`.

| Experiment | Verifier |
|---|---|
| probe `assert AtMost(t, v);` | ✗ unknown |
| off R2 `R1_AtMostOk(t, v);` | ✗ postcondition `ensures Heap(R2_Crown(t, v))` (twice) |

In the exercise, every node a function builds, `Node(L, k, R)`, needs `AllLess(L, k)` and
`AllGreater(R, k)`. The verifier knows `L`'s contents (from the recursive call's `ensures`), so
`Bounds(L, k);` turns them into `AllLess(L, k)`. And every node it takes apart, `Node(l, k, r)`
of `t1`, gives `AllLess(l, k)` from `BST(t1)`; `Bounds(l, k);` turns that into "every key of `l`
is `< k`", which the contents argument needs. Both kinds of call go in the body, before the
value.

### Three-part results and set comprehensions

**R3 · a three-part result `function F(…): (A, bool, B)`** changes the **goal list**. Its
`ensures` speak about `F(…).0`, `F(…).1` and `F(…).2`, and a caller unpacks it with
`var (a, f, b) := F(…); e` (an expression: the value is `e`), writing `_` for a part it does not
use. The caller knows the parts **only through `F`'s `ensures`**, so each part needs one. A set
comprehension `set x | x in S && x < k` is a convenient `ensures` for a part: membership in it is
known element by element, in both directions, and so is a subset fact, with no step (the two
probes; neither is an `ensures` of `R3_Cut`, and both fail with the R3 step off). Placeholders:
`t: BT`, `k: int`.

| Experiment | Verifier |
|---|---|
| off R3 `ensures R3_Cut(t, k).0 == set x \| x in Vals(t) && x < k` | ✗ postcondition `ensures forall x :: x in R3_Low(t, k) ==> x in Vals(t) && x < k` |
| probe `assert forall x :: x in Vals(t) && x < k ==> x in a;` | ✓ known |
| probe `assert a <= Vals(t);` | ✓ known |

In the exercise, `Split(t2, k)` is the three-part result, and its comprehension `ensures` give
`Union` everything it needs about `a` and `b`: their keys are keys of `t2`, below (or above) `k`.
`Union` ignores the found flag: `var (a, _, b) := Split(t2, k);`.

### Termination on two trees

**R4 · the default termination measure of a function on two trees** changes the **goal list**.
Without a `decreases` clause Dafny compares the parameters in order, lexicographically. A
recursive call is accepted when the **first** parameter gets structurally smaller, whatever the
second one is. In `R4_Pour` the tree that shrinks, `t`, is the second parameter, and the first
one grows, so the default fails and `decreases t` names the right measure. `R4_PourFirst` puts
the shrinking tree first and needs no clause. Placeholders: `acc t: BT`.

| Experiment | Verifier |
|---|---|
| off R4 `decreases t` | ✗ termination `R4_Pour(R4_Pour(Bin(acc, v, Tip), lo), hi)` |

In the exercise, `Union(l, a)` and `Union(r, b)` shrink `t1`, the first parameter, so no clause is
needed, even though `a` and `b` are new trees of any size. `Union(a, l)` (the arguments swapped)
fails with this error at both calls.

### Worked combination

**W1 · R1 + R2:** rebuild a heap with its two subtrees swapped, all the way down. **Out:** R1 on
`hi` and on `lo` turns `AtMost(hi, v)` and `AtMost(lo, v)`, which `Heap(t)` gives, into quantifiers
over `Vals(hi)` and `Vals(lo)`. **In:** R1 on the two new subtrees turns those quantifiers back
into `AtMost`, through the recursive calls' `ensures` about `Vals`. Every call sits in the body,
before the node it is about (R2). This is the shape of `Union`'s four `Bounds` calls.

| Experiment | Verifier |
|---|---|
| probe `assert AtMost(a, v);` | ✗ unknown |
| off W1 `R1_AtMostOk(hi, v);` | ✗ postcondition `ensures Heap(W1_Flip(t))` (twice) |
| off W1 `R1_AtMostOk(lo, v);` | ✗ postcondition `ensures Heap(W1_Flip(t))` (twice) |
| off W1 `R1_AtMostOk(a, v);` | ✗ postcondition `ensures Heap(W1_Flip(t))` (twice) |
| off W1 `R1_AtMostOk(c, v);` | ✗ postcondition `ensures Heap(W1_Flip(t))` (twice) |

Each missing call costs one conjunct of `Heap` at the new node; Dafny then names the conjunct of
`AtMost` it could not prove, as `Union` does with `AllLess(l, k)`.

## Part 2 · `Intersection`

Statement: for two BSTs, `Intersection` returns a BST whose keys are the keys in both. Split
`t2` at `k` as in `Union`; the found flag says whether `k` is in `t2`. If it is, `k` stays on top.
If not, `k` must go, and the milestone `Join2` glues the two results with no key in between.

### A pivot for a `requires` over pairs

**R5 · asserting a pivot, `assert t.val in Vals(t);`,** changes the **context**. A `requires` over
pairs, "`x in Vals(t)` and `y in Vals(u)` give `x < y`", is used only at terms that match **both**
memberships. To learn that every value of `u` is above the single value `t.val`, the verifier
needs the term `t.val in Vals(t)`, and it does not unfold `Vals(t)` to find it. Once the term is
written down, the pair fact fires at `(t.val, y)` for every `y` in `Vals(u)`. Placeholders:
`t u: BT` with `t.Bin?`.

| Experiment | Verifier |
|---|---|
| probe `assert forall y :: y in Vals(u) ==> t.val < y;` | ✗ unknown |
| off R5 `assert t.val in Vals(t);` | ✗ postcondition `ensures forall y :: y in Vals(u) ==> t.val < y` |

In the exercise, `Join2(a, b)` at `a = Node(l, k, r)` needs "every key of `b` is `> k`" twice: for
the recursive call `Join2(r, b)` (whose pair `requires` then holds through `k`: keys of `r` are
`< k <` keys of `b`) and for `AllGreater` of the new right subtree. `assert k in Contents(a);`
is the pivot.

### Worked combination

**W2 · R5 + R1 + R2:** hang a heap `u`, whose values are all `<=` every value of `t`, below the
right side of `t`. The recursive call's `requires` and the new right subtree's `AtMost` both need
"every value of `u` is `<= v`", which is the pair `requires` at the pivot `v` (R5). Then R1 takes
`AtMost` out of `hi` and puts it back into the new subtree `h`. This is `Join2`'s shape, with a
heap's order in place of a search tree's.

| Experiment | Verifier |
|---|---|
| off W2 `assert v in Vals(t);` | ✗ precondition `var h := W2_Hang(hi, u);` · ✗ postcondition `ensures Heap(W2_Hang(t, u))` (3 times) |
| off W2 `R1_AtMostOk(hi, v);` | ✗ postcondition `ensures Heap(W2_Hang(t, u))` |
| off W2 `R1_AtMostOk(h, v);` | ✗ postcondition `ensures Heap(W2_Hang(t, u))` (twice) |

Without the pivot, the error at the recursive call is "function precondition could not be
proved", with the pair `requires` as its related location: `Join2` without its pivot gives the
same.

In `Intersection` itself, `Join2(L, R)` needs no pivot: `L`'s keys are below `k` and `R`'s above
`k`, which the four `Bounds` calls (as in `Union`) and `Split`'s comprehensions state, and the
verifier chains the two bounds by itself.

## Part 3 · `Difference`

Statement: for two BSTs, `Difference` returns a BST whose keys are the keys of `t1` that are not
in `t2`. It is `Intersection` with the two branches of the found flag swapped: if `k` is in `t2`
it must go (`Join2`), otherwise it stays (`Node`). No new entry; the same four `Bounds` calls go
before the `if` (R2, W1).

## Traps

- **`AllLess` is not a quantifier.** It is a recursion on the tree, so "every key in `Contents(l)`
  is `< k`" and `AllLess(l, k)` are different facts to the verifier, in both directions. Each
  conversion is a `Bounds` call (R1, R2), and a missing one shows up as "a postcondition could not
  be proved", with related location `AllLess(l, k)` or `AllGreater(r, k)` of `BST`.
- **State the bridge one direction per `ensures`.** Written as one
  `AtMost(t, b) <==> forall x :: …`, the guide's lemma still proves, but `W1_Flip` and `W2_Hang`
  then fail at the node they build, with every call in place: an `<==>` with a quantifier on one
  side is not used reliably in both directions. The milestone `Bounds` therefore has four one-way
  `ensures`.
- **Name the root key in `Bounds`.** `assert k in Contents(t);` is what gives `k < b` from the
  quantifier. Without it the direction "quantifier, so `AllLess`" fails at the root's `k < b`.
- **Call `Bounds` on the right trees.** At a node you take apart, on its subtrees (`l`, `r`), to get
  bounds out of the invariant; at a node you build, on the new subtrees (`L`, `R`, or in `Split`
  the part that goes under the old root), to put the invariant back. In `Split`'s `k < x`
  branch the new left subtree of `x` is `b`, the upper part of `Split(l, k)`, not `l`.
- **`Join2` needs a pivot.** Its `requires` is a quantifier over pairs; the fact "every key of `b` is
  `> k`" comes from it only after `assert k in Contents(a);` (R5).
- **Keep the shrinking tree first.** `Union(l, a)` terminates with no clause because `t1` is the first
  parameter. Swapping the arguments, or recursing on `t2`'s parts in the first position, gives
  "cannot prove termination" (R4).
- **`Contents`, `AllLess`, `AllGreater` and `BST` are ghost.** `if k in Contents(t2) then …` is
  rejected before verification ("a call to a ghost function is allowed only in specification
  contexts"). Use `Split`'s found flag.
- **The specs do not fix the algorithm.** They say what the result holds, not how it is computed: an
  insert-every-key `Union` passes too, if you write and prove the insert. The trees are not
  balanced, so the split form is the parallel-friendly shape, not a speed guarantee.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| connect a recursive bound to the contents | `lemma Bounds(t, b) ensures AllLess(t, b) ==> forall x :: x in Contents(t) ==> x < b` and the other three directions, one per `ensures` | R1 |
| prove such a bridge | `match t case Leaf => case Node(l, k, r) => Bounds(l, b); Bounds(r, b); assert k in Contents(t);` | R1 |
| use a lemma inside a function | `L(x); e` in the body, before the value `e` | R2 |
| bounds out of the invariant at `Node(l, k, r)` | `Bounds(l, k); Bounds(r, k);` | R2, W1 |
| the invariant back at a built `Node(L, k, R)` | `Bounds(L, k); Bounds(R, k);` | R2, W1 |
| return three values | `function F(t: Tree, k: int): (Tree, bool, Tree)`, one `ensures` per part | R3 |
| unpack them, ignoring one | `var (a, _, b) := F(t2, k); e` | R3 |
| describe a part by its elements | `ensures Contents(F(t, k).0) == set x \| x in Contents(t) && x < k` | R3 |
| recursion on the first of two trees | nothing: the default measure is the parameters in order | R4 |
| recursion on the second | `decreases t` | R4 |
| use a `requires` over pairs at one known element | `assert k in Contents(a);` (the pivot) | R5, W2 |
| glue two ordered trees with no middle key | walk down the right side of `a`: `Node(l, k, Join2(r, b))` | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
