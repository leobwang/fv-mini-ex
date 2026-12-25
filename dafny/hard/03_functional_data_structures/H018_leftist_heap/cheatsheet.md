# H018 · Leftist heap: merge and the logarithmic right spine: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is function or lemma **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: datatypes, `match`, functions and lemmas with `requires`/`ensures`,
multisets (`multiset{x}`, `+`, `-`, `in`), and E084: a cached field read through a total function
(`Rank(h)`, never `h.rank` on a value that may be `E`), a representation invariant that checks the
cache, and a smart constructor. **New here:** a function's `ensures` at its own recursive call, a
`match` on a pair, a `decreases` clause on cached ranks, an `assert forall` inside a function
body, facts about an empty constructor under quantifiers, `{:induction false}` on a tree lemma
(the hypotheses become calls you write), an induction that follows a function's branches, and
division by a constant.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails), or the errors a broken alternative gives |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny H018` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | on that path (a branch of an `if` or a `match` case) what the verifier knows does not imply that `ensures` | the missing lemma call or `assert`; for a function, a different value on that path |
| Related location: this proposition could not be proved | points into the body of a predicate (`HeapOrd`, `Leftist`) at the conjunct that fails | supply that conjunct: a transitivity `assert` (R3), a fact about `E` (R4), a different child order |
| function precondition could not be proved | a function is applied (`Merge(h, …)`) where its `requires` is not known for those arguments | build the argument so its facts are known (a smart constructor's `ensures`), or assert them first (R4) |
| a precondition for this call could not be proved | a lemma is called where its `requires` is not known | call first the lemma whose `ensures` is that `requires` |
| decreases clause might not decrease | a recursive call does not make the written `decreases` (here `Rank(a) + Rank(b)`) smaller, as far as the `requires` show (R2) | call on a right child, whose rank `Leftist` fixes; never on a left child |
| assertion might not hold | the asserted fact is not known at that point | the step or call that supplies it, placed before the assert |
| Verification out of resource (Merge) | the verifier gave up; here it is what a `Merge` missing its first branch's R3 assert gives, and also a wrong `Merge` (one that loses keys) | check the code first; then add the missing fact as an `assert` |

---

## Part 1 · `Merge`

Statement: `datatype Heap = E | T(rank: nat, key: int, left: Heap, right: Heap)`. `Rank(h)` reads
the cached rank (`0` for `E`), and `Leftist(h)` checks at every node `Rank(right) <= Rank(left)` and
`rank == Rank(right) + 1`: the rank is the length of the **right spine** (go right until `E`).
`Elems(h)` is the multiset of keys, and `HeapOrd(h)` says every key is `<=` every key in both of
its subtrees. `Make(k, a, b)` (E084, frozen with its body) builds a node with key `k`, putting the
child with the smaller rank on the right. `Merge(a, b)` keeps both invariants and its `Elems` is
`Elems(a) + Elems(b)`. Its frozen `decreases Rank(a) + Rank(b)` accepts only recursive calls whose
two ranks have a smaller sum. A right child always has a smaller rank than its parent.

### What the verifier knows about a recursive call

**R1 · a function's own `ensures` at its recursive call** changes the **context**. Inside the body
of `F`, a call `F(t)` is known only through `F`'s `ensures` at `t` (an induction Dafny does by
itself for functions). So every fact the outer value needs about the inner one must be an
`ensures`: in the guide, `Ordered` under the new head needs the values of the recursive result,
which is the `Vals` ensures. In `Merge`, its three ensures at the recursive call are all the
verifier knows about the merged part, and both `Make`'s `requires` and `HeapOrd` of the new node
need them. Placeholders: the counted list
`CList = Nil | Cons(len, head, tail)` with `Len`, `Vals`, `Valid`, `Ordered` and the smart
constructor `Push`, and `R1_ins(x, l)`, insertion into an ordered list.

| Experiment | Verifier |
|---|---|
| off R1 `ensures Vals(R1_ins(x, l)) == Vals(l) + multiset{x}` | ✗ postcondition `ensures Valid(R1_ins(x, l)) && Ordered(R1_ins(x, l))` |

### A `decreases` clause on cached ranks

**R2 · `decreases Cnt(t) + Cnt(u)`** changes the **goal list** of every recursive call: each call
must make the sum smaller, and the verifier proves that with the function's `requires` in the
context. `HiOk(t)` gives `t.n == Cnt(t.hi) + 1`, so the calls on `(t.hi, u)` and `(t, u.hi)` pass;
without the `requires` nothing links the cached `n` to the `hi` child, and both calls fail.
Nothing makes `Cnt(t.lo)` smaller than `Cnt(t)`, so a call on a `lo` child fails even with the
`requires` (the probe). `Merge`'s frozen `decreases Rank(a) + Rank(b)` works the same way, with
`Leftist` in the place of `HiOk`: work out which child's rank it fixes. The order of the two
arguments in a call does not matter to a sum. Placeholders: the tree
`BT = Tip | Bin(lo, val, hi, n)` with `Cnt(t)` (the cached `n`, `0` for `Tip`) and `HiOk(t)`
(every `n` is its `hi` child's `Cnt` plus 1), and `R2_down(t, u)`, a walk down the two `hi` paths.

| Experiment | Verifier |
|---|---|
| off R2 `requires HiOk(t) && HiOk(u)` | ✗ termination `1 + R2_down(t.hi, u)` · ✗ termination `else 1 + R2_down(t, u.hi)` |
| probe `ghost function R2_lo(t: BT, u: BT): nat requires HiOk(t) && HiOk(u) decreases Cnt(t) + Cnt(u) { if t.Tip? \|\| u.Tip? then 0 else 1 + R2_lo(t.lo, u) }` | ✗ termination `R2_lo(t.lo, u)` |

### Transitivity across a union

**R3 · `assert forall z :: z in Vals(b) ==> x <= z;` in a function body** changes the
**context**. Below the smaller head `x` goes the merge of `x`'s tail with all of `b`, so the order
predicate needs `x` below every value of `b`. The verifier knows `y` below every value of `b` and
`x <= y`, but whether it chains the two inside the merged multiset by itself depends on the shape of
the goal: in the guide it does not (the probe), and the assert, which asks for the chain over `b`
alone, closes the gap. One assert per branch. `Merge` has the same gap in both of its branches.
Without the assert in its second branch, `HeapOrd` fails at that branch's `Make`; without the one
in its first branch, the verifier runs out of resource on `Merge` instead of naming the gap. Placeholders: `R3_meld(a, b)`, the merge of two ordered counted lists.

| Experiment | Verifier |
|---|---|
| probe `assert forall z :: z in Vals(R3_meld(s, b)) ==> x <= z;` | ✗ unknown |
| off R3 `assert forall z :: z in Vals(b) ==> x <= z;` | ✗ postcondition `ensures Valid(R3_meld(a, b)) && Ordered(R3_meld(a, b))` |
| off R3 `assert forall z :: z in Vals(a) ==> y <= z;` | ✗ postcondition `ensures Valid(R3_meld(a, b)) && Ordered(R3_meld(a, b))` |

Each error points at its own branch's `Push(…)` line, with the related location the quantifier of
`Ordered`.

## Part 2 · `Insert`

Statement: `Insert(h, x)` keeps both invariants and adds one copy of `x` to `Elems`. It is a merge
with a one-node heap.

### A node written out versus a smart constructor

**R4 · facts about an empty child under a quantifier.** A node written out with a number in its
cache field, such as `Bin(Tip, x, Tip, 1)`, passed where a predicate with quantifiers over the
children's multisets is required: the predicate unfolds to `forall z :: z in Keys(Tip) ==> …`, and
there the verifier does not find `Keys(Tip) == multiset{}`. Asserting that fact first changes the
**context** and the call verifies. A smart constructor avoids the problem: its `ensures` state the
new node's facts directly. `Insert` faces this choice for its one-node heap: `T(1, x, E, E)`
written out fails at the `Merge` call. Placeholders: the tree
`BT = Tip | Bin(lo, val, hi, n)` with `Keys` and the max-at-the-top predicate `MaxTop`, and
`R4_root(t)`, which requires `MaxTop(t)`.

| Experiment | Verifier |
|---|---|
| probe `assert MaxTop(Bin(Tip, x, Tip, 1));` | ✗ unknown |
| off R4 `assert Keys(Tip) == multiset{};` | ✗ precondition `requires MaxTop(t) && t.Bin?` |

The precondition error has the related location `(forall z :: z in Keys(lo) ==> z <= v) && …`
in `MaxTop`, as `Insert`'s has `(forall z :: z in Elems(r) ==> k <= z)` in `HeapOrd`.

## Part 3 · `FindMin`

Statement: `FindMin(h)` of a nonempty heap is a key of `h` that is `<=` every key of `h`.

### Multiset facts that come for free

**R5 · membership and removal in multisets** need no step: they are in the **context**. Membership
in `A + B` splits into the parts, so the root's key is in the multiset, and with the order
predicate it is below every value, itself included (`x <= x`). Removing one copy of the root's key
from `multiset{x} + rest` leaves `rest`. `FindMin` is the root's key, and `DeleteMin` (Part 4)
relies on the removal fact. Placeholders: an ordered `CList` `l` with `l.Cons?`.

| Experiment | Verifier |
|---|---|
| probe `assert l.head in Vals(l);` | ✓ known |
| probe `assert forall y :: y in Vals(l) ==> l.head <= y;` | ✓ known |
| probe `assert Vals(l) - multiset{l.head} == Vals(l.tail);` | ✓ known |

## Part 4 · `DeleteMin`

Statement: `DeleteMin(h)` of a nonempty heap keeps both invariants, and its `Elems` is `Elems(h)`
minus one copy of `FindMin(h)`. Merge the root's two children (Part 1). `FindMin(h)` unfolds to
the root's key, and `Elems(h) - multiset{k}` is `Elems(left) + Elems(right)` by R5's removal fact,
with no new entry.

## Part 5 · `RankBound`

Statement: `Size(h)` counts the nodes and `Pow2(n) = 2^n`. Prove
`Pow2(Rank(h)) <= Size(h) + 1` for a leftist heap: the right spine has at most `log2(Size + 1)`
nodes. `RankBound` carries `{:induction false}`, which stops Dafny from supplying the lemma for
`l` and `r` by an induction of its own: the two hypotheses are calls you write. (Its empty body
fails either way; without the attribute one `Pow2Mono` call would finish it.) The milestone
`Pow2Mono` carries the attribute too.

### Induction on a number

**R6 · `{:induction false}` and an induction on the gap `j - i`** change the **context**:
without the attribute, Dafny's automatic induction proves monotonicity of `Pow3` with an empty body
(the probe), so the step would teach nothing. With it, the only hypothesis is the recursive call
at `(i, j - 1)`; then `Pow3(j)` unfolds once to `3 * Pow3(j - 1)`. `Pow2Mono` is the same lemma for
`Pow2`. Placeholders: `Pow3(n) = 3^n`.

| Experiment | Verifier |
|---|---|
| off R6 `R6_mono(i, j - 1);` | ✗ postcondition `ensures Pow3(i) <= Pow3(j)` |
| probe `lemma R6_auto(i: nat, j: nat) requires i <= j ensures Pow3(i) <= Pow3(j) { }` | ✓ known |

The error points at `if i < j {`.

### Induction hypotheses on a tree, and a call at chosen arguments

**R7 · `{:induction false}` on a tree lemma, and lemma calls at chosen arguments.** With the
attribute, nothing is known about the subtrees (the first probe): each induction hypothesis is a
call on a child, which puts the lemma there into the **context**. Those bound `Tips` at two
different heights. What links them to the goal is a fact about `Pow3` at two different numbers:
each call of `R6_mono`, at a child's height and `Height(t) - 1`, adds `Pow3(child height) <=
Pow3(Height(t) - 1)`. Without the attribute, automatic induction would supply both hypotheses by
itself (the second probe). In `RankBound` the hypotheses are the calls on the two children. Which
`Pow2` fact at two numbers links them to the goal is yours to find: write the goal out with
`Rank(h)` unfolded, and look at what `Leftist` says about the two child ranks. Placeholders: the
tree `BT` with
`Height(t)` (the longest path to a `Tip`) and `Tips(t)` (the number of `Tip`s), and
`R7_tips(t): Tips(t) <= Pow3(Height(t))`.

| Experiment | Verifier |
|---|---|
| probe `assert Tips(lo) <= Pow3(Height(lo));` | ✗ unknown |
| off R7 `R7_tips(lo);` | ✗ postcondition `ensures Tips(t) <= Pow3(Height(t))` |
| off R7 `R7_tips(hi);` | ✗ postcondition `ensures Tips(t) <= Pow3(Height(t))` |
| off R7 `R6_mono(Height(lo), Height(t) - 1);` | ✗ postcondition `ensures Tips(t) <= Pow3(Height(t))` |
| off R7 `R6_mono(Height(hi), Height(t) - 1);` | ✗ postcondition `ensures Tips(t) <= Pow3(Height(t))` |
| probe `lemma R7_auto(t: BT) ensures Tips(t) <= Pow3(Height(t)) { match t case Tip => case Bin(lo, _, hi, _) => R6_mono(Height(lo), Height(t) - 1); R6_mono(Height(hi), Height(t) - 1); }` | ✓ known |

All four errors point at the `case Bin(lo, _, hi, _) =>` line, as `RankBound`'s do at its
`case T(_, _, l, r) =>` line.

## Part 6 · `MergeSteps`

Statement: `Steps(a, b)` counts the recursive calls of the right-spine merge: 0 when `a` or `b` is
`E`, otherwise 1 plus `Steps(a.right, b)` when `a.key <= b.key` and 1 plus `Steps(a, b.right)`
otherwise. `Log2(n)` is `log2 n` rounded down (`0` for `n <= 1`, else `1 + Log2(n / 2)`). Prove
`Steps(a, b) <= Log2(Size(a) + 1) + Log2(Size(b) + 1)`: merging two heaps of size at most `N`
takes at most about `2 log2(N + 1)` calls. `Merge`'s frozen `decreases Rank(a) + Rank(b)` lets
`Steps` describe it: `Steps` counts the calls of the merge that goes one node down a right spine
each time. It is defined on its own and does not look at your `Merge`. `MergeSteps` has no induction
of its own; the milestones `StepsRank` and `Log2Bound` carry `{:induction false}`.

### Induction along a function's branches

**R8 · an induction that follows a function's own branches** changes the **context** in each
branch. `Walk` has three cases, so the lemma has the same three; in each recursive case the call
on `Walk`'s own recursive arguments adds the hypothesis there. `Valid(a)` gives
`Len(a) == Len(a.tail) + 1`, so each step uses up one cell, as `Leftist(a)` gives
`Rank(a) == Rank(a.right) + 1` in `StepsRank`. With no `decreases`, the measure is the parameters
in order, compared lexicographically: `(a.tail, b)` and `(a, b.tail)` are both smaller than
`(a, b)`.
Placeholders: `R8_walk(a, b): Walk(a, b) <= Len(a) + Len(b)`.

| Experiment | Verifier |
|---|---|
| off R8 `R8_walk(a.tail, b);` | ✗ postcondition `ensures Walk(a, b) <= Len(a) + Len(b)` |
| off R8 `R8_walk(a, b.tail);` | ✗ postcondition `ensures Walk(a, b) <= Len(a) + Len(b)` |

The first error points at `} else if a.head <= b.head {`, the second at `} else {`: the branch
that lost its call.

### Division by a constant

**R9 · `n / 3` in an induction call.** `Log3(n)` unfolds to `1 + Log3(n / 3)` for `n >= 3`, so the
induction call is at `(k - 1, n / 3)`. Its `requires`, `Pow3(k - 1) <= n / 3`, follows from
`3 * Pow3(k - 1) <= n` by itself (the probe): division by a literal is linear arithmetic, which the
verifier decides. The call adds `k - 1 <= Log3(n / 3)` to the **context**. `Log2Bound` has the
same shape. Placeholders: `Log3(n)`, `R9_log(k, n): Pow3(k) <= n ==> k <= Log3(n)`.

| Experiment | Verifier |
|---|---|
| probe `assert Pow3(k - 1) <= n / 3;` | ✓ known |
| off R9 `R9_log(k - 1, n / 3);` | ✗ postcondition `ensures k <= Log3(n)` |

The error points at `if k > 0 {`.

### Worked combination

**W1 · R8 + R9 chained:** the walk takes at most `Log3(n) + Log3(m)` steps when `3^Len(a) <= n`
and `3^Len(b) <= m`. One lemma call per link, at the arguments that make the link:
`Walk(a, b) <= Len(a) + Len(b)`, `Len(a) <= Log3(n)`, `Len(b) <= Log3(m)`. The attribute matters
here too: without it, automatic induction would find the first link by itself. `MergeSteps` has
the same shape, except that the `requires` of each `Log2Bound` link is not given: another spec
lemma's `ensures` supplies it.

| Experiment | Verifier |
|---|---|
| off W1 `R8_walk(a, b);` | ✗ postcondition `ensures Walk(a, b) <= Log3(n) + Log3(m)` |
| off W1 `R9_log(Len(a), n);` | ✗ postcondition `ensures Walk(a, b) <= Log3(n) + Log3(m)` |
| off W1 `R9_log(Len(b), m);` | ✗ postcondition `ensures Walk(a, b) <= Log3(n) + Log3(m)` |

All three point at the body's opening brace.

## Traps

- **`RankBound` carries `{:induction false}`.** It stops Dafny from proving it by an induction of
  its own: without the attribute, automatic induction supplies `RankBound(l)` and `RankBound(r)`
  and one `Pow2Mono` call finishes the proof. With it, both hypotheses are calls you write (R7).
- **The milestones carry `{:induction false}` too.** Without it, `Pow2Mono`, `StepsRank` and
  `Log2Bound` all verify with empty bodies. With it, each induction hypothesis is a call you write
  (R6, R8, R9). `MergeSteps` carries no attribute: it is not an induction.
- **The decreases clause pushes you to the right spine.** A `Merge` that always recurses into a left
  child gives "decreases clause might not decrease" at that call, even when it is a correct merge:
  `Leftist` bounds a left child's rank from below only. Under a test that the two children have
  equal ranks, a call on the left child is accepted too. Swapping the two arguments of an accepted
  call is still accepted (the sum is the same).
- **A missing assert can show as "out of resource".** Without the first branch's R3 assert, Dafny
  reports "Verification out of resource (Merge)", not a postcondition error. Do not trust a
  version without the asserts that happens to verify: the same code without them fails under
  other random seeds of the solver.
- **`Insert` with `T(1, x, E, E)`** fails at the `Merge` call ("function precondition could not be
  proved", related location `(forall z :: z in Elems(r) ==> k <= z)`): R4. Build it so its facts
  are known at the call.
- **A wrong `Merge` can run out of resources.** A merge that drops the other heap's root and left
  child gives "Verification out of resource (Merge)", not a postcondition error.
- **Read ranks through `Rank`.** `h.rank` on a child that may be `E` is "destructor 'rank' can
  only be applied to datatype values constructed by 'T'".
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** It means the verifier found no proof with what it
  knows: look for the missing call or `assert`.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a fact about a function's recursive result | an `ensures` of that function | R1 |
| a recursion whose `decreases` is a sum of cached ranks | calls on a child whose rank the invariant fixes (`hi`, `right`); never on the other child | R2 |
| "x below every value of b" from "y below every value of b" and `x <= y` | `assert forall z :: z in Vals(b) ==> x <= z;` before the expression | R3 |
| a one-node value passed where a predicate is required | the smart constructor, whose `ensures` state its facts | R4 |
| a written-out node passed to a predicate `requires` | `assert Keys(Tip) == multiset{};` first | R4 |
| the minimum of a heap-ordered tree | its root key; membership and removal in `multiset{k} + …` need no step | R5 |
| `3^i <= 3^j` for `i <= j` | `{:induction false}` lemma, `if i < j { L(i, j - 1); }` | R6 |
| induction hypotheses for a `{:induction false}` lemma on a tree | `L(l); L(r);` in the node case | R7 |
| a fact at two different numbers | a lemma call at those numbers, e.g. `R6_mono(Height(lo), Height(t) - 1);` | R7 |
| a bound on a two-argument recursive function | the same branches as the function, the call on its arguments in each | R8 |
| `Pow3(k) <= n ==> k <= Log3(n)` | `if k > 0 { L(k - 1, n / 3); }` | R9 |
| chain several inequalities | one lemma call per link, each at the arguments that make the link | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
