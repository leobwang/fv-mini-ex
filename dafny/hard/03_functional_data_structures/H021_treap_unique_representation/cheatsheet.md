# H021 · Treap: delete by join, and unique representation: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is function or lemma **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: datatypes, functions defined by `match`, lemmas with
`requires`/`ensures`, sets, and a lemma call adding the lemma's `ensures` at its arguments.
Structural induction with `{:induction false}` (E030), induction calls guarded by an `if` (E084),
and a rotation by a nested pattern (E083). **New here:** an invariant with two orders (a global one
on keys, a local one on priorities), a `forall` ensures proved from a local order, a lemma call
inside a function body, a `match` on a pair of trees, pairs and sets of pairs, and proving two
datatype values equal through a uniqueness lemma.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny H021` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | at that result (a case of a function, a branch of a lemma), what the verifier knows does not imply that `ensures` | the missing lemma call (RootMinPrio, an induction hypothesis, Unique), or a wrong case in the code |
| Related location: this proposition could not be proved | points into the body of `IsTreap` (or another predicate) at the conjunct that fails: `IsTreap(l) && IsTreap(r)`, a key order, or `l.Node? ==> p < l.prio` | read it to see which order breaks: keys point to the code, priorities usually to a missing RootMinPrio call |
| a precondition for this call could not be proved | the caller does not know the callee's `requires` at these arguments (`t.left.Node?`, or `Pairs(t1.left) == Pairs(t2.left)` in Unique) | guard the call with an `if`, or make the missing fact known first (RootMinPrio on both trees) |
| function precondition could not be proved | a function is applied where its `requires` is not known, such as `Join(r, l)` with the keys in the wrong order | call it on the arguments its `requires` is about |
| assertion might not hold | the asserted fact is not known at that point | the call or step that supplies it, placed before the assert |
| cannot prove termination; try supplying a decreases clause | a recursive call is not smaller in Dafny's default order on the parameters | call on parts of the arguments, keeping their order: `(a.right, b)` or `(a, b.left)` |
| missing case in match expression: _#Make2(Node(_, _, _, _), Leaf) | a `match (a, b)` has no case for that pair (`_#Make2` is Dafny's name for a pair) | add the case, e.g. `case (_, Leaf) => a` |

---

## Part 1 · `Insert`

Statement: `Insert(t, k, p)` adds the pair `(k, p)` to a treap `t` that has no pair with key `k`
or priority `p` (`Fresh(t, k, p)`), and the result is again a treap: a search tree on keys, and
each child's priority above its parent's. The keys decide where the pair goes; the priority
decides how far up it rotates. The milestone `RootMinPrio(t)` says that the root pair of a treap
has the smallest priority: every other pair `q` of `t` has `t.prio < q.1`.

### From a local order to the whole tree

**R1 · a `forall` ensures from a local order, by induction** changes the **context**. `Chain`
(like `IsTreap` on priorities) compares only neighbours. The lemma turns that into a fact about
every later element: `forall y :: y in LVals(xs.tl) ==> xs.hd < y`. The call on `xs.tl` adds that
fact one position further on, and with the local step `xs.hd < xs.tl.hd` the verifier proves it
for `xs`. The call's `requires xs.tl.Cons?` comes from the guard `if xs.tl.Cons?`; a call outside
the guard fails it. Without `{:induction false}` Dafny proves this lemma by itself (the last
probe), so the lemma carries the attribute and the call is yours. `RootMinPrio` is R1's shape with
two guarded calls, one per child. Placeholders: `xs: IList` with `Chain(xs)` and `xs.Cons?`.

| Experiment | Verifier |
|---|---|
| probe `R1_head_below(xs.tl);` | ✗ precondition `requires Chain(xs) && xs.Cons?` |
| off R1 `R1_head_below(xs.tl);` | ✗ postcondition `ensures forall y :: y in LVals(xs.tl) ==> xs.hd < y` |
| probe `assert forall y :: y in LVals(xs.tl.tl) ==> xs.tl.hd < y;` | ✓ known |
| probe `lemma R1_auto(xs: IList) requires Chain(xs) && xs.Cons? ensures forall y :: y in LVals(xs.tl) ==> xs.hd < y { }` | ✓ known |

### A lemma inside a function

**R2 · a lemma call in a function body, `L(x); e`,** changes the **context** while `e` and the
function's own `ensures` are checked: `L`'s `ensures` at `x` is known there. `R2_del(xs, x)`
removes `x`. When the head is `x` the result is the tail, and "`x` is not in the tail" is a fact
about every element of the tail, which `Chain` does not give: R1's lemma does. Insert is the same:
at `Node(l, x, xp, r)`, its `ensures IsTreap` needs every pair of `l` and `r` above `xp`, so
`RootMinPrio(t);` comes first in that case. Placeholders: `xs: IList`, `x: int`.

| Experiment | Verifier |
|---|---|
| probe `assert h !in LVals(t);` | ✗ unknown |
| off R2 `R1_head_below(xs);` | ✗ postcondition `ensures Chain(R2_del(xs, x)) && LVals(R2_del(xs, x)) == LVals(xs) - {x}` |

The probe sits before the call: the fact the call adds is not known without it.

## Part 2 · `Delete`

Statement: `Delete(t, k)` removes the pair with key `k`, if there is one: its pairs are
`set q | q in Pairs(t) && q.0 != k`. It needs `DistinctPrio(Pairs(t))`: no two pairs share a
priority. The milestone `Join(a, b)` makes one treap of two whose keys are all smaller in `a` than
in `b`; Delete replaces the node with key `k` by `Join` of its two subtrees.

### Recursion on two trees

**R3 · a function of two values by `match (xs, ys)`** changes the **goal list**: one case per
pattern of the pair, tried in order, and every combination must be covered. After `(Nil, _)` and
`(_, Nil)`, the last case has two `Cons`. Termination needs no clause: Dafny's default measure is
the pair `(xs, ys)` in order, and each call makes `xs` smaller, or keeps `xs` and makes `ys`
smaller. A call that swaps the two is not smaller in that order (the first probe). On concrete
lists the function unfolds by itself (the second probe). `Join` is R3's shape on two treaps, with
"the root of smaller priority stays on top" for `a < b`. Placeholders: `xs ys: IList`.

| Experiment | Verifier |
|---|---|
| probe `function R3_swap(xs: IList, ys: IList): IList { if xs.Cons? then R3_swap(ys, xs.tl) else ys }` | ✗ termination `R3_swap(ys, xs.tl)` |
| probe `assert R3_merge(Cons(1, Cons(4, Nil)), Cons(2, Nil)) == Cons(1, Cons(2, Cons(4, Nil)));` | ✓ known |

### Pairs and sets of pairs

**R4 · pairs `(a, b)` and `set q | q in s && C(q)`** change the **context**. `.0` and `.1` are a
pair's components, and two pairs are equal when both components are. The comprehension is the set
of the pairs of `s` that satisfy `C`. The verifier decides membership in these sets element by
element, so a true set equality needs no step; the last probe is false (a pair of `s` may have
second component `b`). This is why Delete's comprehension `ensures`, and the set algebra in Part 4,
need nothing from you. Placeholders: `s: set<(int, int)>` with no pair of key `a`, `a b: int`.

| Experiment | Verifier |
|---|---|
| probe `assert (a, b).0 == a && (a, b).1 == b;` | ✓ known |
| probe `assert (a, b) !in s;` | ✓ known |
| probe `assert (set q \| q in s + {(a, b)} && q.0 != a) == s;` | ✓ known |
| probe `assert (set q \| q in s && q.1 != b) == s;` | ✗ unknown |

## Part 3 · `Unique`

Statement: two treaps with the same set of pairs are the same tree. The shape of a treap is
determined by its contents: the pair of least priority is the root, the pairs with smaller keys
form the left subtree, and so on down. A plain search tree has no such property: the same keys fit
many shapes.

### Worked combinations

**W1 · R1 + induction: equal sets give equal values.** Two `Chain` lists with the same elements
are equal. If `xs` is a `Cons`, so is `ys` (it holds `xs.hd`). R1's lemma on **both** lists says
each head is below every other element of the common set, so the heads are equal, and the tails
then have the same elements. The call on the tails is the induction hypothesis; its `requires`
needs both R1 calls. Without `{:induction false}`, automatic induction supplies the call on the
tails (the last probe), never the two R1 calls. Unique is W1 on trees: `RootMinPrio` on `t1` and on
`t2` makes the root pairs equal, then the subtree pairs are equal by the key order, by themselves.
Unique carries `{:induction false}` like `W1_unique`, so its two subtree calls are yours, after the
two RootMinPrio calls.

| Experiment | Verifier |
|---|---|
| probe `assert ys.Cons?;` | ✓ known |
| off W1 `R1_head_below(xs);` | ✗ precondition `requires Chain(xs) && Chain(ys) && LVals(xs) == LVals(ys)` |
| off W1 `R1_head_below(ys);` | ✗ precondition `requires Chain(xs) && Chain(ys) && LVals(xs) == LVals(ys)` |
| probe `assert xs.hd == ys.hd;` | ✓ known |
| probe `assert LVals(xs.tl) == LVals(ys.tl);` | ✓ known |
| off W1 `W1_unique(xs.tl, ys.tl);` | ✗ postcondition `ensures xs == ys` |
| probe `lemma W1_auto(xs: IList, ys: IList) requires Chain(xs) && Chain(ys) && LVals(xs) == LVals(ys) ensures xs == ys { if xs.Cons? { R1_head_below(xs); R1_head_below(ys); } }` | ✓ known |

The two probes after the R1 calls are the whole step: the heads are equal and the tails have equal
sets, so the induction hypothesis applies.

## Part 4 · `DeleteInsert`

Statement: deleting the key just inserted gives the original treap back, exactly, as a tree. For a
plain search tree this is false (insert then delete can change the shape).

**W2 · W1 as a tool.** To prove two values **equal**, prove both satisfy the invariant with the
same contents, and call the uniqueness lemma. `R2_del(Put(xs, x), x) == xs`: the `ensures` of `Put`
and `R2_del` give `Chain` and the sets of both sides, the set algebra is automatic (the first
probe), and the call of `W1_unique` is the whole proof. Without `{:induction false}` Dafny proves
this lemma by itself (the last probe), which is why DeleteInsert carries the attribute. Either
argument order of the call works: equality is symmetric.

| Experiment | Verifier |
|---|---|
| probe `assert LVals(R2_del(Put(xs, x), x)) == LVals(xs);` | ✓ known |
| off W2 `W1_unique(R2_del(Put(xs, x), x), xs);` | ✗ postcondition `ensures R2_del(Put(xs, x), x) == xs` |
| probe `lemma W2_auto(xs: IList, x: int) requires Chain(xs) && x !in LVals(xs) ensures R2_del(Put(xs, x), x) == xs { }` | ✓ known |

## Part 5 · `InsertCommutes`

Statement: inserting two fresh pairs with different keys and different priorities gives the same
tree in either order: a treap does not remember the order of its history. No new entry: W2's
shape, with the two sides of the `ensures` as the two arguments of `Unique`. The `requires` of the
second `Insert` on each side (the other pair is still fresh) follow by themselves.

## Traps

- **`{:induction false}` on Unique, DeleteInsert and RootMinPrio.** Dafny's automatic induction
  proves DeleteInsert and RootMinPrio with an empty body (measured on the exercise, and in the
  guide by `R1_auto` and `W2_auto`). In Unique it would supply the two subtree calls (never the
  RootMinPrio calls), so that the two RootMinPrio calls alone would pass (`W1_auto`). All three
  carry the attribute, and the induction is yours. InsertCommutes carries none: its empty body
  fails anyway. If you delete the attribute from the milestone RootMinPrio, Dafny proves it for
  you.
- **The priority order is local.** `IsTreap` compares a node's priority only with its children's.
  Every rotation in Insert can be right and Insert still fails, with four postcondition errors
  pointing into `IsTreap`, until `RootMinPrio(t);` makes the whole subtree's priorities known.
- **Stubs make the corollaries look proved.** While Insert and Delete are still `t // TODO`,
  DeleteInsert and InsertCommutes verify with empty bodies: Dafny sees the stub bodies, and
  `Delete(Insert(t, k, p), k)` is then `t`. They fail once Insert and Delete are real.
- **Ties need `DistinctPrio`.** Two roots of equal priority cannot sit one above the other, so
  Join without its `DistinctPrio` requires fails at the case where `ap == bp` lands. Delete passes
  `DistinctPrio` on to its recursive calls and to Join by itself (a subset of a set without ties
  has none).
- **Join's argument order is the key order.** `Join(l, r)`, never `Join(r, l)`: the swapped call
  gives "function precondition could not be proved" on Join's key requires.
- **Rotations.** `match Insert(l, k, p) case Node(a, y, yp, b) => …` with only the `Node` case
  verifies: the verifier proves the result is never a Leaf. The destructor form
  `var n := Insert(l, k, p); if n.prio < xp then Node(n.left, n.key, n.prio, Node(n.right, x, xp, r)) else Node(n, x, xp, r)`
  also verifies.
- **Guard each induction call.** RootMinPrio requires `t.Node?`, so its call on a child goes under
  `if t.left.Node?` (or `t.right`); an unguarded call is "a precondition for this call could not
  be proved".
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** It means the verifier found no proof with what it
  knows: look for the missing call.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a fact about every pair below the root, from a local order | `lemma {:induction false} L(t) requires Inv(t) && t.Node? ensures forall q :: …` with `if t.left.Node? { L(t.left); }` and the same for `t.right` | R1 |
| a lemma's fact inside a function | `case Node(l, x, xp, r) => L(t); e` | R2 |
| a rotation after a recursive insert | `match Insert(l, k, p) case Node(a, y, yp, b) => if yp < xp then Node(a, y, yp, Node(b, x, xp, r)) else …` | R2 |
| a function of two trees | `match (a, b) case (Leaf, _) => b case (_, Leaf) => a case (Node(…), Node(…)) => …`; no `decreases` | R3 |
| merge two treaps | the root of smaller priority on top; recursive call on `(a.right, b)` or `(a, b.left)` | R3 |
| a pair and its parts | `(k, p)`, `q.0`, `q.1` | R4 |
| the pairs of `s` without key `k` | `set q \| q in s && q.0 != k`; equalities about it need no step | R4 |
| two values with the same contents are equal | induction; the least element is the root/head of both (R1's lemma on both); then the recursive call on the parts | W1 |
| prove `F(…) == t` for a uniquely represented structure | `Unique(F(…), t);` | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
