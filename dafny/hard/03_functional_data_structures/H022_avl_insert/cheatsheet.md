# H022 · AVL insert with rotations: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is the function or lemma **Rn_…**
there (R1 also covers `Join`). Toggle its step and watch the same errors appear. Generic
annotations are in [`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: datatypes and `match`, recursive functions, lemmas, `requires`/`ensures`,
sets (`+`, `in`). A cached field read through a total function and a smart constructor (E085),
nested patterns and rotations (E083), a BST invariant over a `Contents` set and rebuilding a path
(H019). **New here:** a smart constructor whose `requires` are the invariants' conditions at one
node, so each call is its own goal; the set equation of a node you opened, so that a `forall`
bound on its keys fires; restating an invariant at a deeper node, so that it unfolds one more
level; and a one-case `match` justified by comparing cached heights.

The guide's objects: `BT` is a binary tree (`Tip` or `Bin(lo, val, hi, size)`) whose nodes cache
their node count. `Sz(t)` reads the cache (0 for `Tip`), `Vals(t)` is the set of values (a
`ghost function`, like the exercise's `Contents`), `Counted(t)` says every cache is right (a
cached-field invariant, like the height part of `Balanced`) and `Below(t, k)` says every value is
`< k` (a `forall` bound, like the two bounds inside `BST` and `Ordered`). `Join(a, x, b, k)` is the
guide's smart constructor.

The exercise's symbols: the **height** of a tree is the number of nodes on its longest path from
the root down to a `Leaf` (0 for a `Leaf`); `H(t)` reads the cached one. `Max(a, b)` is the larger
of two `nat`s. A **rotation** rearranges a node and one or two of its children so that the keys
keep their left-to-right order and the heights even out: a **single** rotation lifts the taller
child, a **double** rotation lifts the taller child's inner child (two levels up). `Contains`
needs no new entry; `Insert` and its milestones need all of them.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny H022` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| function precondition could not be proved (+ related location: a clause of the callee's `requires`) | at that call, the verifier does not know the callee's `requires` for these arguments; the related location names the clause, and further related locations the line inside a predicate that failed (`Ordered`, `BST`, `Balanced`) | supply that fact: a set equation (R2), a restated invariant (R3), or a different branch condition |
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | on that branch, what the verifier knows does not imply that `ensures` | the step that supplies the missing fact; with `Mk`'s `requires`, the error usually moves to a call instead |
| assertion might not hold (+ related location: a line of a predicate) | the asserted predicate is not known there, and unfolding it did not prove the line named | restate the predicate one level higher first (R3, W1) |
| missing case in match expression: Leaf | a `match` without a `Leaf` case, where the verifier does not know the value is a `Node` | the comparison or `requires` that rules `Leaf` out (R4), or the case |
| destructor 'height' can only be applied to datatype values constructed by 'Node' | `t.height` on a `t` that may be a `Leaf` | read the cache with `H(t)` |
| a call to a ghost function is allowed only in specification contexts (consider declaring the function without the 'ghost' keyword) | a compiled body calls `Contents` (for example `Contains` written as `x in Contents(t)`) | compute the answer in code; keep `Contents` in `requires`, `ensures` and asserts |
| a call to a ghost predicate is allowed only in specification contexts (consider declaring the predicate without the 'ghost' keyword) | a compiled body calls `BST`, `Balanced` or `Ordered` | compare cached heights with `H` in code; keep the predicates in `requires`, `ensures` and asserts |

---

## Part 1 · `Contains`

Statement: for a BST `t`, `Contains(t, x)` is true exactly when `x` is a key of `t`.

No new entry. It is the BST descent: a `Leaf` contains nothing; at a node, compare `x` with the
key and either answer at once or recurse into the one side where `x` can be. The recursive call's
`ensures` is known at the call by itself. No proof step is needed, for the reason R2 explains
from the other side: after the `ensures` unfolds `x in Contents(t)` into membership in the left
set, the key or the right set, the goal itself contains the term `x in Contents(r)` (or
`… Contents(l)`), and the `forall` bound inside `BST(t)` fires on it. In the rotations below the
goal is about `l`'s own key, not about that key's membership in `Contents(l)`, and that is why
they need the set equation. Descending into the wrong side gives "a postcondition could not be proved on this
return path" at that call; `x in Contents(t)` as the body is rejected as a ghost call.

## Part 2 · `Mk` (milestone)

Statement: the node with children `l` and `r` and key `k`, with its height computed. Its
`requires` are what `Balanced` and `BST` check at one node: both children balanced, their heights
within 1, and `Ordered(l, k, r)` (both children BSTs, `l`'s keys below `k`, `r`'s above). Its
`ensures` say the node is balanced and a BST, give its `Contents` and its height.

### A smart constructor with the local conditions as `requires`

**R1 · a smart constructor whose `requires` lists what the invariants check at one node**
changes the **goal list** of every caller: each call is one goal, "those conditions hold for these
arguments". A call that fails is reported **at that call** ("function precondition could not be
proved"), and the related locations name the clause that failed, then the line inside the
predicate. Its `ensures` tell the caller everything about the new node, so a call nested inside
another call needs no unfolding (the probe: the inner node's values are known). In the guide,
`Join` builds a node of a counted tree whose values are all below `k`; `R1_Two` nests two calls,
and the inner one needs `x < y`. Placeholders: `x y k: int` with `x < y < k`.

| Experiment | Verifier |
|---|---|
| off R1 `requires x < y` | ✗ precondition `requires Below(a, k) && x < k && Below(b, k)` |
| probe `assert Vals(Join(Tip, x, Tip, y)) == {x};` | ✓ known |

In the exercise, `Mk`'s body is the node with the cached height that `Balanced` asks for at a
node, the children's heights read through `H` (E085). Nothing in it needs a proof. The `requires` are what pays off later: when a rotation
is wrong or a fact is missing, the error lands on the one `Mk` call whose node is not balanced or
not ordered, with the failing clause named. Deleting `Mk`'s contract still lets the solution
verify (the verifier unfolds a non-recursive function's body), but then a missing step shows up
as a postcondition error on the whole result.

## Part 3 · `FixLeft` (milestone)

Statement: `l` is exactly two taller than `r` (the only imbalance an insertion creates); both are
balanced and `Ordered(l, k, r)`. Return a balanced BST with the same keys, whose height is
`H(l)` or `H(l) + 1`.

### Opening a node that cannot be a `Leaf`

**R4 · a `match` with one case** is accepted when the context rules out the other constructor.
Comparing cached numbers can do that: `Sz(b) > Sz(a) >= 0` means `Sz(b) != 0`, and
`Sz(Tip) == 0`, so `b` is a `Bin`. The verifier proves the match complete by itself; no step is
needed. Placeholder: `t: BT` with `Sz(t.lo) < Sz(t.hi)`.

| Experiment | Verifier |
|---|---|
| probe `assert b.Bin?;` | ✓ known |

In the exercise, `H(l) == H(r) + 2 >= 2` rules out `l == Leaf`, and in the double rotation the
right child of `l` being strictly taller than the left child rules it out for that child: both
matches need no `Leaf` case.

### The set equation of the opened node

**R2 · `assert Vals(t) == Vals(a) + {x} + Vals(b);`**, the set equation of a node you opened,
changes the **context**. A `forall y :: y in Vals(t) ==> …` fact (here inside `Below(t, k)`) is used
only at terms `… in Vals(t)` already in the proof. `x < k` mentions `x`, not `x in Vals(t)`, so
the fact never fires for it (the second probe), even though `x in Vals(t)` is provable (the first
probe). Once the equation is written down, membership in a piece is membership in `Vals(t)`, and
the fact applies to the node's value and to every value of its subtrees. Placeholders: `t: BT`, a
`Bin`, and `k: int`.

| Experiment | Verifier |
|---|---|
| probe `assert x in Vals(t);` | ✓ known |
| probe `assert x < k;` | ✗ unknown |
| off R2 `assert Vals(t) == Vals(a) + {x} + Vals(b);` | ✗ postcondition `ensures t.val < k && Below(t.hi, k)` · ✗ postcondition `forall y :: y in Vals(t) ==> y < k` |

In the exercise the bounds come from `Ordered(l, k, r)`: every key of `l` is `< k`, as a fact about
`y in Contents(l)`. The rotations need it for `l`'s own key and for the keys of its children, and
in the double rotation for the grandchild's key and subtrees. One equation for `l`, right after
opening it, is enough: the deeper `Contents` unfold by themselves (W1's probe).

### Restating an invariant at a deeper node

**R3 · `assert Counted(m);`**, restating the invariant at a deeper node, changes the **context**.
The verifier unfolds a predicate it knows only a level or two below where it learned it. From
`Counted(t)` it knows `Counted(g)` and `Counted(m)` for the child `g` and the grandchild `m` (the
first probe), but not what `Counted(m)` says about `m`'s own children (the second probe). The
assert is proved from the level above, and then `Counted(m)` is unfolded too. How deep the
verifier gets by itself depends on the rest of the proof: in W1 the child needs the step as well.
Restate the predicate at the node just above the facts you miss. Placeholder: `t: BT` with
`t.lo.hi` a `Bin`.

| Experiment | Verifier |
|---|---|
| probe `assert Counted(m);` | ✓ known |
| probe `assert Counted(m.lo);` | ✗ unknown |
| off R3 `assert Counted(m);` | ✗ postcondition `ensures Counted(t.lo.hi.lo) && t.lo.hi.size == Sz(t.lo.hi.lo) + 1 + Sz(t.lo.hi.hi)` · ✗ postcondition `n == Sz(a) + 1 + Sz(b)` |

In the exercise the double rotation needs the heights of the grandchild's two subtrees (for
`Balanced` of the two new inner nodes) and that they are BSTs. Both facts sit inside `Balanced`
and `BST` of the grandchild, one level below what the `requires` give: restate each invariant
there, as R3 restates `Counted(m)`.

### Worked combination

**W1 · R1 + R2 + R3 + R4:** lift a grandchild to the root. `t = Bin(Bin(a, x, m), v, e)`, where
`m` (the right child of `t`'s left child) is the bigger of the two children (so a `Bin`, R4), and
`m = Bin(c, y, d)`. The result puts `y` at the root, `Join(a, x, c)` on its left and
`Join(d, v, e)` on its right: the same values, five pieces regrouped. Every `Join` call is a goal
(R1). Its `Below` clauses need the bound of `Below(t, k)` on `x`, `y`, `v` and every piece: the
set equation of `t`, the node where `Below` is known (R2). Its `Counted` clauses need `Counted(c)`
and `Counted(d)`: restate `Counted` at `g` and at `m` (R3).

| Experiment | Verifier |
|---|---|
| off W1 `assert Vals(t) == Vals(g) + {v} + Vals(e);` | ✗ precondition `requires Below(a, k) && x < k && Below(b, k)` · ✗ precondition `forall y :: y in Vals(t) ==> y < k` |
| off W1 `assert Counted(g);` | ✗ assertion `assert Counted(m);` · ✗ precondition `requires Counted(a) && Counted(b)` |
| probe `assert Vals(m) == Vals(c) + {y} + Vals(d);` | ✓ known |
| off W1 `assert Counted(m);` | ✗ precondition `requires Counted(a) && Counted(b)` |

Without the restatement at `g`, the one at `m` fails as an assertion: it can be proved only from
`Counted(g)`'s unfolding. W1 has the shape of the exercise's double rotation, without the order
between the pieces and without the heights; in the exercise the bound comes from `Ordered`, and
the side each piece goes to is fixed by the key order.

The exercise's single rotation (left child of `l` at least as tall as its right child) lifts
`l`'s key to the root and needs only the set equation of `l`: which subtree moves to the other
side is decided by the key order alone.

## Part 4 · `FixRight` (milestone)

Statement: the mirror image of `FixLeft`: `r` is exactly two taller than `l`. Open `r`, write its
set equation (R2); if its right child is at least as tall as its left child, rotate once to the
left; otherwise open its left child, restate `Balanced` and `BST` there (R3) and lift its key.
No new entries.

## Part 5 · `Insert`

Statement: inserting into a balanced BST gives a balanced BST with the old keys plus `x`, whose
height is the old one or one more.

The frozen `ensures H(t) <= H(Insert(t, x)) <= H(t) + 1` is what makes the recursion work: at the
recursive call `Insert(l, x)` it is known by itself (a function's own `ensures` at its recursive
call), so the new left child `l'` is 0 or 1 taller than `l`. Since `l` and `r` differed by at
most 1, `H(l') - H(r)` is between -1 and 2. Exactly 2 is `FixLeft`'s `requires`; otherwise `Mk`'s
height clause holds (R1). `Ordered(l', k, r)` follows from `Insert`'s `Contents` `ensures` and
`x < k` with no step. With `x == k` the tree is returned unchanged.

## Traps

- **Single or double: "at least as tall", not "taller".** `FixLeft` rotates once when `l`'s left
  child is at least as tall as its right child. With a strict comparison, equal heights go to the
  double rotation, whose new left node can then have children two apart: "function
  precondition could not be proved" at that call, related location `-1 <= H(l) - H(r) <= 1`.
  (An insertion never produces equal heights there, but `FixLeft`'s `requires` allows them.)
- **A rotation that keeps the heights but breaks the order** fails at an `Mk` call with related
  location `Ordered(l, k, r)`: follow the related locations down to the bound that fails.
- **Read heights with `H`, never `.height`** on a child: a `Leaf` has no `height` field, and
  `l.height` is rejected ("destructor 'height' can only be applied to datatype values constructed
  by 'Node'") unless `l` is known to be a `Node`.
- **The set equation goes on the node whose bound you know**, the one `Ordered` talks about (`l`
  in `FixLeft`). The grandchild's equation is not needed: the deeper `Contents` unfold by
  themselves.
- **"Could not be proved" one level too deep.** `Balanced(l)` gives facts about `l`'s children,
  not about its grandchildren's children. Restate both invariants at the grandchild before
  building nodes from its subtrees.
- **Insert only rebalances one side.** After inserting into `l`, only `l` can have grown, so only
  `FixLeft` is needed there, and only when the new left child is exactly two taller than `r`.
  Always calling `Mk` fails at that call (related location `-1 <= H(l) - H(r) <= 1`).
- **`Contents`, `BST` and `Balanced` are ghost.** They can appear in `requires`, `ensures` and
  asserts, never in a compiled body. The milestones' `ghost predicate Ordered` is ghost too. The
  message names the kind: "ghost function" for `Contents`, "ghost predicate" for the others.
- **Running time is not checked.** The spec fixes the result's invariants, keys and height, not
  how it is computed. A `Contains` that searches both subtrees verifies too; the descent into one
  side is the point of a BST. Rebalancing on the way back up, one node per level, is the AVL
  algorithm.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a membership test on a BST | descend into one side; no step: the `ensures` already names `x in Contents(…)` of the side skipped | R2 |
| build a node so that every call is its own goal | `function Join(a, x, b, k) requires <the invariants at one node> ensures …` | R1 |
| a cached field | computed from the children's caches, read with a total function (`Sz`), never `.size` on a child | R1 |
| open a node the context proves non-empty | `match b case Bin(_, y, _, _) => …` (one case) | R4 |
| make a `forall` bound on `Vals(t)` fire on `t`'s pieces | `assert Vals(t) == Vals(a) + {x} + Vals(b);` right after opening `t` | R2 |
| facts about a grandchild's children | restate the invariant at the node just above them: `assert Counted(m);` | R3, W1 |
| regroup a node, its child and a grandchild | every new node through the smart constructor; set equation at the node whose bound is known; restate the invariant at the child and the grandchild | W1 |
| read a failed call | "function precondition could not be proved" + related locations: the `requires` clause, then the predicate line | R1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
