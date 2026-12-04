# H029 · Mutable binary search tree with object nodes: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is the class, method or lemma **Rn**
there. Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: classes, constructors, methods, `requires`/`ensures`, `modifies`,
`old(e)`, `fresh(o)`, sets, `while` loops with invariants; the dynamic-frames shape of M044 and M045
(a ghost footprint `Repr`, an invariant that reads only `this, Repr`, ghost updates, what a
mutator's `fresh(Repr - old(Repr))` gives a client); and M048's recursive invariant over a chain of
objects: `decreases Repr`, the conjuncts `next in Repr && next.Repr <= Repr && this !in next.Repr
&& next.Valid()`, a recursive mutator with `decreases Repr`, and `Repr := Repr + next.Repr` after
the call. **New here:** a recursive invariant over a tree (two links per node) whose `ensures` are
frozen, disjoint sibling footprints (`!!`), an order conjunct that tells a search which side to
take, a loop whose termination measure is a footprint (a set), loop invariants for a walk down a
tree, and a local variable of a non-null class type.

**Terms.** A `TNode?` is a reference that is either a `TNode` or `null`; reading a field through it
needs it to be known non-null. A node's **subtree** is the node and every node below it. A
**binary search tree** (BST) keeps, at every node, all keys of the left subtree below the node's
key and all keys of the right subtree above it. The **footprint** `Repr` is a ghost `set<object>`:
the object and every node it owns. The **abstract state** `Contents` is a ghost `set<int>`, the
keys of the subtree (for `Tree`, of the whole tree): what a client reasons about. `A !! B` means
the sets `A` and `B` are **disjoint** (no common element); `A < B` means `A` is a **proper subset**
of `B` (inside it and smaller). A **descent** is a loop that walks one path from the root down,
moving a local reference to a child on each pass. An `ensures` on a predicate (`ensures Valid() ==>
F`) is a fact every caller gets wherever `Valid()` holds; the predicate's own body must imply it.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny H029` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`, and "this proposition could not be proved" on one conjunct of `Valid()`) | at the end of the method, that part of the invariant is false or unknown | the ghost update that re-establishes it (`Repr`, `Contents`), or a `Valid()` part that would carry the fact across the call (R1; M048's `this !in next.Repr`) |
| a postcondition could not be proved on this return path, located in `Valid`'s own body | the body does not imply one of `Valid`'s frozen `ensures` | the body part that the related location (the `ensures`) asks for |
| decreases clause might not decrease (at `left.Valid()` inside `Valid`) | the child's footprint is not known to be strictly smaller than this node's | `Valid`'s child conjunct needs `left.Repr <= Repr` **and** `this !in left.Repr` (with `this in Repr`) |
| decreases expression might not decrease (at a `while`) | one pass is not known to shrink the loop's measure | the invariant that keeps the current node valid (R4), so its child's footprint is known to be smaller |
| cannot prove termination; try supplying a decreases clause for the loop | Dafny guessed no measure for a guard such as `n != null` | a `decreases` on the current node's footprint, with a case for `null` (R3) |
| this invariant could not be proved to be maintained by the loop | invariant + guard, then one pass, do not give the invariant again | often a missing invariant (R4): without `n.Valid()` the order and `Contents` facts are unknown |
| insufficient reads clause to read field | `Valid()` reads a child's field, but no earlier conjunct put the child in `Repr` | `left in Repr` first in the child's conjunct |
| insufficient reads clause to invoke function | `Tree.Valid()` calls `root.Valid()`, which reads `root.Repr`, not known inside `Repr` | `root.Repr <= Repr` before `root.Valid()` |
| call might violate context's modifies clause | the callee may write objects the caller may not: here `root.Insert(k)` with `root.Repr` not known inside `Repr` | `root.Repr <= Repr` in `Tree.Valid` |
| target object might be null | a field read through a `TNode?` that is not known to be non-null | a `!= null` guard, the `Valid()` part that rules null out (`this !in root.Repr` keeps `root.Insert(k)` from nulling `root`), or a non-null local (R4) |
| value of expression (of type 'TNode?') is not known to be an instance of type 'TNode', because it might be null | storing a `TNode?` into a variable of the non-null type `TNode` | prove it non-null first: `Valid()`'s empty-case `ensures` and `Contents != {}` do it in `Min` |
| function precondition could not be proved | a call `n.LeftmostKey()` where `n.Valid()` is not known | an invariant `n.Valid()` (R4) |

---

## Part 1 · `Valid` (TNode)

Statement: the signature and the `ensures` are frozen; the body is yours. The `ensures` say what a
BST is: each non-null child is in `Repr`, has a strictly smaller footprint, and is `Valid()`; the
keys on the left are below `key` and those on the right above it; `Contents` is the left keys,
`key` and the right keys. The body must imply all of that, and also hold two facts `Insert` needs
that the `ensures` leave out: M048's `this !in next.Repr`, once per child, and one fact about the
two children together (R1). The order conjuncts are R2.

### Two children: disjoint footprints

**R1 · `a.Repr !! b.Repr` (disjoint footprints)** changes the **context** after a call on one of
the two. The call `a.BumpLast(k)` may write every object in `a.Repr`. `b`'s invariant, footprint
and ghost fields are stored in objects of `b.Repr`, so they survive the call only when the verifier
knows the two footprints share no object. The guide states it as a `requires` on two chains; a node
that owns two children states it in its invariant, for its two links. Placeholders: class `R1_Link`
(a chain with a ghost `Total`, the sum of the `w`'s from this box on, and a recursive
`BumpLast(k)`), and method `R1_bump(a, b, k)`.

| Experiment | Verifier |
|---|---|
| off R1 `requires a.Repr !! b.Repr` | ✗ postcondition `ensures b.Total == old(b.Total)` |
| probe `assert b.Inv();` | ✓ known |

The probe sits right after the call `a.BumpLast(k)`. In the exercise the two chains are a node's
two children and the call is the recursive `Insert` on one of them; the guide's `requires` has to
become something every caller of that `Insert` already knows. The SKELETON's part-3 checkpoint
lists the 2 errors you see in `TNode.Insert` without it.

### Keys in order

**R2 · an order conjunct `forall x :: x in hi.Vals ==> w < x`** changes the **context**: wherever
`Inv()` is known, a value below `w` cannot be in `hi`'s values, so a search for it may ignore
`hi`. The equation `Vals == L + {w} + R` alone says what the values are, not where they sit.
Placeholders: class `R2_Box` (two links, an invariant that looks one level down only, a ghost
`Vals: set<int>`), and lemma `R2_side(b, v)` for a value `v` below `b.w`.

| Experiment | Verifier |
|---|---|
| off R2 `(hi != null ==> forall x :: x in hi.Vals ==> w < x) &&` | ✗ postcondition `ensures v in b.Vals <==> (b.lo != null && v in b.lo.Vals)` |
| probe `assert b.hi != null ==> v !in b.hi.Vals;` | ✓ known |

Note the direction: the `hi` order is what lets a search for a *small* value skip `hi`. In the
exercise the order is part of `Valid`'s `ensures`, so `Contains` and `Min` get it from `n.Valid()`;
your body must still state it, or the `ensures` fails (1 error each).

## Part 2 · the TNode constructor

Statement: `ensures Valid() && fresh(Repr) && Contents == {k}`. Set `key`, both children to
`null`, `Contents := {k}` and `Repr := {this}`. A field the constructor never assigns has no known
value, not even `null`: without `left := null`, two errors, on `left in Repr` and
`this !in left.Repr` (measured on the solution).

## Part 3 · `Insert` (TNode, a milestone)

Statement (the milestone's contract, yours to change): `requires Valid()`, `modifies Repr`,
`decreases Repr`, `ensures Valid() && fresh(Repr - old(Repr))` and
`Contents == old(Contents) + {k}`. It is M048's `Append` with a three-way split on `k` against
`key`: create or recurse on `k`'s side, then repair `Repr` and `Contents` as `Append` does (take in
the child's whole footprint: the constructor promises only `fresh(Repr)`, never `Repr == {n}`).
`k == key` changes nothing. The other child's `Valid()` survives by R1, and the order survives
because the child's new keys are its old ones plus `k`, on the correct side.

## Part 4 · `LeftmostKey` (TNode, a milestone)

Statement: a ghost function, `requires Valid()`, `reads this, Repr`, `decreases Repr`, and
`ensures LeftmostKey() in Contents && forall x :: x in Contents ==> LeftmostKey() <= x`. The body is
`key` when there is no left child, else the recursive call on `left`. Dafny proves a function's
`ensures` with that same `ensures` known at the recursive call, so no lemma is needed. The stub
`key` alone fails the `ensures` (1 error). It gives `Min` a second route (see Part 9).

## Part 5 · `Valid` (Tree)

Statement: the `ensures` are frozen (`this in Repr`; the empty tree has empty `Contents`; a root
node is in `Repr`, is `Valid()`, and has the tree's `Contents`). The body is M048's
`LinkedStack.Valid` with `root` for `head`; the `ensures` leave out its two footprint facts, and the
order of its conjuncts matters (a call's reads must lie inside this predicate's). The empty case
matters to `Min`: it is how `Contents != {}` says that `root` is not null.

## Part 6 · the Tree constructor

Statement: `ensures Valid() && fresh(Repr) && Contents == {}`. Set `root := null`,
`Contents := {}`, `Repr := {this}`. No new construct.

## Part 7 · `Insert` (Tree)

Statement: the standard mutator contract with `Contents == old(Contents) + {k}`. A new root for the
empty tree, otherwise the milestone on `root`; then the same footprint repair as in Part 3, and
`Contents` from `root`. No new construct.

## Part 8 · `Contains`

Statement: `requires Valid()`, `ensures b <==> k in Contents`, no `modifies`. It must be a loop that
walks down from `root` (review rule: its compiled code calls no method or function you write).

### The measure: a footprint

**R3 · `decreases if p == null then {} else p.Repr`** changes the **goal list**: the loop must
terminate, and Dafny guesses no measure for a guard like `p != null`. A set measure decreases when
it becomes a proper subset, and `Inv()` gives `nxt.Repr < Repr` (from `nxt.Repr <= Repr`,
`this in Repr` and `this !in nxt.Repr`). When `p` becomes `null` the measure is `{}`, smaller than
any footprint (which holds its own box). Placeholders: class `R3_Box` (a chain), method
`R3_length(b)` counting its boxes.

| Experiment | Verifier |
|---|---|
| off R3 `decreases if p == null then {} else p.Repr` | ✗ termination `while p != null` |
| probe `assert p.nxt != null ==> p.nxt.Repr < p.Repr;` | ✓ known |

Measured in the exercise: `decreases n.Repr` alone (no null case) gives 2 errors, "decreases
expression might not decrease" and "target object might be null"; `decreases n` gives 1, "decreases
expression might not decrease" (Dafny orders only `null` below a non-null reference, never two
non-null ones).

### Keeping the current node valid

**R4 · `invariant p.Inv()` on a walk along the links** changes the **context** at the loop head.
The loop changes `p`, so at the head the verifier knows only the invariants about `p`. `b.Inv()` is
still known (the walk writes nothing), but nothing ties `p` to `b`, so the measure is not known to
shrink. With `var p: R4_Box := b;` (the non-null type) the guard may read `p.nxt` with no null
test, and the loop stops at the last box instead of after it. Placeholders: class `R4_Box` (a
chain), method `R4_last(b)` returning the `w` of the last box.

| Experiment | Verifier |
|---|---|
| probe `var q: R4_Box := b.nxt;` | ✗ unknown |
| off R4 `invariant p.Inv()` | ✗ termination `while p.nxt != null` |

The probe stores a `R4_Box?` into the non-null type: "value of expression (of type 'R4_Box?') is not
known to be an instance of type 'R4_Box', because it might be null". `Contains` keeps `n` nullable,
so its invariant needs a null guard; `Min` uses the non-null form.

### Carrying the question down

**R5 · `invariant v in b.Vals <==> (p != null && v in p.Vals)`** changes the **goal list**: each
pass must keep the answer the same while `p` moves on, and after the loop the question about all
of `b` is a question about `p` alone. Placeholders: class `R5_Box`, a chain sorted upward, and
`R5_has(b, v)`, which stops at the first box whose `w` is not below `v`.

| Experiment | Verifier |
|---|---|
| off R5 `invariant v in b.Vals <==> (p != null && v in p.Vals)` | ✗ postcondition `ensures r <==> v in b.Vals` |
| probe `assert v in b.Vals ==> p != null;` | ✓ known |

`Contains` is R5 on a tree: the step from `n` to `n.left` keeps the invariant by R2 (a key below
`n.key` is in `n`'s subtree exactly when it is in `n.left`'s), which `n.Valid()`'s `ensures` give.
Measured in the exercise: without the first invariant, 3 errors (the `while`'s decreases, the second
invariant "not maintained", and the postcondition at `return true`); without the second, 1 (the
postcondition at `return false`).

## Part 9 · `Min`

Statement: `requires Valid() && Contents != {}`, `ensures m in Contents && forall x :: x in
Contents ==> m <= x`. A loop down the `left` links, like `Contains` with no choice to make.

### Worked combination

**W1 · R2 + R3 + R4:** the largest value of a chain sorted upward, by walking to its last box. The
current box is valid and its values are among `b`'s (R4); every value of `b` is in `p`'s values or
below `p.w` (the walk left it behind, and R2's order puts everything left behind below the box it
moved to); the measure is `p.Repr` (R3). At the end `p` has no next box, so `p.w` is the largest of
`p`'s values.

| Experiment | Verifier |
|---|---|
| off W1 `invariant forall y :: y in b.Vals ==> y in p.Vals \|\| y < p.w` | ✗ postcondition `ensures x in b.Vals && forall y :: y in b.Vals ==> y <= x` |
| probe `assert forall y :: y in p.Vals ==> y <= p.w;` | ✓ known |

`Min` is W1 on the `left` links of a tree, mirrored: the least key, so the comparison in W1's
invariant turns around. One pass keeps it by `n.Valid()`'s order `ensures`: the keys the walk
leaves behind (`n.key` and `n`'s right keys) are on the far side of every key of `n.left`. A second
route uses the milestone `LeftmostKey`: an invariant that `n`'s leftmost key is `root`'s; after the
loop `n.key` is `n.LeftmostKey()`, and `LeftmostKey`'s `ensures` at `root` give both postconditions
(measured: it verifies).

## Traps

- **The body must prove the frozen `ensures`.** Dafny does not assume a predicate's `ensures`
  inside its own body. Each missing part of the BST (order, `Contents`, a child's `Valid()`) is
  one postcondition error in `Valid` itself, pointing at that `ensures`.
- **Keep `this` out of each child's footprint.** `left.Repr <= Repr` alone allows
  `left.Repr == Repr`; with `this !in left.Repr` (and `this in Repr`) it is strictly smaller, as the
  `ensures` demand. Writing `left.Repr < Repr` instead satisfies the `ensures` but not `Insert`:
  `left.Insert(k)` may then write this node, and `left.Valid()` is lost after the call.
- **Two children may share nodes** unless `Valid` says they do not. The failure shows up in
  `Insert`, on the *other* child (R1).
- **`Valid` reads in order.** `&&` is short-circuit: `left in Repr` must come before any read of
  `left.Repr` or `left.Contents`, and in `Tree.Valid` `root.Repr <= Repr` before `root.Valid()`.
- **Order needs both directions.** The left order is what lets a search for a *large* key skip the
  left subtree, and the right order lets a search for a *small* key skip the right one (R2).
- **The whole footprint, every time.** After a new node or a recursive call, add the child's whole
  `Repr` (`Repr + left.Repr`), not `{left}`: the constructor and `Insert` promise only that the new
  part is fresh.
- **Loops on references need a measure.** `while n != null` has no guessed `decreases`; a footprint
  is the measure, with a case for `null` (R3). The current node's `Valid()` must be an invariant, or
  the measure is not known to shrink (R4).
- **`Min` needs a non-null start.** `var n := root;` gives `n` the type `TNode?`, and the
  invariant `n.Valid() && …` fails ("target object might be null"). Write `var n: TNode := root;`: `Contents != {}` and `Valid`'s
  empty-case `ensures` prove `root != null`.
- **No recursion in the queries, no compiled helpers, no extra compiled fields.** A recursive
  `TNode` method or compiled function would make `Contains` and `Min` easy and skip the loop
  lesson, and a compiled copy of the keys would make every method trivial. All three are against
  the rules (checked in review, not by the tool). A ghost function such as `LeftmostKey` in an
  invariant is fine: it is never run.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| an object owned by its owner | `(c != null ==> c in Repr && c.Repr <= Repr && this !in c.Repr && c.Valid())` | M048 |
| a call on `a` leaves `b` alone | `a.Repr !! b.Repr` | R1 |
| values in order | `(hi != null ==> forall x :: x in hi.Vals ==> w < x)` | R2 |
| update after a new sub-object or a call on it | `Repr := Repr + c.Repr;` then the ghost update | M048 |
| call a sub-object's predicate from yours | `c.Repr <= Repr` before `c.Valid()` (reads inside reads) | |
| a ghost function down the links | `if nxt == null then w else nxt.F()` with `decreases Repr` | |
| a loop over a path of links | `while p != null … decreases if p == null then {} else p.Repr` | R3 |
| the current object stays valid | `invariant p != null ==> p.Inv()`, or `invariant p.Inv()` for a non-null `p` | R4 |
| a non-null local | `var p: R4_Box := b;` (after proving the value non-null) | R4 |
| the question carried down | `invariant v in b.Vals <==> (p != null && v in p.Vals)` | R5 |
| everything left behind is on one side | `invariant forall y :: y in b.Vals ==> y in p.Vals \|\| y < p.w` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
