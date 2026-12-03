# M036 · Balanced BST from a sorted sequence: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is the lemma or function **Rn**
there. Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: datatypes and `match`, recursive functions, lemmas with
`requires`/`ensures`, sequences and slices `s[..k]`, `s[k..]`, sets, and a lemma call adding the
lemma's `ensures` at its arguments. **New here:** splitting a sequence at its middle, what a
function's own `ensures` gives at its recursive calls, bridge lemmas between two abstractions
(proved by automatic induction), and lemma calls inside a function body.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M036` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | at that expression (or that branch of a lemma), what the verifier knows does not imply the `ensures` | the missing lemma call or induction call |
| Related location: this proposition could not be proved | the failing `ensures` is a predicate (`BST`, `FrontLight`); this points into the predicate's body, at the conjunct that is not known for the new node | a fact about the parts that conjunct reads: here a bridge lemma on `l` and on `r` |
| cannot prove termination; try supplying a decreases clause | a recursive call is on an argument not known to be smaller | call on a slice of `s` (`s[..m]`, `s[m + 1..]`), or measure with `decreases \|s\|` |
| Verification out of resource | the verifier gave up, often because a needed fact is missing or stated in a form it handles badly | state the fact pointwise (`forall x :: x in A <==> x in B`) and call the lemma on the parts |
| assertion might not hold | the asserted fact is not known at that point | the call or step that supplies it, placed before the assert |

---

## Part 1 · `FromSorted`

Statement: a `Tree` is `Leaf` or `Node(left, key, right)`. `Inorder(t)` lists the keys left to
right, `Contents(t)` is the set of keys and `Size(t)` the number of nodes. `BST(t)` says that at
every node all keys of the left subtree are below the key and all keys of the right subtree above
it. `SizeBalanced(t)` says that at every node the two subtree sizes differ by at most 1.
`StrictlySorted(s)` says `s[i] < s[j]` whenever `i < j`. Write `FromSorted(s)` for a strictly
sorted `s`: a tree with `Inorder` exactly `s` that is a BST and size-balanced. The specification
reads three abstractions of a tree (a sequence, a set, a number), and the function's `ensures`
gives only the first one at its recursive calls; the work is carrying it over to the other two.

### Splitting at the middle

**R1 · `var m := |s| / 2;`** changes the **context**. For a nonempty `s`, `0 <= m < |s|`, and the
three pieces `s[..m]`, `s[m]` and `s[m + 1..]` put back together are `s`, with no step. The two
slices differ in length by 0 or 1. A property stated for all pairs of indices (`Up` in the guide,
`StrictlySorted` in the exercise) carries over to a slice by itself, and so does "every element
before position `m` is at most `s[m]`". Placeholders: `s: seq<int>`, nonempty, with
`Up(s)` = `s[i] <= s[j]` for all `i < j`.

| Experiment | Verifier |
|---|---|
| probe `assert s[..m] + [s[m]] + s[m + 1..] == s;` | ✓ known |
| probe `assert 0 <= \|s[..m]\| - \|s[m + 1..]\| <= 1;` | ✓ known |
| probe `assert Up(s[..m]) && Up(s[m + 1..]);` | ✓ known |
| probe `assert forall x :: x in s[..m] ==> x <= s[m];` | ✓ known |

### What a recursive call knows

**R2 · a function's own `ensures` at its recursive calls** changes the **context**: at a call
`F(s')` in `F`'s body, the verifier knows `F`'s `ensures` at `s'`, with no lemma (this is the
induction a function gets for free). It knows nothing else about the result: a fact the
`ensures` does not state is unknown even when it follows from one that it does. In the guide,
`Flat(a) == s[..m]` is known and `Weight(a) == m` is not. The calls on the slices need no
`decreases`: a slice of `s` counts as smaller than `s`. A sequence built anew does not, even a
shorter one (the last probe, `s` without `s[1]`). A `decreases |s|` clause, as the exercise has,
accepts a call on any shorter sequence, that one included. Placeholders: a `Rope` is `Chunk(c)` or
`Cat(front, back)`, `Flat(r)` the sequence it stands for, `Weight(r)` its number of ints.

| Experiment | Verifier |
|---|---|
| probe `assert Flat(a) == s[..m];` | ✓ known |
| probe `assert Weight(a) == m;` | ✗ unknown |
| probe `var c := R2_build([s[0]] + s[2..]);` | ✗ termination `var c := R2_build([s[0]] + s[2..]);` |

### Bridge lemmas

**R3 · a bridge lemma** (`ensures Weight(r) == |Flat(r)|`) relates two abstractions of the same
structure, so a fact about one becomes a fact about the other. It is an induction on the
structure. Written out, it is a `match` with a call on each part of a `Cat`; the calls change the
**context** by adding the lemma's `ensures` for the parts, and the abstractions unfold one level
by themselves. Dafny's automatic induction makes exactly those calls, so a lemma like this
verifies with an empty body (the `R3_auto` probe). The guide's `R3_weight` turns that off with
`{:induction false}` to show the calls. The set version is stated pointwise,
`forall x :: x in Members(r) <==> x in Flat(r)`, and with `{:induction false}` its empty body
fails. Placeholders: `r: Rope`, `Members(r)` the set of its ints.

| Experiment | Verifier |
|---|---|
| off R3 `R3_weight(a);` | ✗ postcondition `ensures Weight(r) == \|Flat(r)\|` |
| off R3 `R3_weight(b);` | ✗ postcondition `ensures Weight(r) == \|Flat(r)\|` |
| probe `lemma R3_auto(r: Rope) ensures Weight(r) == \|Flat(r)\| { }` | ✓ known |
| probe `lemma {:induction false} R3_bare(r: Rope) ensures forall x :: x in Members(r) <==> x in Flat(r) { }` | ✗ postcondition `R3_bare` |

### Lemma calls in a function body

**R4 · `L(a); e`** (a lemma call before the expression of a function body) changes the
**context** of `e` and of the function's own `ensures`: `L`'s `ensures` at `a` is known there. A
function body is one expression, so this prefix form is how a lemma's fact gets into a function.
It may come after `var x := …;` bindings, so the call can name a recursive result. Each call gives
its fact at its own argument only: two parts need two calls. Placeholders: `a b: Rope`.

| Experiment | Verifier |
|---|---|
| off R4 `R3_weight(a);` | ✗ postcondition `ensures Weight(R4_join(a, b)) == \|Flat(a)\| + \|Flat(b)\|` |
| off R4 `R3_weight(b);` | ✗ postcondition `ensures Weight(R4_join(a, b)) == \|Flat(a)\| + \|Flat(b)\|` |

### Worked combinations

**W1 · R1 + R2 + R4 with R3's `Weight` bridge:** build a rope from a nonempty sequence by halving,
with `FrontLight` (at every `Cat`, `Weight(front) <= Weight(back)`) in the `ensures`. The
recursive calls give `Flat` and `FrontLight` of the parts (R2), not their weights; the bridge on
each part, before the `Cat` expression, gives them. The error points first at the result, then
into `FrontLight`'s body, at the comparison of weights.

| Experiment | Verifier |
|---|---|
| off W1 `R3_weight(a);` | ✗ postcondition `Weight(a) <= Weight(b)` · ✗ postcondition `ensures Flat(W1_build(s)) == s && FrontLight(W1_build(s))` |
| off W1 `R3_weight(b);` | ✗ postcondition `Weight(a) <= Weight(b)` · ✗ postcondition `ensures Flat(W1_build(s)) == s && FrontLight(W1_build(s))` |

**W2 · R1 + R3 + R4 with R3's `Members` bridge:** two ropes `a` and `b` stand for the parts of an
`Up` sequence before and after position `m`. Their `Flat` sides are ordered against `s[m]` by
themselves (R1, the probe); their `Members` are not until the bridge is called on each rope.

| Experiment | Verifier |
|---|---|
| probe `assert forall x :: x in Flat(a) ==> x <= s[m];` | ✓ known |
| off W2 `R3_members(a);` | ✗ postcondition `ensures forall x :: x in Members(a) ==> x <= s[m]` |
| off W2 `R3_members(b);` | ✗ postcondition `ensures forall x :: x in Members(b) ==> s[m] <= x` |

The exercise needs both: `SizeBalanced` reads `Size` as `FrontLight` reads `Weight` (W1), and
`BST` reads `Contents` as W2's `ensures` read `Members`, with the key `s[m]` between the two
slices. Four bridge calls in all, two per subtree.

## Traps

- **The `Inorder` ensures is not enough.** With the middle split and no lemma calls, the
  `Inorder` clause already verifies (R1, R2), but there are four errors on the other clause: the
  two `Contents` conjuncts of `BST` and the two comparisons in `SizeBalanced`. Read the related
  locations to see which abstraction is missing.
- **Call the bridges on the parts, not on the new node.** `ContentsInorder(Node(l, s[m], r))`
  relates the node's keys to all of `s`, which says nothing about which side a key is on: the two
  `Contents` errors stay. Call on `l` and on `r`.
- **State the set bridge pointwise.** `ensures forall x :: x in Contents(t) <==> x in Inorder(t)`
  works with an empty body. The set equation `Contents(t) == set x | x in Inorder(t)` also proves
  by automatic induction, but `FromSorted` then runs out of resource.
- **No `{:induction false}` on the bridges.** Dafny's automatic induction proves both with an empty
  body; with the attribute an empty body fails ("a postcondition could not be proved", at the
  body's opening brace) and you must write the `match` and the two calls (R3).
- **The split point matters for `SizeBalanced` only.** `m := |s| / 2` and `m := (|s| - 1) / 2`
  both work. `m := 0` (a tree that leans right) or `|s| / 3` satisfies `Inorder` and `BST` and
  fails `SizeBalanced`.
- **`decreases |s|` is given.** Slices of `s` would terminate without it (R2), but it lets any
  shorter sequence be the argument of a recursive call.
- **Inorder, Contents, Size and the predicates are ghost.** `FromSorted` is compiled: it may call
  lemmas and mention ghost functions in its contracts, but its value cannot be computed from them
  (no `if Size(l) > …` in the body).
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** It means the verifier found no proof with what it
  knows: look for the missing lemma call.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| split a nonempty `s` around a middle element | `var m := \|s\| / 2;` then `s[..m]`, `s[m]`, `s[m + 1..]` | R1 |
| the pieces put back together | `s[..m] + [s[m]] + s[m + 1..] == s`, known with no step | R1 |
| sortedness of a slice | known with no step, for an all-pairs predicate | R1 |
| facts about a recursive result | `var l := F(s[..m]);`: `F`'s `ensures` at `s[..m]` is known | R2 |
| a fact the `ensures` does not state | a bridge lemma, called on the result | R3, R4 |
| `Size(t) == \|Inorder(t)\|` | `lemma B(t: Tree) ensures Size(t) == \|Inorder(t)\| { }` (automatic induction) | R3 |
| the same keys in the set and the sequence | `ensures forall x :: x in Contents(t) <==> x in Inorder(t)`, empty body | R3 |
| the same induction by hand | `match t case Leaf => case Node(l, _, r) => B(l); B(r);` | R3 |
| a lemma's fact inside a function | `function F(…): T { var l := …; B(l); B(r); e }` | R4 |
| a balance conjunct about sizes | the size bridge on each subtree | W1 |
| an order conjunct about key sets | the set bridge on each subtree; sortedness does the rest | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
