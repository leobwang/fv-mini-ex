# E084 · Local heap order gives a global minimum: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: a `datatype` with several constructors, functions defined by `match`,
lemmas with `requires` and `ensures`, and structural induction with `{:induction false}`: `match`
in a lemma body and a call of the lemma on each part (E030).
**New here:** multiset membership (`x in A + B`, `x in multiset{v}`), an induction whose lemma has
a `requires`, so each call is guarded by a test on the part it recurses into, and a local order
(a key compared with its children only) turned into a global fact.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails), or the errors it causes |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny E084` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | on the path the error points to (here: the branch of an `if`), what the verifier knows does not give the `ensures`; in an induction this is usually a missing induction hypothesis | a call of the lemma on the part (R2) |
| a precondition for this call could not be proved (+ related location: the `requires`) | at the call, the verifier does not know the lemma's `requires` for those arguments | guard the call with the test it needs (R2) |
| cannot prove termination; try supplying a decreases clause | a recursive lemma call is on something not known to be smaller, e.g. on the argument itself | call the lemma on a part bound by the `case` (`l`, not `t`) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `RootIsMin`

Statement: `Tree` is a binary tree of `int` keys (`Leaf`, or `Node(left, key, right)`). `Elems(t)`
is the multiset of its keys, a key that occurs twice counting twice. `LocalHeap(t)` says that at
every node the key is `<=` the key of each non-empty child; it compares a node only with its two
children. Prove that it still makes the root's key `<=` every key in the tree: for a non-empty `t`
in local heap order and any `x` in `Elems(t)`, `t.key <= x`. The lemma carries
`{:induction false}`, so Dafny does not try an induction of its own.

### Multiset membership

**R1 · `x in A + B`, `x in multiset{v}`, `x in multiset{}`** change the **context**: with no step
the verifier knows that `x in A + B` means `x in A || x in B`, that `x in multiset{v}` means
`x == v`, and that nothing is in `multiset{}`. A function that builds a multiset by `match` (`Vals`
here, `Elems` in the exercise) unfolds one level by itself, so membership in `Vals(Bin(a, v, c))`
splits into "`x == v`, or `x in Vals(a)`, or `x in Vals(c)`". And `x in Vals(t)` makes `t` a `Bin`,
since `Vals(Tip)` is empty. Placeholders: `datatype BT = Tip | Bin(lo: BT, val: int, hi: BT)`,
`Vals(t) = multiset{v} + Vals(a) + Vals(c)` at `Bin(a, v, c)`, any `x` with
`x in Vals(Bin(a, v, c))` (in `R1_members`) or `x in Vals(t)` (in `R1_not_tip`).

| Experiment | Verifier |
|---|---|
| probe `assert x == v \|\| x in Vals(a) \|\| x in Vals(c);` | ✓ known |
| probe `assert x in Vals(a) \|\| x in Vals(c);` | ✗ unknown |
| probe `assert x !in Vals(Tip);` | ✓ known |
| probe `assert t.Bin?;` | ✓ known |

The second probe fails because `x` may be the root value `v` itself: a proof by cases needs a case
for it, and it is usually the easy one.

### Induction under a `requires`

**R2 · `if x in Vals(a) { L(a, …); } else if x in Vals(c) { L(c, …); }`** changes the **context**:
in each branch its test is known, so the `requires` of the call on that part holds there. The call
is the induction hypothesis (E030): the lemma's `ensures` at that part becomes known. The remaining
case, neither test true, is `x == v`, and needs no call. A call outside the `if` fails its
`requires`, because `x` may not be in that part at all. `{:induction false}` keeps Dafny from
proving the lemma by itself (the `R2_auto` probe). Placeholders: `BT` and `Vals` as in R1,
`AllBelow(t, b)` = every value in `t` is `< b`, and the lemma
`AllBelow(t, b) && x in Vals(t) ==> x < b`.

| Experiment | Verifier |
|---|---|
| probe `assert false;` | ✓ known |
| probe `R2_below(a, b, x);` | ✗ precondition `requires AllBelow(t, b) && x in Vals(t)` |
| probe `assert x < b;` | ✗ unknown |
| off R2 `R2_below(a, b, x);` | ✗ postcondition `ensures x < b` |
| off R2 `R2_below(c, b, x);` | ✗ postcondition `ensures x < b` |
| probe `lemma R2_auto(t: BT, b: int, x: int) requires AllBelow(t, b) && x in Vals(t) ensures x < b { }` | ✓ known |

The first probe sits in the `Tip` case: `x in Vals(Tip)` is false, so the case is unreachable and
stays empty (R1). The second is the unguarded call: `x in Vals(a)` is not known. The third, before
the `if`, shows that the goal needs the calls. Each off row points at the branch that lost its call.

### Worked combinations

**W1 · R1 + R2 with a local order:** a list `Cons(h, t)` with `Chain(xs)` = each element is `<=`
the next. `Chain` compares neighbours only, yet the head is `<=` every element. Membership splits
`x` into the head or the tail (R1); in the tail, the call on `t` gives `t.hd <= x` (R2), and `Chain`
gives `h <= t.hd`, which the verifier chains by itself. The call's `requires` `t.Cons?` comes from
`x in LVals(t)` (R1, as `R1_not_tip`). The case `x == h` needs nothing. Placeholders:
`datatype IList = Nil | Cons(hd: int, tl: IList)`, `LVals(xs)` = the multiset of its elements, and
the lemma `Chain(xs) && xs.Cons? && x in LVals(xs) ==> xs.hd <= x`.

| Experiment | Verifier |
|---|---|
| probe `assert t.Cons?;` | ✓ known |
| probe `assert h <= x;` | ✗ unknown |
| off W1 `W1_head_is_min(t, x);` | ✗ postcondition `ensures xs.hd <= x` |
| probe `assert t.hd <= x;` | ✓ known |

The exercise is W1 on a tree: two children instead of one tail, so R2's two guarded calls, each
followed by W1's chaining through that child's key.

## Traps

- **`{:induction false}` on `RootIsMin`.** Without it, Dafny proves the lemma with an empty body by
  an induction of its own (R2's `R2_auto` probe), so the exercise would teach nothing. With it, the
  recursive calls are needed.
- **Guard each call.** `RootIsMin(l, x)` needs `l.Node?` and `x in Elems(l)`. Calls on both children
  with no `if` give "a precondition for this call could not be proved" at each call, and so does a
  plain `else` around the call on `r` (there `x` may be `k`, in neither child).
- **The case `x == k` needs nothing**, but it is a case: `x in Elems(l) || x in Elems(r)` is not
  known (R1's second probe).
- **No `Leaf` case is needed.** `requires t.Node?` rules it out, so `match t` with only
  `case Node(l, k, r) =>` verifies; an empty `case Leaf =>` is fine too.
- **Call on the part, not the whole.** `RootIsMin(t, x)` inside the case gives "cannot prove
  termination; try supplying a decreases clause".
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| which part of a node holds `x` | `x in Elems(l)`, `x == k`, `x in Elems(r)`: membership in `A + B` splits by itself | R1 |
| `x in Elems(t)` makes `t` non-empty | nothing: `Elems(Leaf)` is `multiset{}` | R1 |
| the induction hypothesis under a `requires` | `if x in Elems(l) { L(l, x); } else if x in Elems(r) { L(r, x); }` | R2 |
| a case ruled out by the `requires` | leave it out of the `match`, or leave it empty | R2 |
| local order to a global bound | the call on the child gives `child.key <= x`; the local order gives `k <= child.key` | W1 |
| a lemma whose recursive calls must be written | `lemma {:induction false} L(...)` (frozen in the exercise) | R2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
