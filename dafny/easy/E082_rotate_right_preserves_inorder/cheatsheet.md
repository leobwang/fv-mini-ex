# E082 · Rotate right preserves in-order: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: functions with `requires`/`ensures`, a recursive `datatype` with
fields (`datatype List = Nil | Cons(head: int, tail: List)`), `match` on one value, discriminators
`l.Cons?`, sequences and `+`. **New here:** a nested constructor pattern that looks two levels
down, a `requires` on the shape of a value that lets one case be the whole match, and an
`ensures` over a ghost abstraction that a restructuring must keep.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny E082` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | the value built in the case it points to breaks that `ensures` | for a shape `ensures`: put the right key at the root or its child; for the abstraction `ensures`: put the subtrees back in their order |
| function precondition could not be proved (+ related location: the `requires`) | a function is applied to a value whose shape the caller does not know | a `requires` (or a test) on the caller that gives the shape |
| missing case in match expression: `Nil` / `Cons(_, Nil)` | no case fits a value of that shape, and nothing rules the shape out | a `requires` that rules it out (R2), or a case for it, or a final `case _` |
| destructor 'front' can only be applied to datatype values constructed by 'Cat' | a field such as `F(r).front` is read where `F(r).Cat?` is not known | state the constructor first: `F(r).Cat? && F(r).front …` |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `RotR`

Statement: `Tree` is `Leaf` or `Node(left, key, right)` with an `int` key. `Inorder(t)` lists the
keys in order: `Inorder(left) + [key] + Inorder(right)`. It is a `ghost function`: the `ensures` may
use it, compiled code may not. `RotR(t)` is the **right rotation** of balanced search trees (AVL,
red-black, treaps): `t` and its left child are nodes (the `requires`); the left child moves up to the
root, and `t` becomes the root's right child. Four `ensures` pin it down: the root's key is the old
left child's key, the root's right child is a node with the old root's key, the in-order
sequence is unchanged, and the three other subtrees, read left to right, are the old ones. The last
one is needed: other trees have the same in-order sequence (a rebuilt left subtree, for example).

### Naming the parts

**R1 · a nested pattern `case Cons(x, Cons(y, _)) => e`** changes the **context**. A constructor
pattern may contain another constructor pattern, so one case looks two levels down and names what
it finds there. In the case, `l == Cons(x, Cons(y, _))`, so `x == l.head` and `y == l.tail.head`.
A value the pattern does not fit (`Nil`, or `Cons(_, Nil)`) goes on to the next case; in a final
`case _` the verifier knows that the nested pattern did not fit, but not which other shape it is.
Placeholders: `List`, and `R1_sum2(l)`, the sum of the first two elements (`0` for a shorter list).

| Experiment | Verifier |
|---|---|
| off R1 `case Cons(x, Cons(y, _)) => x + y` | ✗ postcondition `ensures l.Cons? && l.tail.Cons? ==> R1_sum2(l) == l.head + l.tail.head` |
| probe `assert !(l.Cons? && l.tail.Cons?);` | ✓ known |
| probe `assert l.Nil?;` | ✗ unknown |

Without the step every list reaches `case _` and gets `0`. The two probes sit in `case _`: it
knows the list is not two levels deep, but it may be `Nil` or `Cons(_, Nil)`.

### One case is enough

**R2 · `requires l.Cons? && l.tail.Cons?` (a shape requires)** changes the **goal list**. Inside
the function the shape is known, so the match needs no case for the shapes the `requires` rules
out: one nested case is the whole match. Without the `requires`, that match is rejected with
"missing case in match expression: Nil" and "…: Cons(_, Nil)". In exchange, every application
`R2_swap(e)`, in code or in a spec, must prove the shape at `e`. On a value built from constructors
the verifier checks it, and evaluates the call, by itself. Placeholders: `R2_swap(l)`, which
exchanges the first two elements, and a caller `R2_use`.

| Experiment | Verifier |
|---|---|
| probe `assert rest == l.tail.tail;` | ✓ known |
| off R2 `requires l.Cons? && l.tail.Cons?` | ✗ precondition `m := R2_swap(l);` |
| probe `var bad := R2_swap(Cons(1, Nil));` | ✗ precondition `var bad := R2_swap(Cons(1, Nil));` |
| probe `assert R2_swap(Cons(1, Cons(2, Nil))) == Cons(2, Cons(1, Nil));` | ✓ known |

The step is the **caller's** `requires`: without it, `R2_use` cannot show the shape at the call.
The exercise's `RotR` is on the other side: its `requires` is given, and the body may rely on it.

### Keeping the abstraction

**R3 · an `ensures` over the abstraction, `ensures Flat(F(r)) == Flat(r)`,** changes the **goal
list**: the body must build a value that stands for the same sequence. Where the verifier sees
constructors, it unfolds `Flat` by itself (two levels on each side here), and it knows that `+` on
sequences may be regrouped: `(u + v) + w == u + (v + w)`. So a body that keeps the pieces in the
same order verifies with no proof, and a body that reorders them does not. Placeholders: `Rope`
(chunks of a sequence in a binary tree), `Flat(r)` the sequence it stands for, and `R3_regroup`,
which turns `Cat(Cat(a, b), c)` into `Cat(a, Cat(b, c))`.

| Experiment | Verifier |
|---|---|
| probe `assert Flat(r) == (Flat(a) + Flat(b)) + Flat(c);` | ✓ known |
| probe `assert Flat(Cat(a, Cat(b, c))) == Flat(a) + (Flat(b) + Flat(c));` | ✓ known |
| probe `assert Flat(Cat(b, Cat(a, c))) == Flat(r);` | ✗ unknown |

The first two probes are the two unfoldings, and the regrouping between them needs no step. The
last one moves `b` in front of `a`: that changes the sequence, and the verifier cannot prove it
(it is false for most ropes).

### Worked combinations

**W1 · R1 + R3, mirrored:** `W1_lean_left` moves the root's right child up,
`Cat(a, Cat(b, c))` to `Cat(Cat(a, b), c)`. It has no `requires`, so a final `case _` returns every
other rope unchanged, which keeps `Flat` too. The second `ensures` says that the move happens
whenever the shape allows it; it states `.Cat?` before reading `.front`.

| Experiment | Verifier |
|---|---|
| off W1 `case Cat(a, Cat(b, c)) => Cat(Cat(a, b), c)` | ✗ postcondition `ensures r.Cat? && r.back.Cat? ==> W1_lean_left(r).Cat? && W1_lean_left(r).front.Cat?` |
| probe `assert !(r.Cat? && r.back.Cat?);` | ✓ known |

Without the step every rope reaches `case _`. That still keeps `Flat`, so only the shape `ensures`
fails: the shape `ensures` is what rules out "return the input unchanged".

The exercise is W1 the other way round, on a tree with a key at every node: one nested case
(R1, with R2's `requires` instead of a final `_`), and a result that keeps the five pieces of
`Inorder(t)` in order (R3).

## Traps

- **The checker cannot force the match.** The destructor form
  `Node(t.left.left, t.left.key, Node(t.left.right, t.key, t.right))` also verifies, since the
  `requires` makes every destructor safe. The nested pattern is shorter and names the parts; the
  AVL, red-black and treap rotations later in this topic use it.
- **The identity is ruled out by the shape `ensures`, not by `Inorder`.** Returning `t` keeps
  `Inorder(t)`; the stub fails on the two key `ensures` (three errors, since the second one
  has two parts) and on the one about the subtrees.
- **Keys at the root are not enough.** `Node(a, x, Node(c, y, b))` has the right keys in the right
  places but lists `c` before `b`: two errors, on the `Inorder` ensures and on the one about the
  subtrees. Read off `Inorder(t)` as
  five pieces and keep their order.
- **A `requires` on the shape removes cases, not just errors.** Writing an extra `case _ => t` (or
  `case Node(Leaf, y, c) => t`) still verifies, since the verifier never needs it, but it is dead
  code. Without the `requires`, the same one-case match is rejected: "missing case in match
  expression" (R2).
- **`Inorder` is ghost.** The body cannot call it, and does not need to: the `ensures` mention it,
  and the verifier unfolds it (R3).
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| name a value two levels down | `case Node(Node(a, x, b), y, c) => …` | R1 |
| what a final `case _` knows | the patterns above did not fit | R1 |
| match only the shapes that can occur | `requires t.Node? && t.left.Node?`, then one nested case | R2 |
| call a function with a shape `requires` | the caller must know the shape at the argument | R2 |
| keep an abstraction (`Inorder`, `Flat`) | list it as pieces, rebuild with the pieces in the same order | R3 |
| regroup `+` on sequences | nothing: `(u + v) + w == u + (v + w)` is known | R3 |
| read a field of a function's result in an `ensures` | `F(r).Cat? && F(r).front …` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
