# E030 · Length of append: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: a `datatype` with several constructors (`datatype T = A | B(x: int, …)`),
functions defined by `match`, lemmas with `ensures`, and a lemma call putting the lemma's
`ensures` into the context.
**New here:** structural induction in a lemma: `match` on a datatype value in a lemma body, a call
of the lemma on each part (the induction hypothesis), and `{:induction false}`, which makes those
calls necessary.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny E030` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | in the `case` the error points to, what the verifier knows does not give the `ensures`; in an induction this is usually the missing induction hypothesis | a call of the lemma on the part (R1) |
| cannot prove termination; try supplying a decreases clause | a recursive lemma call is on something not known to be smaller than the argument, e.g. on the argument itself | call the lemma on a part bound by the `case` (`t`, not `a`) |
| missing case in match statement | a `match` has no `case` for a constructor that the value may have there | add the case, with an empty body if nothing is needed there |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `LengthAppend`

Statement: `IntList` is a cons list, `Nil` or `Cons(head, tail)`. `Length(l)` counts the elements,
`Append(a, b)` puts `b` after `a`, recursing on `a`. Prove
`Length(Append(a, b)) == Length(a) + Length(b)` by induction on `a`. The lemma carries
`{:induction false}`, so Dafny does not try an induction of its own.

### Structural induction

**R1 · `match t` in a lemma, and a call on each part** (structural induction). Placeholders:
`datatype Tree = Leaf | Node(left: Tree, val: int, right: Tree)`, a binary tree `t` of that type
(`Node(l, v, r)` has left subtree `l`, value `v` and right subtree `r`), `Mirror(t)` flips `t` left
to right at every level, and the lemma `Mirror(Mirror(t)) == t`. `match t` changes the **goal
list**: the lemma's goal is proved once per constructor, and in `case Node(l, v, r) =>` the
**context** knows `t == Node(l, v, r)`, with the fields named (`_` for a field you do not need).
There, every function defined by `match t` unfolds one level by itself. A call of the lemma on a
part (`l`, `r`) changes the **context**: its `ensures` at that part becomes known, which is the
induction hypothesis. The call must be on a part, so that it terminates; a call on `t` itself is
rejected. A `case` with nothing to prove (usually the base case) is left empty.

| Experiment | Verifier |
|---|---|
| probe `assert Mirror(Mirror(t)) == t;` | ✓ known |
| probe `assert Mirror(Mirror(t)) == Node(Mirror(Mirror(l)), v, Mirror(Mirror(r)));` | ✓ known |
| probe `assert Mirror(Mirror(l)) == l;` | ✗ unknown |
| off R1 `R1_mirror_twice(l);` | ✗ postcondition `ensures Mirror(Mirror(t)) == t` |
| off R1 `R1_mirror_twice(r);` | ✗ postcondition `ensures Mirror(Mirror(t)) == t` |
| probe `R1_mirror_twice(t);` | ✗ termination `R1_mirror_twice(t);` |
| probe `lemma R1_auto(t: Tree) ensures Mirror(Mirror(t)) == t { }` | ✓ known |

The first probe sits in the `Leaf` case: the base case holds by unfolding, so it stays empty. The
second shows the one-level unfolding in the `Node` case; the third is the induction hypothesis for
`l`, which only the call supplies. Each subtree needs its own call. The `R1_auto` probe is the same
lemma without `{:induction false}` and with an empty body: Dafny proves it by an induction of its
own. That is why the exercise's lemmas carry the attribute.

### Worked combinations

**W1 · R1 on a function of two arguments:** `Graft(t, s)` hangs the tree `s` in place of the
rightmost `Leaf` of `t`, recursing on `t` only (`Graft(Node(l, v, r), s) = Node(l, v, Graft(r, s))`),
and `Size(t)` counts the `Node`s of `t`. So the induction is on `t`: `match t`, an empty `Leaf` case, and in the `Node` case one call on the
part `Graft` recurses into, `r`, with `s` unchanged. The left subtree needs no call, since `Graft`
does not touch it. The lemma: `Size(Graft(t, s)) == Size(t) + Size(s)`.

| Experiment | Verifier |
|---|---|
| off W1 `W1_size_graft(r, s);` | ✗ postcondition `ensures Size(Graft(t, s)) == Size(t) + Size(s)` |

The exercise is W1 on lists: `Append` recurses on `a` into the tail `t`, with `b` unchanged.

## Part 2 · `AppendNil`

Statement: `Append(a, Nil) == a`. R1 again, with one part (the tail) and an equation between lists
as in `R1_mirror_twice`: in the `Cons` case, with `a == Cons(h, t)`, `Append(a, Nil)` unfolds to
`Cons(h, Append(t, Nil))`, and the call on `t` gives `Append(t, Nil) == t`.

## Traps

- **`{:induction false}` on both lemmas.** Without it, Dafny proves each of them with an empty body
  by an induction of its own (R1's `R1_auto` probe), so the exercise would teach nothing. With it,
  the recursive call is needed.
- **Induct on the argument the function recurses on.** `Append` recurses on `a`, so match on `a`
  and keep `b` unchanged in the call. A call on `(t, Nil)` instead of `(t, b)` gives the wrong
  instance: "a postcondition could not be proved on this return path".
- **Call on the part, not the whole.** `LengthAppend(a, b)` inside the `Cons` case gives "cannot
  prove termination; try supplying a decreases clause". Use the name the `case` binds (`t`).
- **Both constructors need a `case`.** Leaving out the `Nil` case (or the `Cons` case) gives
  "missing case in match statement"; an empty case is fine. (Only a constructor that the context
  rules out, for example by `requires a != Nil`, may be left out.)
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| one case per constructor in a lemma | `match a` then `case Nil =>` and `case Cons(_, t) =>` | R1 |
| the induction hypothesis for a part | a call of the lemma on it: `L(t);` | R1 |
| a base case that holds by unfolding | an empty `case Nil =>` | R1 |
| induction for a function of two arguments | match on the argument it recurses on; call `L(t, b)` with `b` unchanged | W1 |
| a lemma whose recursive call must be written | `lemma {:induction false} L(...)` (frozen in the exercise) | R1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
