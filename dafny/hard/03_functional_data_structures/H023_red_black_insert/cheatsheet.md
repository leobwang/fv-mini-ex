# H023 · Red-black insert (Okasaki): cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is function or lemma **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: datatypes and `match`, recursive functions and predicates with
`requires`/`ensures`, lemmas, sets, `ghost`, a function's `ensures` being known at its recursive
calls and at every call, and `{:induction false}` (Dafny's own induction turned off).
**New here:** a `match` on a tuple with nested constructor patterns and a catch-all case, an
`assert` on the middle node of a nested pattern (a stepping stone for predicates that unfold one
level), an invariant weakened at the root for the recursion (Infra) and repaired at the top, and a
strengthened induction whose extra term depends on the root.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny H023` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | at that branch, what the verifier knows does not imply the `ensures`; the error points at the expression returned there (a lemma: at the `case` or at the body's opening brace) | the missing step before that expression: an `assert` on a middle node (R2), or a lemma call (R3) |
| Related location: this proposition could not be proved | points into the body of a predicate used by the failing goal (`BST`, `BlackBal`, `RB`) at the conjunct that does not hold | supply the fact that conjunct needs |
| function precondition could not be proved | a function is applied where its `requires` is not known (here: `BalanceL`/`BalanceR` called on `Ins`'s result); the related location is the `requires` | a stronger `ensures` on the function whose result is passed |
| a precondition for this call could not be proved | a lemma is called where its `requires` is not known | a different lemma whose `requires` holds there (a strengthened one, R3) |
| assertion might not hold | the asserted fact is not known at that point | the step that supplies it, placed before the assert |
| a call to a ghost function is allowed only in specification contexts | a compiled body calls `Contents`; reported before verification | compute the answer from the tree's keys |

---

## Part 1 · `Member`

Statement: a red-black tree is `E` (empty) or `T(c, l, k, r)`, a node with color `c` (`R` red or
`B` black), left subtree `l`, key `k` and right subtree `r`. `Contents(t)` is the set of its keys.
`BST(t)`: at every node the keys of `l` are `< k` and those of `r` are `> k`. `Member(t, x)` must
return whether `x` is a key of `t`.

No new construct: the colors play no part, and this is the search of a binary search tree. `BST(t)`
unfolds one level by itself, and the recursive call's `ensures` is the answer for the subtree.
`Contents` is ghost, so the body compares `x` with the keys.

## Part 2 · `Insert`

Statement: `IsRed(t)`: `t` is a red node. `BH(t)`, the black height, counts the black nodes on the
path down the left edge (`E` counts 0). `BlackBal(t)`: at every node `BH(l) == BH(r)`, so every path
down meets equally many black nodes. `NoRedRed(t)`: no red node has a red child. `RB(t)`: `BST`,
`BlackBal`, `NoRedRed`, and a root that is not red. `Insert(t, x)` must keep `RB` and add `x` to
`Contents`. Okasaki's method: insert `x` as a red leaf, which keeps every black height; repair a
red node with a red child on the way back up, at its black grandparent, by a rotation into a red
node over two black ones; color the root black at the end. During the recursion the red rule may
fail at the root of the returned subtree; `Infra(t)` (both subtrees of `t` satisfy `NoRedRed`) is
that weaker invariant.

### Nested patterns on a tuple

**R1 · `match (e1, e2)` with nested constructor patterns** changes the **goal list**: one goal per
case, and in each case the scrutinee has that case's shape, with the pattern's names bound
(`xs == ICons(x, ICons(y, rest))`). Cases are tried in order. The catch-all `case _` knows that no
earlier pattern matched, and nothing more. A pattern can look several constructors deep, and fix a
constructor in one component (`true`, or a color) while binding names in another. Placeholders:
`datatype IList = INil | ICons(head, tail)`, `FirstTwoUp(xs)` (the first two elements, if any, are
in order), `up: bool`.

| Experiment | Verifier |
|---|---|
| off R1 `case (true, ICons(x, ICons(y, rest))) => if x <= y then xs else ICons(y, ICons(x, rest))` | ✗ postcondition `ensures up ==> FirstTwoUp(R1_order(up, xs))` |
| probe `assert !(up && xs.ICons? && xs.tail.ICons?);` | ✓ known |
| probe `assert !up;` | ✗ unknown |

Without the first case, every input falls through to `case _ => xs`, and an unordered pair is
returned as it is. The two probes sit in the catch-all: it knows the pattern failed, not why. In
the exercise, `BalanceL`'s catch-all knows that `l` is not a red node with a red child; together
with `Infra(l)` that is `NoRedRed(l)`, which the black-node case needs.

### Facts two levels down

**R2 · `assert P(Bin(a, x, b));` on the middle node of a nested pattern** changes the **context**. A
recursive predicate on a variable unfolds **one** level by itself: from `Pos(t)` the verifier learns
`Pos(t.lo)`, but not what `Pos` says inside `t.lo`. Asserting the predicate on the middle node,
rebuilt from the pattern's names, gives it a term built from a constructor, and that term unfolds
again: `Pos(a)`, `x > 0` and `Pos(b)` become known. Placeholders:
`datatype BT = Tip | Bin(lo, val, hi)`, `Pos(t)` (every value is positive).

| Experiment | Verifier |
|---|---|
| probe `assert Pos(t.lo);` | ✓ known |
| probe `assert Pos(a);` | ✗ unknown |
| off R2 `assert Pos(Bin(a, x, b));` | ✗ postcondition `ensures Pos(R2_rotate(t))` |

The probe pair is the gap: one level is known, two are not. In the exercise the inner red node of
each rotation case sits two levels inside `l` (or `r`), and two predicates need it, `BST` and
`BlackBal`: assert both on that node, as one `&&`. `NoRedRed` needs no step there, because `Infra`
already reaches one level further.

### Worked combination

**W1 · R1 + R2:** a tuple match whose first case looks two levels into `t` (its right child is a
node) and rebuilds the five pieces as two nodes, the shape of a rotation. `Pos` of the result needs
`Pos(b)` and `Pos(c)`, which sit inside `t.hi`: the R2 step on that middle node. The set of values
needs no step.

| Experiment | Verifier |
|---|---|
| off W1 `assert Pos(Bin(b, y, c));` | ✗ postcondition `ensures Pos(W1_lift(go, t, z, u))` |

Each rotation case of `BalanceL` and `BalanceR` is W1's shape: a pattern on `(col, l)` or
`(col, r)`, one `assert` of `BST` and `BlackBal` on the inner red node, and the rebuilt tree.

## Part 3 · `HeightBound`

Statement: `Height(t)` counts the nodes on the longest path down. Prove `Height(t) <= 2 * BH(t)` for
every `RB` tree: no path is more than twice as long as the black height, because red nodes never
come two in a row.

### Strengthening the induction

**R3 · a strengthened induction** changes the **goal**. When the fact you want is too weak to be
its own induction hypothesis, prove a stronger statement whose extra term depends on the root, then
get the fact as a corollary. In the guide, "at most half the lamps, rounded up, are on" (in a row
where no two neighbouring lamps are both on) fails as an induction: a lit first lamp needs the rest
to have at most half its lamps on rounded **down**, which the rounded-up hypothesis does not give.
The strong form charges the extra lamp only when the first lamp is on:
`2 * Lit(xs) <= Len(xs) + (if Lead(xs) then 1 else 0)`. With `{:induction false}` the recursive call
is the induction hypothesis. Placeholders: `datatype Lamps = Dark | Lamp(on, next)`, `Lead(xs)`
(the first lamp is on), `Spaced(xs)` (no two neighbouring lamps on), `Lit(xs)`, `Len(xs)`.

| Experiment | Verifier |
|---|---|
| off R3 `R3_strong(n);` | ✗ postcondition `ensures 2 * Lit(xs) <= Len(xs) + (if Lead(xs) then 1 else 0)` |
| probe `lemma {:induction false} R3_weak(xs: Lamps) requires Spaced(xs) ensures 2 * Lit(xs) <= Len(xs) + 1 { match xs case Dark => case Lamp(_, n) => R3_weak(n); }` | ✗ postcondition `ensures 2 * Lit(xs) <= Len(xs) + 1` |

The probe is the weak statement proved the same way: true, but its induction hypothesis is too
weak. In the exercise, `HeightBound` requires `RB(t)`, whose root is not red, while a subtree's
root may be red, so `HeightBound` cannot be called on the subtrees. The strong form is yours to
state: keep in its `requires` only what every subtree of an `RB` tree has, and find the extra term
that a red root costs (the R3 probe shows what a term that ignores the root does).

### Worked combination

**W2 · R3, then the corollary:** with the first lamp off, the strong form's extra term is 0, and one
call gives the clean bound `2 * Lit(xs) <= Len(xs)`. This lemma also carries `{:induction false}`:
without it, Dafny proves it by an induction of its own, two lamps at a time.

| Experiment | Verifier |
|---|---|
| off W2 `R3_strong(xs);` | ✗ postcondition `ensures 2 * Lit(xs) <= Len(xs)` |

`HeightBound` is W2's shape: `RB(t)` says the root is not red, and one call of your strong lemma
is the whole proof. The strong lemma itself is R3's shape on a tree: a `match` with a call on `l`
and one on `r`.

## Traps

- **Your strong lemma and `{:induction false}`.** Once its statement is right, Dafny proves it
  with an empty body by an induction of its own, unless it carries `{:induction false}`; with the
  attribute, the body needs `match t` and a call on `l` and on `r`. Either way the statement is the
  work. A statement that is too weak (an extra term of 1 whatever the root's color) fails at its
  `case T(_, l, _, r) =>`, and `HeightBound` fails at its opening brace. `HeightBound` needs no
  attribute: its empty body already fails, at the opening brace.
- **`HeightBound` by its own induction fails.** Calling it on `l` and `r` gives "a precondition for
  this call could not be proved", related location `BST(t) && BlackBal(t) && NoRedRed(t) &&
  !IsRed(t)`: a subtree's root may be red. Prove the strong form first (R3).
- **One level by itself.** Without the `assert` on the inner red node, a rotation case fails on
  `ensures BST(…) && BlackBal(…)`, related locations in `BST` and in `BlackBal` (two errors in
  `BalanceL`'s first case, up to five in the others). `./check` shows the related
  locations of the last errors only, perhaps just the `BlackBal` ones; the `BST` conjunct is still
  needed (`./check -v` shows all). Asserting
  only `BST` leaves the `BlackBal` error. `assert BST(l.l) && BlackBal(l.l);` works too: it names the
  same node with destructors.
- **The full invariant is false for `Ins`.** `ensures NoRedRed(Ins(t, x))` fails at both rebalance
  branches: under a red node, the child's result may have a red root, which only the black
  grandparent (or the final recoloring) can repair. Hence `Infra` in general and `NoRedRed` when
  `t`'s root is not red. Either of those two `ensures` alone still verifies, since Dafny unfolds
  `Ins` at a recursive call one level and recovers the other; dropping both fails at the
  `BalanceR` call. `ensures Ins(t, x).T?` can go too: the `Contents` ensures puts `x` in the
  result, so it is a node anyway. It stays because it says what `Insert`'s one-case match needs.
- **The black height is part of the contract.** Without `BH(Ins(t, x)) == BH(t)`, the calls to
  `BalanceL` and `BalanceR` fail their `requires BlackBal(l) && BlackBal(r) && BH(l) == BH(r)`.
- **Recolor the root.** Returning `Ins(t, x)` as it is fails `ensures RB(Insert(t, x))` at
  `!IsRed(t)`. A match on `Ins(t, x)` with the single case `T(_, a, y, b)` is enough, and it
  verifies against `Ins`'s contract even while `Ins`'s body is still a hole: an `ensures` that its
  own body does not yet prove is still what callers know.
- **One four-case `Balance` costs more.** Okasaki's single `balance` with all four cases and the
  same asserts verifies at the learner limit, but it is one large proof (about 5.4 million resource
  units, over the solution limit of 5 million). Two functions, one per side, keep each near
  1.3 million. `Ins` knows which side it inserted into.
- **Case order matters.** In a `match`, the first case that fits wins. A `case _` written first
  catches everything, the rotation cases after it never run, and `ensures col == B ==>
  NoRedRed(BalanceL(col, l, k, r))` fails at the catch-all. Put the two rotation patterns first.
- **`Contents` is ghost.** `Member`'s body `x in Contents(t)` is rejected before verification ("a
  call to a ghost function is allowed only in specification contexts").
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** It means the verifier found no proof with what it
  knows: look for the missing step.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| match two values at once | `match (col, l) case (B, T(R, T(R, a, x, b), y, c)) => … case _ => …` | R1 |
| what the catch-all knows | only that no earlier pattern matched | R1 |
| a fact two levels inside a matched variable | `assert P(T(R, a, x, b));` on the middle node, rebuilt from the pattern's names | R2 |
| several predicates on that node | one assert, `assert BST(n) && BlackBal(n);` | R2 |
| a rotation with a stepping stone | tuple pattern, one assert on the inner node, the rebuilt tree | W1 |
| an invariant that may fail at the root | a predicate on the subtrees only (`Infra`), plus the full one under a condition: `ensures !IsRed(t) ==> NoRedRed(Ins(t, x))` | |
| repair at the top | `match Ins(t, x) case T(_, a, y, b) => T(B, a, y, b)` | |
| an induction whose hypothesis is too weak | a stronger lemma with a root-dependent term, as in `2 * Lit(xs) <= Len(xs) + (if Lead(xs) then 1 else 0)` | R3 |
| the corollary | one call of the strong lemma where the extra term is 0 | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
