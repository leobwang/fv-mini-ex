# M031 · Generic list append: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: functions, lemmas, `requires`/`ensures`, datatypes with constructors,
`match`. **New here:** a generic datatype (`List<T>`), a function with two type parameters and a
function parameter (`f: T -> U`), a function's `ensures` checked against its body, and structural
induction: a lemma that matches on a datatype and calls itself on the smaller part, under
`{:induction false}`.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M031` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | in a function: the body's value in this case does not match that `ensures`; in a lemma: what is known at the end of this case does not imply it | in a function, fix that case of the body; in a lemma, the recursive call that supplies the induction hypothesis (R2) |
| missing case in match expression / missing case in match statement: `Cons(_, _)` | a `match` has no case for that constructor | add the case (an empty one, `case Nil =>`, is fine in a lemma) |
| incorrect argument type … (expected `List<T>`, found `List<U>`) and Function body type mismatch | a value of the input element type is used where the output element type is needed; the error points at the tail `Map(f, t)`, but the cause is `h` | write `f(h)`, of type `U`; leave the recursive call as it is |
| cannot prove termination; try supplying a decreases clause | a recursive call is not on a smaller argument | call on the tail `t` (or a subtree), not on the whole value |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `Map`

Statement: write the body of `Map(f, l)`, which applies `f` to every element of the list `l`. Its
two frozen `ensures` say what each case must give.

**R1 · `function F<T, U>(f: T -> U, t: Tree<T>): Tree<U> ensures … { match t … }`** changes the
**goal list**. `F` has two type parameters and a function parameter `f`; `f(v)` applies `f` to `v`
and has type `U`. The body is checked against each `ensures`, and in that check the `ensures`
already holds for the recursive calls (smaller arguments), so a function's `ensures` is proved by
induction for free. Callers then know the `ensures`. Without the line, a caller cannot get
`Size(F(f, t)) == Size(t)` for an arbitrary `t`, since that needs induction. Type arguments are
inferred at each call (here `T = U = int`), and a lambda `x => x + 1` can be passed for `f`.
Placeholders: the guide's `Tree<T> = Leaf | Node(left, val, right)`; `Size(t)` = the number of
nodes of `t`; `Mirror(t)` = `t` with left and right swapped at every node (used from R2 on); the
function `R1_TMap`, the caller `R1_use`.

| Experiment | Verifier |
|---|---|
| off R1 `ensures Size(R1_TMap(f, t)) == Size(t)` | ✗ postcondition `ensures Size(R1_TMap(x => x + 1, t)) == Size(t)` |
| probe `assert R1_TMap(x => x + 1, Node(Leaf, 1, Leaf)) == Node(Leaf, 2, Leaf);` | ✓ known |
| probe `assert R1_TMap(x => x + 1, t).Node? == t.Node?;` | ✓ known |

The probes show that the verifier unfolds the function on a concrete tree, applying the lambda,
and one level on an arbitrary `t`, by itself. The exercise's `Map` has the same shape on lists:
one `match` case per constructor, `f` applied to the stored value, the recursive call on the rest.

## Part 2 · `AppendAssoc`

Statement: prove `Append(Append(a, b), c) == Append(a, Append(b, c))` for all lists, with
automatic induction off.

**R2 · a lemma that matches on `t` and calls itself on the smaller parts** changes the **context**.
In the case `Node(l, v, r)` the verifier knows `t == Node(l, v, r)`, and the call `R2_size(l);` puts
the lemma's `ensures` at `l` into the context: the induction hypothesis. The verifier checks that
`l` is smaller than `t`, so the recursion is a proof by structural induction. `{:induction false}`
turns off Dafny's automatic induction, which would otherwise supply these calls by itself. A case
that needs no help stays empty (`case Leaf =>`). Placeholders: `Mirror`, `Size` (defined at R1), the
lemma `R2_size`.

| Experiment | Verifier |
|---|---|
| probe `assert Mirror(t) == Node(Mirror(r), v, Mirror(l));` | ✓ known |
| probe `assert Size(Mirror(l)) == Size(l);` | ✗ unknown |
| off R2 `R2_size(l);` | ✗ postcondition `ensures Size(Mirror(t)) == Size(t)` |
| off R2 `R2_size(r);` | ✗ postcondition `ensures Size(Mirror(t)) == Size(t)` |

The first probe is one unfolding, which the verifier does by itself. The second is the induction
hypothesis, which it does not have until the call. A tree has two subtrees, so both calls are
needed; a list has one tail, so the exercise's lemmas need one call each.

**W1 · R2 on a function of two arguments:** `Graft(t, s)` hangs `s` at the leftmost leaf of `t`
and recurses on `t` only. So the lemma about it matches on `t`, and `s` rides along unchanged in
the recursive call. The exercise's `Append` recurses on `a` the same way.

| Experiment | Verifier |
|---|---|
| probe `assert Graft(t, s) == Node(Graft(l, s), v, r);` | ✓ known |
| off W1 `W1_graft(l, s);` | ✗ postcondition `ensures Size(Graft(t, s)) == Size(t) + Size(s)` |

## Part 3 · `MapAppend`

Statement: prove `Map(f, Append(a, b)) == Append(Map(f, a), Map(f, b))`. `Append` recurses on `a`,
and `Map` follows the list it is given, so the induction is on `a` again.

**W2 · R1 + R2:** mapping commutes with mirroring, `R1_TMap(f, Mirror(t)) == Mirror(R1_TMap(f, t))`.
Induction on the tree (R2); the function argument `f` rides along in each recursive call, like `s`
in W1, and both subtrees need their hypothesis.

| Experiment | Verifier |
|---|---|
| off W2 `W2_map_mirror(f, l);` | ✗ postcondition `ensures R1_TMap(f, Mirror(t)) == Mirror(R1_TMap(f, t))` |
| off W2 `W2_map_mirror(f, r);` | ✗ postcondition `ensures R1_TMap(f, Mirror(t)) == Mirror(R1_TMap(f, t))` |

## Traps

- **`{:induction false}` on the spec lemmas.** Without it, Dafny's automatic induction proves both
  lemmas with empty bodies; with it, the recursive call is yours to write. A lemma body without
  that call gives "a postcondition could not be proved on this return path" at the `Cons` case,
  even though the statement is true.
- **Induct on the argument the function matches on.** `Append` matches on `a`, so both lemmas
  match on `a`; `b`, `c` and `f` are passed along unchanged. A recursive call on the whole `a`
  instead of its tail gives "cannot prove termination; try supplying a decreases clause".
- **Every `match` here needs both constructors.** A lemma's `Nil` case may be empty, but it must be
  there, because nothing rules out an empty list: leaving a case out gives "missing case in match
  statement: Cons(_, _)" (or "match expression" in a function).
- **`Map`'s two `ensures` mention `Map` itself.** They are checked against your body, one case
  each; a body that drops the recursive call fails the second one.
- **`T` and `U` are different types.** Putting the head `h` (type `T`) into the result list
  (`List<U>`) is a type error; `f(h)` has type `U`.
- **Type arguments are inferred** at calls: you need not write `AppendAssoc<T>(t, b, c)`;
  `AppendAssoc(t, b, c)` is enough.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a function with a function parameter | `function F<T, U>(f: T -> U, l: List<T>): List<U>` | R1 |
| apply the function parameter | `f(h)`, of type `U` | R1 |
| a function on a datatype | `match l case Nil => … case Cons(h, t) => …` | R1 |
| a fact about a recursive function, for callers | an `ensures` on the function, proved with the recursive calls' `ensures` | R1 |
| pass a lambda for `f` | `F(x => x + 1, t)` | R1 |
| structural induction in a lemma | `match a case Nil => case Cons(_, t) => L(t, …);` | R2 |
| choose the induction argument | the one the function in the statement matches on | W1 |
| other arguments in the induction | pass them along unchanged: `L(f, t, b);` | W1, W2 |
| turn off automatic induction | `lemma {:induction false} L(…)` | R2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
