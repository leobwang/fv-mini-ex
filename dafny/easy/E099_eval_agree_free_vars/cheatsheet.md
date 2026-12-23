# E099 · Evaluation depends only on free variables: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: a `datatype` with several constructors, functions defined by `match`,
lemmas with `requires`/`ensures`, a lemma call putting the lemma's `ensures` into the context, and
sets: `{}`, `{k}`, `A + B` (union), `x in A`, `A <= B` (subset).
**New here:** structural induction over a datatype with two recursive parts (two calls per case),
a lemma whose `requires` mentions the argument, so that each recursive call has a precondition to
prove at the part, and when the verifier sees that precondition by itself.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny E099` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | in the `case` the error points to, what the verifier knows does not give the `ensures`; in an induction this is usually a missing induction hypothesis | a call of the lemma on each part (R1) |
| a precondition for this call could not be proved (+ related location: the `requires`) | the lemma's `requires`, at the call's arguments, is not known at the call | the fact that links the part to the whole (R2's step) |
| cannot prove termination; try supplying a decreases clause | a recursive lemma call is on something not known to be smaller, e.g. on the argument itself | call the lemma on a part bound by the `case` (`a`, not `e`) |
| missing case in match statement | a `match` has no `case` for a constructor that the value may have there | add the case, with an empty body if nothing is needed there |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `EvalAgree`

Statement. The exercise's object language is straight-line arithmetic over four variables,
`Var = X | Y | Z | W`. An expression `AExp` is a constant `N(n)`, a variable `V(v)`, `Plus(a, b)`
or `Times(a, b)`. A `State` is a record `State(x, y, z, w)` with one unbounded `int` per variable
(no overflow); `Get(s, v)` reads variable `v`. `Eval(e, s)` is the value of `e` in `s`, and
`FV(e)`, the **free variables** of `e`, is the set of variables that occur in `e`. The theorem says
that `Eval` looks only at the variables in `FV(e)`: change any other variable and the value stays
the same. Later problems in this topic (liveness, dead-code elimination, register allocation) use
the same definitions and call this lemma.

Formally: if `s1` and `s2` agree on every variable in `FV(e)`
(`forall v :: v in FV(e) ==> Get(s1, v) == Get(s2, v)`), then `Eval(e, s1) == Eval(e, s2)`. The
lemma carries `{:induction false}`, so Dafny does not try an induction of its own.

The guide's placeholders: `datatype Tree = Leaf | Node(left: Tree, key: int, right: Tree)`, a
binary tree of `int` keys; `Keys(t)` is the set of keys of `t`, `Total(t)` their sum, and
`MapSum(t, f)` the sum of `f(k)` over the keys `k` of `t`, for a function `f: int -> int`. All
three recurse on both subtrees, as `Eval` and `FV` recurse on both operands.

### Induction with two parts

**R1 · `match t` in a lemma, and one call per part.** `match t` changes the **goal list**: the
lemma's goal is proved once per constructor, and in `case Node(l, k, r) =>` the **context** knows
`t == Node(l, k, r)`, so functions defined by `match t` unfold one level:
`MapSum(t, f) == MapSum(l, f) + f(k) + MapSum(r, f)`. A call of the lemma on a part changes the
**context**: its `ensures` at that part becomes known (an induction hypothesis). A constructor with
two parts needs two calls; a base case that holds by unfolding is left empty. A call on `t` itself
is rejected: it would not terminate. In the entry's lemma `MapSum(t, f) >= 0` for an `f` that is
never negative, the `requires` does not mention `t`, so at each call it is the same fact again and
needs nothing.

| Experiment | Verifier |
|---|---|
| probe `assert MapSum(l, f) >= 0;` | ✗ unknown |
| off R1 `R1_nonneg(l, f);` | ✗ postcondition `ensures MapSum(t, f) >= 0` |
| off R1 `R1_nonneg(r, f);` | ✗ postcondition `ensures MapSum(t, f) >= 0` |
| probe `R1_nonneg(t, f);` | ✗ termination `R1_nonneg(t, f);` |

The first probe is the induction hypothesis for `l` before the call: unknown, so only the call
supplies it. Each part needs its own call.

### The precondition at a recursive call

**R2 · a call `L(x);` of a lemma with `requires P`** changes the **goal list**: `P` at `x` becomes
a goal at the call. When `P` talks about the argument, the goal at a part is a new fact. In the
entry's lemma (`requires forall k :: k in Keys(t) ==> k > 0`, `ensures Total(t) >= 0`), the call on
`l` must prove that every key of `l` is positive. That follows because every key of `l` is a key of
`t`, but the verifier sees it only after `Keys(t)` has unfolded to `Keys(l) + {k} + Keys(r)`, and
it unfolds `Keys(t)` only when that term turns up outside a quantifier. Here `Keys(t)` occurs only
inside the `requires`'s `forall`, and the goals (`x > 0` for a key `x` of `l`, and `k > 0` for the
Node's own key) do not mention it. The step mentions it, by asserting the unfolded equation. After
it, every key of `l`, of `r`, and `k` itself is known to be a key of `t`, so one step serves both
calls and the key. Placeholders: `t: Tree`, `case Node(l, k, r)`.

| Experiment | Verifier |
|---|---|
| probe `assert forall x :: x in Keys(l) ==> x > 0;` | ✗ unknown |
| probe `assert k > 0;` | ✗ unknown |
| off R2 `assert Keys(t) == Keys(l) + {k} + Keys(r);` | ✗ postcondition `ensures Total(t) >= 0` · ✗ precondition `requires forall k :: k in Keys(t) ==> k > 0` · ✗ precondition `requires forall k :: k in Keys(t) ==> k > 0` |
| probe `assert forall x :: x in Keys(r) ==> x > 0;` | ✓ known |

Without the step there are three errors: the two calls' preconditions and the postcondition (it
needs `k > 0` for the Node's own key). The last probe sits after the step: the fact for `r` is now
known with no step of its own.

### Worked combinations

**W1 · R1 + R2:** if `f` and `g` agree on every key of `t`
(`requires forall k :: k in Keys(t) ==> f(k) == g(k)`), then `MapSum(t, f) == MapSum(t, g)`. The
two subtrees need two calls (R1), and at each call the hypothesis must hold for the part's keys
(R2). This time no step is needed for that: the goal `f(x) == g(x)` mentions `f(x)`, which the
hypothesis is about, so the verifier uses the hypothesis at `x` by itself, and that brings
`Keys(t)` out of the quantifier, where it unfolds. The Node's own key needs no call either.

| Experiment | Verifier |
|---|---|
| probe `assert f(k) == g(k);` | ✓ known |
| probe `assert forall x :: x in Keys(l) ==> f(x) == g(x);` | ✓ known |
| off W1 `W1_agree(l, f, g);` | ✗ postcondition `ensures MapSum(t, f) == MapSum(t, g)` |
| off W1 `W1_agree(r, f, g);` | ✗ postcondition `ensures MapSum(t, f) == MapSum(t, g)` |
| probe `lemma W1_auto(t: Tree, f: int -> int, g: int -> int) requires forall k :: k in Keys(t) ==> f(k) == g(k) ensures MapSum(t, f) == MapSum(t, g) { }` | ✓ known |

The last probe is the same lemma without `{:induction false}` and with an empty body: Dafny proves
it by an induction of its own. The exercise is W1 on expressions: two states for two functions,
`FV(e)` for `Keys(t)`, `Get(s1, v) == Get(s2, v)` for `f(k) == g(k)`, and two binary
constructors (`Plus`, `Times`) instead of one. Like W1, its recursive calls need no R2 step, because
the facts to prove mention `Get(s1, v)`.

## Traps

- **`{:induction false}` is part of the frozen spec.** Without it Dafny proves `EvalAgree` with an
  empty body by an induction of its own (as `W1_auto` shows on trees), so the exercise would teach
  nothing. With it, the stub's empty body fails with "a postcondition could not be proved on this
  return path", and the recursive calls are needed.
- **Two operands, two calls, in both binary cases.** `Plus` and `Times` each need a call on `a`
  and on `b`. Forgetting one gives the postcondition error at that `case`.
- **Call on the operands, not on `e`.** `EvalAgree(e, s1, s2)` inside a case gives "cannot prove
  termination; try supplying a decreases clause". Use the names the `case` binds.
- **Keep the same states.** The induction is on `e` only; `s1` and `s2` are passed unchanged.
- **A `requires` that mentions the argument is re-proved at every recursive call.** Here it holds
  by itself; when a call reports "a precondition for this call could not be proved", mention the
  unfolded whole (`assert FV(e) == FV(a) + FV(b);`), as R2 does for `Keys(t)`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| one case per constructor in a lemma | `match e` then `case N(_) =>`, `case Plus(a, b) =>`, … | R1 |
| the induction hypotheses for two parts | two calls: `L(a, …); L(b, …);` | R1 |
| a base case that holds by unfolding | an empty `case` | R1 |
| a recursive call whose `requires` is about the part | nothing, if the verifier sees it; else assert the unfolded whole, `assert Keys(t) == Keys(l) + {k} + Keys(r);` | R2 |
| "two functions agree on a set, so the results agree" | induction with the same two functions in every call | W1 |
| a lemma whose recursive calls must be written | `lemma {:induction false} L(...)` (frozen in the exercise) | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
