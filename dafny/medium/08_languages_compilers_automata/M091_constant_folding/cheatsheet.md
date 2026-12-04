# M091 · Constant folding: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is function or lemma **Rn** there
(R2's steps are cases of the guide function `R2_MkSub`). Toggle its step and watch the same errors
appear. Generic annotations are in [`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: functions, predicates, lemmas, `requires`/`ensures`, datatypes,
`match` on one value, recursive functions. **New here:** `match` on a pair with constant patterns,
smart constructors with their own `ensures`, proof by structural induction under
`{:induction false}`, and a postcondition that pairs a semantic fact (the value) with a syntactic
one (the shape).

**Words.** An **object language** is a language written as a Dafny datatype: here `Expr`, whose
values are expressions. **Constant folding** is the compiler pass that evaluates, at compile
time, every part of an expression that does not depend on a variable (`2 + 3` becomes `5`), and
drops the identities (`x + 0`, `x * 1`) and the annihilator (`x * 0`). A **normal form** is a
syntactic shape every output must have; `Folded` is the normal form of this pass. A **smart
constructor** is a function that builds one node (`MkAdd(x, y)` instead of `Add(x, y)`) and
simplifies it on the way when it can. **The modeling rules:** values are unbounded `int` (no
overflow), variables are strings looked up in a total environment `env: string -> int`, and
nothing in this language can fail at run time.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M091` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | on that path (a `match` case, or the body's opening brace) the context does not imply that `ensures` | the missing case in the function, or the missing recursive call in the lemma |
| Related location: this proposition could not be proved (pointing into `Folded`) | the failing `ensures` mentions `Folded`, and this is the clause of `Folded` that does not hold: the column marks it, e.g. `b != Const(0)` | the smart-constructor case that removes that pattern |
| missing case in match expression: Var(_) | a `match` has no case for that constructor | add the case (or a final `case _`) |
| Warning: this branch is redundant | the cases above already cover this one, often a more general pattern placed before a more specific one. Warnings fail the checker | put the specific patterns first |
| destructor 'n' can only be applied to datatype values constructed by 'Const' | `x.n` where `x.Const?` is not known | read the field through a pattern, `case (Const(m), Const(k)) => …` |

---

## Part 1 · `Fold`

Statement: write the body of `Fold(e)`. `FoldCorrect` (Part 2) says what it must do: keep the value
under every environment, and return an expression that is `Folded`. `Folded(e)` holds when, at
every node, no `Add` or `Mul` has two `Const` children, no `Add` has a `Const(0)` child, and no
`Mul` has a `Const(0)` or `Const(1)` child, on either side. `Fold(e) = e` fails it on
`Add(Const(2), Const(3))`. The clean way is to fold both children first and then build the node
with a smart constructor, one for `Add` and one for `Mul`.

### Choosing a case

**R1 · `match (x, y)` with constant patterns** changes the **context** of each case. The cases are
tried top to bottom and the first that fits wins. A pattern may name a field (`Lit(m)`), fix it to
a literal (`Lit(0)`) or ignore it (`_`). Inside a case the verifier knows that case's pattern
**and** that no case above it fit. So in the final `case _` of the guide it knows `y != Lit(0)`
(the case above) and that `x` and `y` are not both `Lit`s (the first case), but nothing about `x`
alone: `x` may still be a `Lit` when `y` is a `Name`. Placeholders: the guide language `T` with
`Lit(k)`, `Name(s)`, `Sub(l, r)`; operands `x y: T`.

| Experiment | Verifier |
|---|---|
| probe `assert y != Lit(0);` | ✓ known |
| probe `assert !x.Lit?;` | ✗ unknown |
| probe `assert !(x.Lit? && y.Lit?);` | ✓ known |

### The smart constructor's contract

**R2 · a smart constructor's `ensures`** changes the **goal list**: the body is proved against
each `ensures` once, case by case, and every use of the constructor then knows them. Two are
useful: the value, for every environment (`forall env :: Val(R2_MkSub(x, y), env) == Val(x, env)
- Val(y, env)`), and the shape (`Tidy(x) && Tidy(y) ==> Tidy(R2_MkSub(x, y))`, with `Tidy` the
guide's normal form). Neither is required for the proof: without them Dafny unfolds the
constructor at every use by itself (it is not recursive), and `W1_SimpOk` still verifies. What
they change is where a mistake shows. With them, a case that is missing leaves a pattern
unsimplified and the error is reported **at the constructor**, at the case that builds the bad
node (`case _ => Sub(x, y)`), with a related location in `Tidy` at the clause it breaks. Without
them, the same mistake is reported later, inside the lemma that uses the constructor. Placeholders: `R2_MkSub(x, y)`, the
guide's `Sub` smart constructor.

| Experiment | Verifier |
|---|---|
| off R2 `case (Lit(m), Lit(n)) => Lit(m - n)` | ✗ postcondition `ensures Tidy(x) && Tidy(y) ==> Tidy(R2_MkSub(x, y))` |
| off R2 `case (_, Lit(0)) => x` | ✗ postcondition `ensures Tidy(x) && Tidy(y) ==> Tidy(R2_MkSub(x, y))` |

The related location of the first row is `Tidy`'s clause `!(l.Lit? && r.Lit?)`, of the second
`r != Lit(0)`: both sit on one line of `Tidy`, and the column tells them apart. Note that
`R2_MkSub` has no case for `Lit(0)` on the **left**: `0 - x` is not `x`, so `Tidy` allows it. In
the exercise both `+` and `*` are commutative, so their identities hold on both sides and each
needs two cases.

## Part 2 · `FoldCorrect`

Statement: `Eval(Fold(e), env) == Eval(e, env) && Folded(Fold(e))` for every `e` and `env`. The
lemma carries `{:induction false}`: once `Fold` is right, Dafny's automatic induction would prove
it with an empty body, and the exercise is to write that induction yourself.

### Structural induction

**R3 · `match t` plus a call of the lemma on each child** (in a lemma marked
`{:induction false}`) changes the **context**: the call is the induction hypothesis, the lemma's
`ensures` for that child. Nothing else supplies it, because `{:induction false}` switches off the
induction Dafny would otherwise do by itself. In the case `Sub(l, r)` the verifier knows
`t == Sub(l, r)`, so a function defined by `match t` unfolds one level by itself: the first probe.
The children are structurally smaller than `t`, so the calls need no `decreases`. Placeholders:
`Neg(t)`, which negates every literal and turns `Name(s)` into `Sub(Lit(0), Name(s))`, and
`R3_NegVal(t, env)`: `Val(Neg(t), env) == -Val(t, env)`.

| Experiment | Verifier |
|---|---|
| probe `assert Neg(t) == Sub(Neg(l), Neg(r));` | ✓ known |
| probe `assert Val(Neg(l), env) == -Val(l, env);` | ✗ unknown |
| off R3 `R3_NegVal(l, env);` | ✗ postcondition `ensures Val(Neg(t), env) == -Val(t, env)` |
| off R3 `R3_NegVal(r, env);` | ✗ postcondition `ensures Val(Neg(t), env) == -Val(t, env)` |

The second probe sits before the calls: the fact about the child is not known until the call.

### Worked combination

**W1 · R1 + R2 + R3:** a tidier for the guide language. `Simp` rebuilds every `Sub` node with
`R2_MkSub` after tidying both children, and `W1_SimpOk` proves both halves at once: the value is
kept and the result is `Tidy`. The two calls give both halves for each child, `Simp(Sub(l, r))`
unfolds to `R2_MkSub(Simp(l), Simp(r))` by itself, and R2's `ensures` finish. The two halves do
not depend on each other; with both in one `ensures`, one call per child supplies both.

| Experiment | Verifier |
|---|---|
| off W1 `W1_SimpOk(l, env);` | ✗ postcondition `ensures Val(Simp(t), env) == Val(t, env) && Tidy(Simp(t))` |
| off W1 `W1_SimpOk(r, env);` | ✗ postcondition `ensures Val(Simp(t), env) == Val(t, env) && Tidy(Simp(t))` |
| probe `assert Tidy(Simp(l)) && Tidy(Simp(r));` | ✓ known |

Without either call the verifier reports several errors at `case Sub(l, r) =>`, on the value half
and on clauses of `Tidy`. The exercise is W1 twice over: two smart
constructors, and two binary cases in the lemma, each with both calls.

## Traps

- **`{:induction false}` on `FoldCorrect`.** Without it, Dafny's automatic induction proves the
  lemma with an empty body once `Fold` is right. With it, an empty body gives five postcondition
  errors at the opening brace; each binary case needs its two calls (R3). The attribute covers
  only the lemma it is on: a helper lemma with the same `ensures` and no attribute is proved by
  automatic induction again, and calling it skips the exercise. Write the induction in
  `FoldCorrect` itself.
- **Most specific pattern first.** Cases are tried top to bottom (R1). Put both-`Const` first: in
  `MkAdd` a `(Const(0), _)` case placed first still works (it returns the other operand, which
  is a `Const` when both are), but a general pattern before a specific one makes the specific one
  dead, which Dafny reports as "this branch is redundant", an error under the checker.
- **Identities on both sides.** `Folded` forbids `Const(0)` on either side of an `Add` and
  `Const(0)` or `Const(1)` on either side of a `Mul`. A smart constructor that checks only `y`
  fails its shape `ensures` at its last case, with the related location at `a != Const(0)` (or
  `a != Const(1)`).
- **Fold the children first.** `Add(a, b) => MkAdd(a, b)` simplifies only the top node; the
  children may still contain `Add(Const(2), Const(3))`. The error appears in `FoldCorrect`, at its
  `Add` case.
- **`x * 0` becomes `0` only because nothing can fail.** Dropping an operand is sound here because
  evaluating it always succeeds. Once the language has run-time errors (division by zero, say),
  `Mul(Div(Const(1), Const(0)), Const(0))` errs while `Const(0)` does not, so the rewrite no longer
  keeps the value and `FoldCorrect`'s equation would be false. What remains provable is
  refinement: every defined result is kept, and an error may become a result. M095 (peephole
  optimization refines undefined behaviour) proves exactly that.
- **Fields through patterns, not destructors.** `x.n` needs `x.Const?` to be known; a pattern
  `Const(m)` binds the field with no extra goal.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| choose a case from two operands | `match (x, y) case (Const(m), Const(k)) => … case (_, Const(0)) => x case _ => …` | R1 |
| what a case knows | its own pattern, and that no case above it fit | R1 |
| a smart constructor's value contract | `ensures forall env :: Eval(MkAdd(x, y), env) == Eval(x, env) + Eval(y, env)` | R2 |
| a smart constructor's shape contract | `ensures Folded(x) && Folded(y) ==> Folded(MkAdd(x, y))` | R2 |
| find which normal-form clause fails | the "this proposition could not be proved" related location in `Folded` | R2 |
| structural induction with auto-induction off | `match e case Add(a, b) => L(a, env); L(b, env); …` | R3 |
| unfold `F(e)` in a case | nothing: in `case Add(a, b)` it unfolds one level by itself | R3 |
| prove value and shape together | one `ensures A && B`; one call per child gives both | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
