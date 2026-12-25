# M093 · Type checker: sound and complete, well-typed never errs: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is function or ghost method **Rn**
there (R1's probes are in the ghost method `R1_Probes`). Toggle its step and watch the same errors
appear. The guide's proofs are `ghost method`s, not lemmas: this problem bans the word `lemma`
outside its spec regions (see Traps), and the ban covers the guide. A ghost method states and
proves its contract exactly as a lemma under `{:induction false}` does; Dafny never applies
automatic induction to it.
Generic annotations are in [`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: functions, predicates, lemmas, `requires`/`ensures`, datatypes,
`match`, and M091's proof by structural induction under `{:induction false}` (`match e`, one
lemma call per child). **New here:** an `Option`-valued checker and comparing two `Option`s, a
lemma whose ensures is an `exists` (supplying the witness), a lemma whose requires contains an
`exists` (naming the witness with `:|`), and the three theorems that relate a type checker, the
typing rules and the evaluator.

**Words.** An **object language** is a language written as a Dafny datatype: here `Expr`. Its
**type system** is a set of rules saying which expressions have which type, written here as the
ghost predicate `HasTy(e, t)`: it says what is well typed, not how to find out. A **type checker**
is a function that decides it, `Check(e)`, returning `Some(t)` or `None`. The checker is
**sound** when every answer `Some(t)` is right (`HasTy(e, t)`), and **complete** when it finds
every type the rules give. Soundness alone allows a checker that answers `None` to everything.
**Type safety** says that a well-typed expression never reaches a run-time type error: here,
`Eval(e) != VErr`, and the value has the expression's type. A **witness** of `exists s :: P(s)`
is a particular `s` with `P(s)`. **The modeling rules:** values are unbounded `int` and `bool`
(no overflow); a run-time error is the explicit value `VErr`, and `Eval` returns it whenever an
operation meets the wrong kind of value; `Eval` is structural, so every expression evaluates in
finitely many steps and no fuel is needed.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M093` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | on that path (a `match` case, or the body's opening brace) the context does not imply that `ensures` | the missing lemma call in that case |
| Related location: this proposition could not be proved (pointing into `HasTy` or `ValHasTy`) | the failing goal mentions that predicate, and this is the clause that does not hold; the column marks it (Dafny points at the `(` of a call, or at `exists`) | the call on the child that clause is about |
| a precondition for this call could not be proved (+ related location: the lemma's `requires`) | a lemma call on a child at a type (or value) the context does not support | call it at the type the rule gives (`TInt` for `Add`'s children, `t` for `If`'s branches), or at the name `:\|` gave |
| cannot establish the existence of LHS values that satisfy the such-that predicate | a `var s :\| P(s);` where `exists s :: P(s)` is not known | `:\|` needs the `exists` in the context: here from the `requires`, unfolded in the case |
| destructor 'value' can only be applied to datatype values constructed by 'Some' | `o.value` where `o.Some?` is not known | guard it (`Check(a).Some? && …`), or check the function's guard |
| shared destructors must have the same type, but 'n' has type 'int' in constructor 'N' and type 'bool' in constructor 'B' | two constructors of one datatype use the same field name with different types (a resolution error) | rename one field: that is why `B`'s field is `bv` |
| assertion might not hold | the asserted fact is not known at that point | the step that supplies it |
| in a lemma, calls are allowed only to lemmas (a resolution error) | a lemma calls a method, here a `ghost method` helper | write the induction in the spec lemma itself |
| `./check`: `line N: banned for this problem: lemma` | a `lemma` declared outside the spec regions (the checker's message, not Dafny's) | delete the helper lemma and put its proof in the spec lemma |

---

## Part 1 · `Check`

Statement: write the body of `Check(e)`. `CheckSound` and `CheckComplete` (Parts 2 and 3) say what
it must do: return `Some(t)` exactly when `HasTy(e, t)`. One case per constructor. `N` and `B` have
their type; `Add` needs both children to check as `Some(TInt)`; `Eq` needs the two children to
have the same type, whatever it is; `If` needs a `TBool` condition and two branches of the same
type, which is the result.

### Comparing two results

**R1 · `x == y` on two `Option`s** changes the **context** only by what it says: the two are
equal, which includes both being `None`. So "both results are known and agree" needs `x.Some?` as
well. In the exercise, `Eq`'s case with only `Check(a) == Check(b)` answers `Some(TBool)` for two
ill-typed children. `If`'s case needs no such guard: when both branches give `None`, the result
it returns is that `None`. Placeholders: `R1_Agree(x, y)`, "both known and equal", with an
`ensures` that agreement means a known result.

| Experiment | Verifier |
|---|---|
| off R1 `&& x.Some?` | ✗ postcondition `ensures R1_Agree(x, y) ==> x.Some?` |
| probe `assert R1_Agree(Some(2), Some(2));` | ✓ known |
| probe `assert !R1_Agree(None, None);` | ✓ known |
| probe `assert R1_Agree(None, None);` | ✗ unknown |

In the exercise the missing guard does not fail at `Check` (it has no `ensures`); it fails in
`CheckSound`'s `Eq` case, at `Check(a).value`, with the destructor message.

## Part 2 · `CheckSound`

Statement: `requires Check(e) == Some(t)  ensures HasTy(e, t)`. The lemma carries
`{:induction false}`: Dafny's automatic induction would prove it with an empty body. In each case
the `requires` unfolds by itself (`Check` is defined by `match e`), so the children's results are
known, and a call on each child at its type gives `HasTy` for it. The `Eq` case is the one with
an `exists` in the goal.

### An `exists` goal and its witness

**R2 · a goal `exists x :: P(x)`** changes the **goal**: the verifier must find a witness, and it
tries only terms already in the proof. A recursive call on a child at the value you mean puts the
term in. In the guide, `R2_ValueEvals(l, env)` gives `Evals(l, env, Value(l, env))`, so `Value(l, env)` is
the witness `x` of the `Sub` rule. In the exercise, `CheckSound(a, s)` with `s := Check(a).value`
gives `HasTy(a, s)`, the witness of `Eq`'s rule. Placeholders: the guide language `T` (`Lit(k)`,
`Name(s)`, `Sub(l, r)`), `Value(t, env)` its value as a function, and `Evals(t, env, v)` the same
meaning as rules, whose `Sub` rule is `exists x, y :: Evals(l, env, x) && Evals(r, env, y) &&
v == x - y`.

| Experiment | Verifier |
|---|---|
| probe `assert Evals(l, env, Value(l, env));` | ✗ unknown |
| off R2 `R2_ValueEvals(l, env);` | ✗ postcondition `ensures Evals(t, env, Value(t, env))` |
| off R2 `R2_ValueEvals(r, env);` | ✗ postcondition `ensures Evals(t, env, Value(t, env))` |

The probe sits before the calls. Each failing row also points at the `case Sub(l, r) =>` line
and, as related location, at the `exists` of `Evals`' `Sub` rule.

## Part 3 · `CheckComplete`

Statement: `requires HasTy(e, t)  ensures Check(e) == Some(t)`, with `{:induction false}`. Now the
facts come from `HasTy`: in each case the `requires` unfolds to the rule for that constructor. For
`Add` and `If` the rule names the children's types, and the calls use them. For `Eq` it says only
"there is some common type `s`", so you must name it first.

### Naming the witness of a known `exists`

**R3 · `var x, y :| P(x, y);`** changes the **context**: it needs `exists x, y :: P(x, y)` to be
known (here the `requires`, unfolded in the case), and then gives names: `P(x, y)` is known about
the new `x` and `y`, and nothing else. The induction calls use those names. A call at a value you
chose yourself fails its `requires`: nothing says the child has that value (or, in the exercise,
that type). Placeholders: `R3_EvalsValue(t, env, v)`: `Evals(t, env, v)` implies `v == Value(t, env)`.

| Experiment | Verifier |
|---|---|
| probe `assert exists x, y :: Evals(l, env, x) && Evals(r, env, y) && v == x - y;` | ✓ known |
| probe `R3_EvalsValue(l, env, Value(l, env));` | ✗ unknown |
| off R3 `R3_EvalsValue(l, env, x);` | ✗ postcondition `ensures v == Value(t, env)` |
| off R3 `R3_EvalsValue(r, env, y);` | ✗ postcondition `ensures v == Value(t, env)` |

The second probe fails with "a precondition for this call could not be proved", related location
`requires Evals(t, env, v)`. In the exercise the same mistake, `CheckComplete(a, TInt)` in `Eq`'s
case, gives five such errors: the common type may be `TBool`.

## Part 4 · `WellTypedNeverErrs`

Statement: `requires HasTy(e, t)  ensures Eval(e) != VErr && ValHasTy(Eval(e), t)`, with
`{:induction false}`. The proof has CheckComplete's shape, case by case (R3 in `Eq`). After the
calls, the verifier knows each child's value has the child's type, so it is a `VInt` or a `VBool`,
and `Eval`'s inner `match` takes its non-error case with no further step. `If` needs three calls:
`Eval` runs one branch only, but the proof does not know which, and the call on `c` is what rules
out `VErr` for the condition. No entry is new here: the `Eq` case is R3, as in `CheckComplete`,
and the goal has no `exists`, so R2 is not needed.

## Worked combinations

**W1 · R3 + R2:** one proof that uses an `exists` (its `requires`) and proves one (its `ensures`).
`Neg(t)` negates the value: `Lit(k)` becomes `Lit(-k)`, `Name(s)` becomes `Sub(Lit(0), Name(s))`,
and `Sub(l, r)` becomes `Sub(Neg(l), Neg(r))`. `W1_NegEvals(t, env, v)`: `Evals(t, env, v)`
implies `Evals(Neg(t), env, -v)`. In the `Sub` case R3's `:|` names the children's values `x` and
`y`; the calls give `Evals(Neg(l), env, -x)` and `Evals(Neg(r), env, -y)`, so `-x` and `-y` are
the witnesses of the goal (R2). In the `Name` case the goal is `Sub`'s rule for
`Sub(Lit(0), Name(s))` at `-v`, with witnesses `0` and `v`. The term for `v` is in the proof
already (the `requires`), but nothing mentions `Lit(0)` evaluating to `0`: an `assert` supplies
it, R2 with an assert in place of a call.

| Experiment | Verifier |
|---|---|
| off W1 `assert Evals(Lit(0), env, 0);` | ✗ postcondition `ensures Evals(Neg(t), env, -v)` |
| off W1 `W1_NegEvals(l, env, x);` | ✗ postcondition `ensures Evals(Neg(t), env, -v)` |
| off W1 `W1_NegEvals(r, env, y);` | ✗ postcondition `ensures Evals(Neg(t), env, -v)` |
| probe `assert Evals(Neg(l), env, -x) && Evals(Neg(r), env, -y);` | ✓ known |

The exercise splits the two directions: `CheckSound` is R2 in its `Eq` case, `CheckComplete` and
`WellTypedNeverErrs` are R3 in theirs. Its language has five constructors, one of them ternary,
and its lemmas take a type argument that changes from child to child (`TInt`, `TBool`, `t`, `s`).

## Traps

- **`{:induction false}` on all three lemmas.** Without it, Dafny's automatic induction proves
  each lemma with an empty body (once `Check` is right, for the first two). With it, and with
  `Check` written, an empty body gives five errors in `CheckSound`, one in `CheckComplete` and
  three in `WellTypedNeverErrs`, all at the opening brace. The attribute covers only the lemma it
  is on: a helper lemma without it, with the same contract and an empty body, is proved by
  automatic induction again, and one call to it would close each spec lemma. That is why the
  header has `BANNED: lemma`: `./check` reports `banned for this problem: lemma` at every `lemma`
  outside the spec regions. A `ghost method` helper is no way round it: Dafny rejects the call
  with "in a lemma, calls are allowed only to lemmas". Write the induction in the spec lemmas
  themselves; helper functions are allowed.
- **`None == None`.** `Check(a) == Check(b)` also holds when both children are ill-typed. `Eq`
  needs `Check(a).Some? && Check(a) == Check(b)` (R1). Without the guard, the error shows up in
  `CheckSound`, at `Check(a).value`.
- **Which way the `exists` goes.** Proving `HasTy` (CheckSound) you supply the witness, by calling
  the lemma at it (R2). Starting from `HasTy` (CheckComplete, WellTypedNeverErrs) you name it with
  `:|` (R3). Calling at a type you picked, `CheckComplete(a, TInt)`, fails its `requires`.
- **Why two lemmas, not one `Check(e) == Some(t) <==> HasTy(e, t)`.** In a lemma with that
  `ensures` and no `requires`, the `Eq` case has to write `if HasTy(e, t) { var s :| HasTy(a, s)
  && HasTy(b, s); … }`, and Dafny rejects the `:|`: "cannot establish the existence of LHS values
  that satisfy the such-that predicate". A fact that comes from an `if` condition (or from the
  left of `==>` in an `ensures`) unfolds `HasTy` one level, but its inner `HasTy` calls do not
  connect with the ones you write, so the `exists` inside is unusable. From a `requires` it works,
  which is why the spec has `CheckSound` and `CheckComplete`. Inside such an `if`, restating the
  condition with `assert HasTy(e, t);` before the `:|` also makes it work.
- **`If` needs three calls.** `Eval` runs only the branch it takes, but the proof does not know
  which: call on `c` at `TBool` and on both branches at `t`. Without the call on `thn`,
  `WellTypedNeverErrs` reports three errors at `case If(c, thn, els) =>`.
- **With errors, dropping an operand is no longer free.** M091 folded `x * 0` to `0` only because
  nothing could fail. Here `Eval(Add(B(true), N(0)))` is `VErr` while `Eval(B(true))` is
  `VBool(true)`, so rewriting `Add(e, N(0))` to `e` changes the result of an ill-typed `e`. Type
  safety is what makes such rewrites sound on well-typed input; M095 (peephole optimization
  refines undefined behaviour) proves the refinement form: every defined result is kept.
- **Field names are per datatype, shared across its constructors.** `Add(a, b)` and `Eq(a, b)`
  share `a` and `b` (both `Expr`), which is allowed. `B(n: bool)` next to `N(n: int)` is a
  resolution error, hence `B(bv: bool)`. Read fields through patterns (`case Eq(a, b) =>`).
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| both results known and equal | `Check(a).Some? && Check(a) == Check(b)` | R1 |
| read the type inside a known `Some` | `Check(a).value` (needs `Check(a).Some?`) | R1 |
| prove `exists s :: P(s)` | put a term `P(w)` in the proof: a lemma call at `w`, or `assert P(w);` | R2, W1 |
| the witness for `Eq` in `CheckSound` | `var s := Check(a).value; CheckSound(a, s); CheckSound(b, s);` | R2 |
| use a known `exists s :: P(s)` | `var s :\| P(s);`, then calls at `s` | R3 |
| induction call under a `requires` | call on the child at the type the rule names (`TInt`, `TBool`, `t`, `s`) | R3 |
| structural induction with auto-induction off | `match e case Add(a, b) => L(a, TInt); L(b, TInt); …` | M091 |
| `If` in any of the three lemmas | `L(c, TBool); L(thn, t); L(els, t);` | Part 4 |
| an `exists` both used and proved | `:\|` on the `requires`, calls at the names, `assert` for a missing term | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
