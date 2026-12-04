# H057 · Verification-condition generator: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: functions, lemmas, `requires`/`ensures`, datatypes and `match`,
structural induction with `{:induction false}` (M091), and the fuel-interpreter induction of
M096: the IMP prelude, `.value` of a sub-run, `decreases fuel, c`, and splitting on the test.
**New here:** functions that return a condition (a lambda `State -> bool`) and applying them,
naming the state an assignment builds, an induction whose recursive calls take different
postconditions, ghost predicates that quantify over states (using them and proving them with a
`forall` statement), and choosing a loop invariant.

An **assertion** (`Assn`) is a condition on states, a function `State -> bool`; `Post(x0, y0)`
and `MulInv(x0, y0)` are assertions built by functions, so `Post(x0, y0)(s)` asks whether state
`s` meets it. A **predicate transformer** maps a command and an assertion to an assertion. The
**precondition** `Wp(c, Q)` (named after the weakest precondition, which it is for loop-free
code) is the condition on the start state under which `c`, if it finishes, finishes in a state
meeting `Q`, provided the loop invariants are right; at a loop it is the annotated invariant,
which is enough but need not be weakest. It is computed
backwards: an assignment `x := e` turns `Q` into "Q at the state with x set to the value of e",
a sequence passes the second part's precondition to the first, and a loop contributes its
annotated invariant `inv`. The **verification condition** `VC(c, Q)` is what makes "provided the
invariants are right" true: for every loop and every state, `inv` with a true test gives
`Wp(body, inv)` (one pass keeps `inv`), and `inv` with a false test gives the loop's
postcondition. **Soundness** of the generator: `VC(c, Q)` and `Wp(c, Q)` at the start give `Q` at
the end of every finished run. It is **partial correctness**: it says nothing about runs that
run out of fuel. **The modeling rules:** values are unbounded `int`, the four variables `X Y R I`
live in a record `State` read by `Get` and written by `Upd`, the only failure is running out of
fuel (`None` of an `Option` declared in the file), and theorems speak only about runs that
finish.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny H057` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | on that path (a `match` case, an `if` branch, or the opening brace) the context does not give the `ensures` | the missing recursive call on that path; in a Wp lemma, the R4 naming step |
| a precondition for this call could not be proved (+ related location: one conjunct of the `requires`) | a recursive call whose hypothesis is not known. The column says which conjunct: `VC(c, Q)` (the call's assertion is the wrong one), `Wp(c, Q)(s)` (nothing established it at that state), `Exec(…) == Some(s2)` (the run did not go that way) | the right assertion for the call (R2), or the call that establishes the next one's `Wp` first |
| … + related location: this proposition could not be proved, `VC(c2, Q)` in VC's `Seq` case | the failing part of `VC` lies under a `Seq`. Dafny names only the first level of a ghost predicate, so it does not say which loop clause failed | find the clause with a `forall` statement and an `assert` per clause, as in W2 |
| possible violation of postcondition of forall statement | the body of a `forall` statement does not prove its `ensures` for an arbitrary state | the lemma call at that state (R5) |
| cannot prove termination; try supplying a decreases clause | the call on the same `While` from a new state does not lower the default measure | `decreases fuel, c` (M096) |
| decreases clause might not decrease | with `decreases fuel` alone, the calls that keep the fuel (`Seq`, `If`) | add the command as the second component |

---

## Part 1 · `Sound`

Statement: `requires VC(c, Q) && Wp(c, Q)(s) && Exec(c, s, fuel) == Some(s2)`, `ensures Q(s2)`.
The lemma carries `{:induction false}`: every induction hypothesis is a call you write, and the
termination measure is yours (a `decreases` line between `// END SPEC` and the opening brace).
The proof is M096's induction over the run; what is new is that `Q` is a parameter and each call
picks its own.

### Applying a function that returns a condition

**R1 · `Pre(o, Q)(p)`** changes the **goal**: `Pre` unfolds one level, and applying a lambda
`(p: Pt) => body` to a point substitutes the point into the body. Both happen by themselves, for
an unknown `Q` too. So in `Sound`, `Wp(Assign(x, e), Q)(s)` is `Q(Upd(s, x, Eval(e, s)))` with no
step, which is the `Assign` case's final state, and `Wp(Seq(c1, c2), Q)` is
`Wp(c1, Wp(c2, Q))`. What does not happen by itself is computing the state an assignment builds
and reading a concrete condition there: the third probe fails, and R4 closes it. Placeholders:
the guide's two-slot machine, `Pt(a, b)` for `State`, `Peek`/`Put` for `Get`/`Upd`, terms
`T = Lit | Name | Sub` with `Val` for `AExp` and `Eval`, `Op = Store | Then` with `Do` for the
loop-free part of `Com` and `Exec`, `Cond = Pt -> bool` for `Assn`, and `Pre` for `Wp`;
`Diff(d)` is the condition "a - b == d".

| Experiment | Verifier |
|---|---|
| probe `assert Pre(Store(k, t), Q)(p) == Q(Put(p, k, Val(t, p)));` | ✓ known |
| probe `assert Pre(Then(o1, o2), Q)(p) == Pre(o1, Pre(o2, Q))(p);` | ✓ known |
| probe `assert Pre(Store(A, Lit(0)), Diff(-p.b))(p);` | ✗ unknown |

### A different postcondition for each call

**R2 · an induction whose recursive calls take different conditions** changes the **context**.
`Pre(o, Q)(p)` gives `Q` where `o` stops for every `Q`, so `Q` is a parameter of the lemma and
each call chooses it. In `Then(f, g)` the first part must establish what the second part needs,
`Pre(g, Q)`: the call on `f` is for `Pre(g, Q)` (its `requires` is exactly what the hypothesis
unfolds to, the probe), and the call on `g` is for `Q`, from the point `f` reaches. In `Sound`
this is the `Seq` case with `Wp(c2, Q)`, and the `While` case, where the body's call is for
`inv`: the body must re-establish the invariant, not the loop's postcondition. Placeholders:
`R2_PreSound(o, Q, p)`: `requires Pre(o, Q)(p)`, `ensures Q(Do(o, p))`.

| Experiment | Verifier |
|---|---|
| probe `assert Pre(f, Pre(g, Q))(p);` | ✓ known |
| off R2 `R2_PreSound(f, Pre(g, Q), p);` | ✗ precondition `requires Pre(o, Q)(p)` |
| off R2 `R2_PreSound(g, Q, Do(f, p));` | ✗ postcondition `ensures Q(Do(o, p))` |

Without the first call, the error is a **precondition** error at the second call: only the first
call says that `Pre(g, Q)` holds at the point `f` reaches, which is the second call's `requires`.
The same happens in `Sound` without the call on `c1` (or on the body).

### Using a ghost predicate that quantifies over states

**R3 · a ghost predicate with a `forall` in a `requires`** changes the **context**: it unfolds to
the `forall`, which the verifier uses at the points already in the proof. `J(p)` is in the
`requires`, so `K(p)` follows with no step. At a point the proof never mentions nothing is
instantiated, and a claim about every point is not known. In `Sound`, `VC(c, Q)` for a `While`
holds two such `forall`s: inside `if BEval(b, s)`, `inv(s)` (that is `Wp(c, Q)(s)`) and the test
are known, so `Wp(body, inv)(s)` follows by itself and the body's call needs no help; with a
false test the run stopped at `s`, and `Q(s)` follows by itself, so that branch needs no call.
Placeholders: `Holds(J, K)` = `forall q: Pt :: J(q) ==> K(q)`.

| Experiment | Verifier |
|---|---|
| probe `assert K(p);` | ✓ known |
| probe `assert forall q: Pt :: K(q);` | ✗ unknown |

## Part 2 · `MulInv`

Statement: write the loop invariant of the multiplication loop as a function of the start values
`x0` and `y0`, returning an assertion: `(t: State) => …`. `MulVerified` checks it. There is no
new construct here, only the choice: W1 below chooses an invariant for another loop, one
conjunct per job. For `MulProg` the jobs are: remember the start values (`x` and `y` are never
assigned, but `Post` speaks of `x0` and `y0`), bound `i` by `x` (so a false test `i < x` gives
`i == x`), and say what `r` holds so far in terms of `i` and `y`. A conjunct that is missing
shows up at `MulVerified` as a failing `VC`, whose related location (`VC(c2, Q)` in the `Seq`
case) does not say which loop clause failed; W2's `forall` statements, one per clause, do.

## Part 3 · `MulVerified` and the milestones `BodyOk`, `InitOk`

Statement: `VC(MulProg(MulInv(x0, y0)), Post(x0, y0))`, and `Wp` of the program at every start
state with `x == x0` and `y == y0` (for `x0 >= 0`). The two hard facts are about a single state;
the milestones prove them, and `forall` statements collect them.

### Naming the state an assignment builds

**R4 · `assert Put(p, A, Val(Lit(0), p)) == p.(a := 0);`** changes the **context**: it names the
point the `Store` builds as a record update of `p`. After it the condition is read at
`p.(a := 0)`, whose fields the verifier knows, and the goal follows. The left side must be the
term exactly as `Pre`'s lambda writes it (`Put` of `p`, the slot, and `Val` of the term at `p`):
a fact about `p.(a := 0)` alone (the probe) is known and still does not help. In the exercise the
term is `Upd(t, R, Eval(Plus(V(R), V(Y)), t))`, as `Wp`'s `Assign` case writes it, and the
record update is `t.(r := t.r + t.y)`. Placeholders: `R4_ZeroA(p)`, the store `a := 0` and the
condition `Diff(-p.b)`.

| Experiment | Verifier |
|---|---|
| probe `assert Diff(-p.b)(p.(a := 0));` | ✓ known |
| off R4 `assert Put(p, A, Val(Lit(0), p)) == p.(a := 0);` | ✗ postcondition `ensures Pre(Store(A, Lit(0)), Diff(-p.b))(p)` |

### Proving a statement about every state

**R5 · `forall q: Pt | J(q) ensures K(q) { L(q); }`** changes the **context**: it proves `K` for an
arbitrary point meeting `J`, here by a lemma call at `q`, and afterwards
`forall q :: J(q) ==> K(q)` is known. It is how `MulVerified` proves `VC`'s body clause (from
`BodyOk`) and its second `ensures` (from `InitOk`). Without the call, the statement's own
`ensures` fails. Placeholders: `R5_AllZeroA()`, R4's fact at every point.

| Experiment | Verifier |
|---|---|
| off R5 `R4_ZeroA(q);` | ✗ forall postcondition `ensures Pre(Store(A, Lit(0)), Diff(-q.b))(q)` |

## Part 4 · `MulCorrect`

Statement: a finished run of `MulProg(MulInv(s.x, s.y))` from `s` with `s.x >= 0` ends with
`r == s.x * s.y`. Two calls: `MulVerified` at the start values gives `VC` and `Wp` at `s`, and
`Sound` turns them into `Post` at the end. No new entry: it is the point of the whole exercise,
that a generic theorem (Part 1) plus a check on one program (Part 3) prove the program.

### Worked combinations

**W1 · R4 + choosing an invariant:** the loop `while a >= b { a := a - b }`, started with
`b == b0`, stops with `0 <= a < b0` (`Rem(b0)`). Its body is `Cut`. The invariant `Inv(b0)` is
written one conjunct per line, each with a job: `q.a >= 0` is kept because `a >= b` holds before
the subtraction, and the exit needs it for `0 <= a`; `q.b == b0` **remembers the start value**:
the loop never changes `b`, but `Rem` speaks of `b0`, and without the conjunct `b` could be
anything at the exit. The obligations are written out by hand: `W1_CutKeeps` (the body keeps
`Inv`, with the R4 step for the subtraction) and `W1_Exit` (a false test gives `Rem`, no step).
Removing a conjunct breaks the exit, not the body.

| Experiment | Verifier |
|---|---|
| off W1 `&& q.a >= 0` | ✗ postcondition `ensures Rem(b0)(q)` · ✗ postcondition `ensures forall q: Pt :: Inv(b0)(q) && !(q.a >= q.b) ==> Rem(b0)(q)` |
| off W1 `&& q.b == b0` | ✗ postcondition `ensures Rem(b0)(q)` · ✗ postcondition `ensures forall q: Pt :: Inv(b0)(q) && !(q.a >= q.b) ==> Rem(b0)(q)` |
| off W1 `assert Put(q, A, Val(Sub(Name(A), Name(B)), q)) == q.(a := q.a - q.b);` | ✗ postcondition `ensures Pre(Cut, Inv(b0))(q)` |

Each conjunct off gives two errors: at `W1_Exit` and at W2's second `ensures`, which is the same
fact for every point.

**W2 · R5 + W1:** both obligations for every point, as two `forall` facts, the shape of a loop's
`VC` clauses. The first needs W1's lemma at each point (R5); the second follows from the
definitions with no step, like `W1_Exit`. In the exercise, too, `VC`'s exit clause needs no step
once `MulInv` is right.

| Experiment | Verifier |
|---|---|
| off W2 `W1_CutKeeps(b0, q);` | ✗ forall postcondition `ensures Pre(Cut, Inv(b0))(q)` |

**W3 · R1 + R4 twice:** two `Store`s in a row, as in `InitOk`. Each needs its own naming step,
the second at the point the first built (`p.(a := 0)`), with the term exactly as `Pre` writes it
there: `Put(p.(a := 0), B, Val(Lit(0), p.(a := 0)))`.

| Experiment | Verifier |
|---|---|
| off W3 `assert Put(p, A, Val(Lit(0), p)) == p.(a := 0);` | ✗ postcondition `ensures Pre(Then(Store(A, Lit(0)), Store(B, Lit(0))), Diff(0))(p)` |
| off W3 `assert Put(p.(a := 0), B, Val(Lit(0), p.(a := 0))) == p.(a := 0, b := 0);` | ✗ postcondition `ensures Pre(Then(Store(A, Lit(0)), Store(B, Lit(0))), Diff(0))(p)` |

## Traps

- **`{:induction false}` on `Sound`.** Without it Dafny's automatic induction closes some cases by
  itself: measured, the `If` case verifies with no calls. With it, an empty body gives one
  postcondition error at the opening brace, and every case that runs a sub-command needs its
  calls. A helper lemma without the attribute would get the automatic induction back; write the
  induction in `Sound` itself.
- **The wrong assertion for a call.** Calling `Sound` on `c1` for `Q` instead of `Wp(c2, Q)`, or on
  the body for `Q` instead of `inv`, gives five precondition errors at that call and the next:
  `VC(c1, Q)` is not what `VC` says (it says `VC(c1, Wp(c2, Q))`), and the next call's `Wp` is not
  established.
- **The invariant must remember the start values.** `Post(x0, y0)` mentions `x0` and `y0`, and the
  loop never assigns `x` or `y`, but `VC` quantifies over every state: an invariant without
  `t.x == x0 && t.y == y0` allows states where `x` and `y` are anything, and the exit clause
  fails. So do an invariant without the bound `t.i <= t.x` (a false test `i < x` then does not give
  `i == x`) and one without the progress conjunct. `0 <= t.i` is harmless but not needed
  (measured).
- **`VC`'s error does not name the failing clause.** A wrong invariant is reported at
  `MulVerified`'s opening brace with related location `VC(c2, Q)` in `VC`'s `Seq` case. To find
  the clause, prove each one with its own `forall` statement (W2) and see which fails.
- **The naming step must match `Wp`'s term.** `assert t.(r := t.r + t.y) == …` or a fact about the
  record update alone does not help (R4's probe): the left side is the `Upd(…, Eval(…, …))` term
  that `Wp`'s `Assign` case builds, at the state it is applied to. In `InitOk` the second step is
  at `s.(r := 0)`, the state the first assignment built.
- **The milestones may verify with the stub's `MulInv`.** With `(t: State) => true` every `Wp` of
  the program is `true`, so `BodyOk` and `InitOk` hold with empty bodies; they fail, and need their
  steps, once `MulInv` says something.
- **Only finished runs.** `Sound` says nothing about a run that gives `None`; `MulCorrect` speaks
  only of runs that finish. Partial correctness is the only kind of theorem this topic proves
  about object programs.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| an assertion that remembers numbers | `function Inv(x0: int): Assn { (t: State) => … }` | W1 |
| what `Wp` of an assignment is | `Q(Upd(s, x, Eval(e, s)))`, unfolded by itself | R1 |
| the measure for `Sound` | `decreases fuel, c` after `// END SPEC`, before `{` | M096 |
| the `Seq` case | `var s1 := Exec(c1, s, fuel).value; Sound(c1, Wp(c2, Q), s, fuel, s1); Sound(c2, Q, s1, fuel, s2);` | R2 |
| the loop body's call | inside `if BEval(b, s)`: the body for `inv` at `fuel - 1`, then the loop for `Q` | R2, R3 |
| use a `forall` from a ghost predicate | nothing: it fires at states in the proof | R3 |
| name the state after `x := e` | `assert Upd(t, x, Eval(e, t)) == t.(x := …);` | R4 |
| two assignments in a row | one naming step each, the second at the first's record update | W3 |
| a fact about every state | `forall t: State \| P(t) ensures F(t) { L(t); }` | R5 |
| find which `VC` clause fails | one `forall` statement per clause | W2 |
| the invariant's conjuncts | start values, bound, progress | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
