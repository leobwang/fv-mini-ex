# M092 · Small steps reach the big-step value: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: functions, predicates, lemmas, `requires`/`ensures`, datatypes and
`match`, and structural induction under `{:induction false}` (`match e` plus a call of the lemma
on each child, M091). **New here:** a relation "exactly `n` steps" defined by recursion on `n`,
lemmas by induction on that step count (with `decreases n`), congruence and transitivity lemmas
for it, proving an `exists` goal from a witness, and naming the witness of a known `exists` with
`:|`.

**Words.** A **big-step** semantics gives the value of a whole expression at once: `Eval(e)`. A
**small-step** semantics rewrites one node at a time: `Step(e)` is the expression after one step,
or `None` if `e` has none. `Step` here is **leftmost-innermost**: it reduces the left operand until
it is a `Const`, then the right operand, then the node itself. A `Const` is a **value**: the
expression is finished. `Steps(e, e2, n)` is the **multi-step relation**: exactly `n` steps take
`e` to `e2`. A **congruence** lemma says that steps of a part are steps of the whole
(`Steps(a, a2, n)` gives `Steps(Add(a, b), Add(a2, b), n)`). **Transitivity** glues two runs
into one. A **witness** for `exists n :: P(n)` is a concrete `t` with `P(t)`. **The modeling
rules:** values are unbounded `int` (no overflow), the language has no variables, and nothing can
fail at run time, so `Step` returns `None` only on a `Const`. The theorem is not a liveness claim
about a program: it says a total function (`Eval`) agrees with where the steps end, and it gives the
number of steps as an explicit witness.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M092` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | on that path (the branch `if n > 0`, a `match` case, or the body's opening brace) the context does not imply that `ensures` | the missing recursive call, lemma call or witness |
| Related location: this proposition could not be proved (pointing into `Steps`) | the part of `Steps`' body that fails: `Step(e).Some?` (no step there) or the recursive `Steps(…)` (the rest of the run) | a congruence or transitivity lemma that supplies the run |
| a precondition for this call could not be proved | a lemma is called on a run the verifier does not know, e.g. `StepsTrans` before the congruence call that gives its first run | call the lemma that gives that run first |
| cannot prove termination; try supplying a decreases clause | the recursive call is on `Step(x).value`, which is not a part of `x`, so the default measure (the parameters in order) does not go down | `decreases n` on the lemma |
| cannot establish the existence of LHS values that satisfy the such-that predicate | `var n :\| P(n);` where `exists n :: P(n)` is not known | the call that gives the `exists` (`Normalizes(a);`) before the `:\|` |
| Warning: Could not find a trigger for this quantifier | an `exists` whose only term mentions arithmetic, e.g. `Reds(…, Lit(m - k), n)`. Warnings fail the checker | pass the value as a parameter (`Lit(d)` with `requires d == m - k`) |

---

## Part 1 · `Normalizes`

Statement: for every `e`, some number of steps takes `e` to `Const(Eval(e))`:
`exists n: nat :: Steps(e, Const(Eval(e)), n)`. The lemma carries `{:induction false}`: without it
Dafny would assume the statement for the children by itself, and the recursive calls you write in
the `Add` and `Mul` cases are that induction hypothesis. For `Add(a, b)` the run has three
stretches: `a` to `Const(Eval(a))` inside the node, then `b` to `Const(Eval(b))`, then one step
for the node. The helper lemmas (yours, outside the spec region) move a run inside a node and glue
runs together.

### Runs inside a node, and glued together

**R1 · induction on a step count** changes the **context**: in a lemma about `Reds(r, r2, n)`, the
body `if n > 0 { L(Red(r).v, …, n - 1); }` is the induction hypothesis for the rest of the run,
one step shorter. Two lines are needed. The call, because `{:induction false}` switches off the
hypothesis Dafny would add by itself. And `decreases n`: by default a lemma's measure is its
parameters in order, and `Red(r).v` is not a part of `r`, so only the count goes down. In the
branch `n > 0` the `requires` has unfolded one level, so `r` has a step, and `Sub(Lit(m), r)`
steps inside `r` (the second probe). That is the **congruence**. With a `Name` on the left it
does not: `Red` works on the left operand first, and a `Name` is stuck (the third probe).
Placeholders: the guide language `T` with `Lit(k)`, `Name(s)`, `Sub(l, r)`; its stepper `Red(t)`,
which returns `No` or `Yes(t2)`; its multi-step relation `Reds(t, u, n)`.

| Experiment | Verifier |
|---|---|
| off R1 `decreases n` | ✗ termination `R1_Right(m, Red(r).v, r2, n - 1);` |
| probe `assert Red(r).Yes?;` | ✓ known |
| probe `assert Red(Sub(Lit(m), r)) == Yes(Sub(Lit(m), Red(r).v));` | ✓ known |
| probe `assert Red(Sub(Name("x"), r)).Yes?;` | ✗ unknown |
| off R1 `R1_Right(m, Red(r).v, r2, n - 1);` | ✗ postcondition `ensures Reds(Sub(Lit(m), r), Sub(Lit(m), r2), n)` |

The error without the call is reported at `if n > 0 {`, with a second related location in
`Reds`' body at the recursive `Reds(…)`: the rest of the run is what is missing.

**R2 · induction on the first of two runs** changes the **context**: `n` steps from `t` to `u`,
then `j` steps from `u` to `w`, are `n + j` steps from `t` to `w`. Peel one step off the first run
and call the lemma on the rest; the second run is passed along unchanged. The first probe is the
unfolded `requires`: the rest of the first run is known before the call. Placeholders:
`R2_Trans(t, u, w, n, j)`.

| Experiment | Verifier |
|---|---|
| probe `assert Reds(Red(t).v, u, n - 1);` | ✓ known |
| off R2 `R2_Trans(Red(t).v, u, w, n - 1, j);` | ✗ postcondition `ensures Reds(t, w, n + j)` |

### Proving and using an `exists`

**R3 · `assert P(c);` before an `exists n :: P(n)` goal** changes the **context**. The verifier
never invents a witness: it tries only terms already in the proof. The assert puts the term in, and
proves it (a relation with a literal count unfolds by itself: the probe shows the one step is
known), and the `exists` follows. Placeholders: the run `Sub(Lit(5), Lit(3))` to `Lit(2)` in one
step.

| Experiment | Verifier |
|---|---|
| probe `assert Red(Sub(Lit(5), Lit(3))) == Yes(Lit(2));` | ✓ known |
| off R3 `assert Reds(Sub(Lit(5), Lit(3)), Lit(2), 1);` | ✗ postcondition `ensures exists n: nat :: Reds(Sub(Lit(5), Lit(3)), Lit(2), n)` |

**R4 · `var n: nat :| P(n);`** changes the **context**: from a known `exists n :: P(n)` it makes a
name `n` with `P(n)`, and nothing else about `n`. A lemma that takes the count as an argument can
only get it this way: the second probe calls `R2_Trans` with `0` and fails, because nothing says the
run has length `0`. Before the call, the run of length `n + 2` is not known either (the first
probe). In the guide the `exists` comes from a `requires`; in the exercise it comes from the call
`Normalizes(a);`, and without that call the `:|` itself fails ("cannot establish the existence of
LHS values"). Placeholders: `R4_Name(t, u, w)` with a run of some length from `t` to `u` and one of
length 2 from `u` to `w`.

| Experiment | Verifier |
|---|---|
| probe `assert Reds(t, w, n + 2);` | ✗ unknown |
| probe `R2_Trans(t, u, w, 0, 2);` | ✗ precondition `requires Reds(t, u, n) && Reds(u, w, j)` |
| off R4 `R2_Trans(t, u, w, n, 2);` | ✗ postcondition `ensures exists n: nat :: Reds(t, w, n)` |

R4 needs no R3 assert: the call's `ensures` mentions `Reds(t, w, n + 2)`, and that term is the
witness.

### Worked combinations

**W1 · R1 + R2:** `Sub(Lit(m), r)` with `r` reaching `Lit(k)` in `n` steps reaches `Lit(m - k)`
in `n + 1`. Two stretches: `n` steps inside `r` (R1), then one step for the node, glued by R2. The
one step needs no lemma: a run with the count `1` unfolds by itself (the probe). Without the R1
call, R2's `requires` fails: the first run is not known.

| Experiment | Verifier |
|---|---|
| probe `assert Reds(Sub(Lit(m), Lit(k)), Lit(m - k), 1);` | ✓ known |
| off W1 `R1_Right(m, r, Lit(k), n);` | ✗ precondition `requires Reds(t, u, n) && Reds(u, w, j)` |
| off W1 `R2_Trans(Sub(Lit(m), r), Sub(Lit(m), Lit(k)), Lit(m - k), n, 1);` | ✗ postcondition `ensures Reds(Sub(Lit(m), r), Lit(m - k), n + 1)` |

**W2 · R4 + W1:** the same, with only "some number of steps" known and claimed. Name the count
(R4) and call W1 with it. W1's `ensures` mentions `Reds(…, n + 1)`, the witness, so no R3 assert
is needed (the probe after the call). The value is a parameter `d` with `requires d == m - k`:
`Lit(m - k)` inside the `exists` leaves Dafny no trigger, a warning that fails the checker.

| Experiment | Verifier |
|---|---|
| off W2 `W1_RightDone(m, r, k, n);` | ✗ postcondition `ensures exists n: nat :: Reds(Sub(Lit(m), r), Lit(d), n)` |
| probe `assert Reds(Sub(Lit(m), r), Lit(d), n + 1);` | ✓ known |

The exercise does W2 for each operand of a node, for two operators: a third stretch on the left
(congruence on the left operand, which needs no `Const` beside it), the counts from two recursive
calls instead of a `requires`, and a base case (`Const`) whose witness is `0` (R3).

## Traps

- **`{:induction false}` on `Normalizes`.** Without it Dafny assumes the statement for the children
  by itself, and the calls `Normalizes(a); Normalizes(b);` would not be needed. With it, they are
  the induction hypothesis, and without one of them the `:|` that follows fails. A copy of
  `Normalizes` without the attribute would get the automatic hypothesis back: write the calls.
- **Automatic induction proves the congruence lemmas.** Without `{:induction false}` but with
  `decreases n`, Dafny proves `StepsLeft` and `StepsRight` with an empty body by itself, but not
  `StepsTrans` (without `decreases n` all three fail). Mark all three and write their induction
  (R1, R2): it is the same three lines each time.
- **`decreases n`.** A recursive call on `Step(x).value` gives "cannot prove termination": the
  default measure is the parameters in order, and `Step(x).value` is not a part of `x`.
- **Congruence on the right needs a `Const` on the left.** `Step` reduces the left operand first,
  so `Add(a, b)` steps inside `b` only once `a` is a `Const`. `StepsRight` stated for `Add(a, b)`
  with any `a` is false, and its proof fails with three postcondition errors at `if n > 0 {`.
  State it for `Add(Const(m), b)`.
- **The verifier never invents a witness.** For a `Const`, `exists n :: Steps(e, Const(Eval(e)), n)`
  needs `assert Steps(e, Const(Eval(e)), 0);` (R3). In the `Add` and `Mul` cases the last
  `StepsTrans` call already mentions the witness `na + nb + 1`.
- **An `exists` is not a number.** `Normalizes(a)` gives `exists n :: …`; a lemma that takes the
  count as an argument needs `var na: nat :| …;` first (R4).
- **No arithmetic in an `exists` term.** `exists n :: Steps(…, Const(x + y), n)` in a helper of
  your own gives "Could not find a trigger", an error under the checker. Pass the value as a
  parameter, or write it through a function (`Const(Eval(e))` is fine).
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a lemma by induction on a step count | `decreases n` and `if n > 0 { L(Step(x).value, …, n - 1); }` | R1 |
| steps of a part are steps of the whole | `requires Steps(a, a2, n) ensures Steps(Add(a, b), Add(a2, b), n)` | R1 |
| steps of the right operand | only behind a value: `Add(Const(m), b)` | R1 |
| glue two runs | `requires Steps(e1, e2, n) && Steps(e2, e3, k) ensures Steps(e1, e3, n + k)` | R2 |
| prove `exists n :: P(n)` | `assert P(c);` for a concrete `c`, or a call whose `ensures` mentions `P(c)` | R3, W2 |
| use a known `exists n :: P(n)` | `var n: nat :\| P(n);` | R4 |
| one step of a fully evaluated node | nothing: `Steps(Add(Const(x), Const(y)), Const(x + y), 1)` unfolds by itself | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
