# M096 · More fuel never changes a result: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: functions, lemmas, `requires`/`ensures`, datatypes, `match`, recursive
functions, and structural induction with `{:induction false}` (M091). **New here:** an
interpreter that takes fuel and returns an `Option`, reading the middle state of a run with
`.value`, a lexicographic `decreases` on a lemma, and an induction with two fuels at once.

**Words.** An **object language** is a language written as a Dafny datatype: here **IMP**, a
small imperative language whose commands are `Com` values: `Skip`, `Assign(x, e)` (set the
variable `x` to the value of `e`), `Seq(c1, c2)` (`c1`, then `c2`), `If(b, c1, c2)` and
`While(b, inv, body)`. Its four variables `X Y R I` live in a record `State`: `Get(s, v)` reads
one and `Upd(s, v, n)` sets one to `n`. `Eval(e, s)` is the value of an arithmetic expression
(`AExp`) and `BEval(b, s)` the truth of a boolean one (`BExp`). An **interpreter** runs a
command: `Exec(c, s, fuel)` starts `c` in state `s`. A program may loop forever, but a Dafny
function must terminate, so the interpreter takes **fuel**, a `nat` that bounds the loops: a
`While` whose test is true needs `fuel > 0`, and runs its body and then the rest of the loop each
with `fuel - 1`, while `Seq` and `If` give their parts the same fuel. So the fuel bounds how many
passes one loop makes and how deeply loops nest; it is not a budget the whole run shares
(measured: a `Seq` of two loops that make one pass each finishes with fuel 1). When the fuel is
too small the result is `None` ("out of fuel", not "the program diverges": more fuel might finish
it). `Some(s2)` means the run finished in state `s2`; `Option` is declared in the file (there is
no standard library). The field `inv` of `While` is a loop invariant for a later
verification-condition generator; `Exec` ignores it. **Monotone in fuel** means that once a run
finishes, adding fuel changes nothing, which is what lets a fuel interpreter stand for the real,
fuel-free semantics. **The modeling rules:** values are unbounded `int` (no overflow), the only
failure is running out of fuel (`None`), and theorems speak only about runs that finish.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M096` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | on that path (a `match` case, an `if` branch, or the body's opening brace) the context does not give the `ensures`. One message covers all failing paths of a lemma: Dafny reports the first it finds | the missing recursive call on that path, with the right arguments |
| a precondition for this call could not be proved (+ related location: the `requires`) | a recursive call where its hypothesis `Exec(.., f) == Some(..)` is not known: the wrong branch, the wrong middle state, or a call made before the one that supplies the fact. At `MonoAll`'s call, with your own `requires` as the related location: a clause you added to `Mono` | put the call inside the branch the run took, or after the call that makes its hypothesis known; on the `decreases` line write only the `decreases` |
| cannot prove termination; try supplying a decreases clause | a recursive call does not lower the default measure, the parameters in order (`c, s, f, …`): the call on the same `While` from a new state | write `decreases f, c` (R2) |
| decreases clause might not decrease | a recursive call does not lower the measure you wrote: with `decreases f` alone, the `Seq` call on `c1` and both `If` calls keep `f` (the `Seq` call on `c2` too, reported only once the `c1` call is gone) | add the command as the second component |
| destructor 'value' can only be applied to datatype values constructed by 'Some' | `.value` on a result not known to be `Some`: a run that is not the one the hypothesis is about | read `.value` only of a sub-run of the run in the `requires`, on the path that run took (R1) |
| value does not satisfy the subset constraints of 'nat' | `f - 1` where `f > 0` is not known (outside the loop's `if`) | make the call inside `if BEval(b, s)` (R3) |

---

## Part 1 · `Mono`

Statement: `requires f <= g && Exec(c, s, f) == Some(s2)`, `ensures Exec(c, s, g) == Some(s2)`. A
run that finishes with fuel `f` finishes, in the same state, with every larger fuel `g`. The lemma
carries `{:induction false}`, so every induction hypothesis comes from a call you write, and its
termination measure is yours: a `decreases` line between `// END SPEC` and the opening brace.
`MonoAll`, frozen below `Mono`'s body, states the same fact for every `g >= f` at once by calling
`Mono` inside a `forall` statement; it also catches a `requires` added on the `decreases` line,
since it knows nothing but `Mono`'s own `requires` at its call.

### The middle of a run

**R1 · a hypothesis `Go(Then(a, b), n, fuel) == Just(m)`** changes the **context**. The verifier
unfolds the function one level, and the unfolded body (`var r := Go(a, n, fuel); if r.Nothing?
then Nothing else …`) can be `Just` only if the first run is `Just`. So `Go(a, n, fuel).Just?`
is known by itself, and its `.get` (the counter where `a` stopped, the middle of the run) may be
read and passed to a lemma. Runs that do not occur in the hypothesis stay unknown. In the
exercise: `Exec(c1, s, f).value` in the `Seq` case, and `Exec(body, s, f - 1).value` in the
`While` case. Placeholders: `Maybe<T> = Nothing | Just(get: T)` for `Option`, and the guide's
counter machine `Go(j, n, fuel)` with jobs `Tick` (add 1), `Then(a, b)` (sequence) and
`Loop(body)` (repeat while the counter is below 10; a pass needs `fuel > 0` and runs the body
and the rest of the loop each with `fuel - 1`, while `Then` gives both parts the same fuel).

| Experiment | Verifier |
|---|---|
| probe `assert Go(a, n, fuel) != Nothing;` | ✓ known |
| probe `assert Go(a, n + 1, fuel).Just?;` | ✗ unknown |

### The measure

**R2 · `decreases fuel, j` on a lemma** changes the **goal list**: every recursive call must
lower the pair lexicographically, the fuel, or else the same fuel and a smaller job. An induction
over a fuel interpreter makes two kinds of call: on a part of the job with the same fuel (`Then`,
and in the exercise `Seq` and `If`), and on the **same** loop from a new counter with one unit less
fuel. Without a `decreases` the measure is the parameters in order (`j, n, fuel, m`), and the
second kind of call fails it: `j` stays the same and the new counter is not smaller than `n`. The
calls are the induction hypotheses, one per sub-run, and `{:induction false}` makes each one
necessary. Placeholders: `R2_GoUp(j, n, fuel, m)`, "the counter never goes down": `requires
Go(j, n, fuel) == Just(m)`, `ensures n <= m`.

| Experiment | Verifier |
|---|---|
| off R2 `decreases fuel, j` | ✗ termination `R2_GoUp(j, Go(body, n, fuel - 1).get, fuel - 1, m);` |
| off R2 `R2_GoUp(a, n, fuel, Go(a, n, fuel).get);` | ✗ postcondition `ensures n <= m` |
| off R2 `R2_GoUp(b, Go(a, n, fuel).get, fuel, m);` | ✗ postcondition `ensures n <= m` |
| probe `assert fuel > 0;` | ✓ known |
| off R2 `R2_GoUp(body, n, fuel - 1, Go(body, n, fuel - 1).get);` | ✗ postcondition `ensures n <= m` |
| off R2 `R2_GoUp(j, Go(body, n, fuel - 1).get, fuel - 1, m);` | ✗ postcondition `ensures n <= m` |

The termination error points at the call on `j` itself, the only call the default measure
rejects. The postcondition errors point at the path that lacks its call: `case Then(a, b) =>` or
the loop's `if n < 10 {`. The probe `fuel > 0` sits inside that `if`: a run of a loop whose test
is true finished only if it had fuel left.

### Two fuels

**R3 · two fuels `f <= g`, inside an `if` on the loop's test,** change the **context**. Inside
`if n < 10` the run with fuel `f` took the loop's pass, and it finished, so `f > 0`, and `f <= g`
gives `g > 0`. The run with fuel `g` takes the same pass with one unit less: its rest is the run
with `g - 1` (the second probe). So the induction hypothesis is called at `f - 1` and `g - 1`,
and its `ensures` is exactly the rest of the `g`-run. A call at `g` instead is allowed (its
`requires` holds) but its `ensures` is about another run, and the postcondition still fails.
Outside the `if` the call's `requires` does not hold: when `n >= 10` the loop has stopped. In the
exercise the `If` case needs the same split: `Mono` on `c1` only where `BEval(b, s)` holds.
Placeholders: `R3_TicksMore(f, g, n, m)`, more fuel for `Loop(Tick)`, which counts up to 10.

| Experiment | Verifier |
|---|---|
| probe `assert f > 0 && g > 0;` | ✓ known |
| probe `assert Go(Loop(Tick), n, g) == Go(Loop(Tick), n + 1, g - 1);` | ✓ known |
| off R3 `R3_TicksMore(f - 1, g - 1, n + 1, m);` | ✗ postcondition `ensures Go(Loop(Tick), n, g) == Just(m)` |

### Worked combination

**W1 · R1 + R2 + R3:** two runs of the same job from the same counter, with any two fuels `f`
and `g`, that both finish, finish at the same counter. It is not the exercise's theorem: here
both runs are known to finish and the fuels are not ordered, while `Mono` knows only that the
`f`-run finishes and must show the `g`-run does. The measure is `(f, j)` (R2). In `Then`, R1
names both middle points; the first call makes them equal, and the second continues from that one
point. In `Loop` with a true test both runs spent fuel (R3), so both calls use `f - 1` and
`g - 1`.

| Experiment | Verifier |
|---|---|
| off W1 `decreases f, j` | ✗ termination `W1_GoSame(j, Go(body, n, f - 1).get, f - 1, g - 1, m1, m2);` |
| off W1 `W1_GoSame(a, n, f, g, Go(a, n, f).get, Go(a, n, g).get);` | ✗ precondition `requires Go(j, n, f) == Just(m1) && Go(j, n, g) == Just(m2)` |
| off W1 `W1_GoSame(b, Go(a, n, f).get, f, g, m1, m2);` | ✗ postcondition `ensures m1 == m2` |
| off W1 `W1_GoSame(body, n, f - 1, g - 1, Go(body, n, f - 1).get, Go(body, n, g - 1).get);` | ✗ precondition `requires Go(j, n, f) == Just(m1) && Go(j, n, g) == Just(m2)` |
| off W1 `W1_GoSame(j, Go(body, n, f - 1).get, f - 1, g - 1, m1, m2);` | ✗ postcondition `ensures m1 == m2` |

Removing a first call gives a **precondition** error at the second call, not a postcondition
error: the second call's hypothesis starts from the `f`-run's middle point, and only the first
call tells the verifier that the `g`-run passes through the same point. In `Mono` the order of the
two calls does not matter (measured): both of their hypotheses are about the `f`-run, whose middle
state the `requires` already gives. The exercise has five commands to W1's three jobs, and the
`If` case of R3 on top.

## Traps

- **`{:induction false}` on `Mono`.** Without it, Dafny's automatic induction closes some cases by
  itself: measured, the `If` case verifies with no calls at all. With it, an empty body gives one
  postcondition error at the opening brace, and every case that runs a sub-command needs its
  calls. A helper lemma without the attribute would get the automatic induction back; write the
  induction in `Mono` itself.
- **The default measure fails, and so does half a measure.** With no `decreases`, the call on the
  same `While` from `s1` gives "cannot prove termination" (the parameters in order put `s` before
  `f`). `decreases f` alone gives three "decreases clause might not decrease" errors: at the `Seq`
  call on `c1` and at both `If` calls. The `Seq` call on `c2` keeps `f` as well, but Dafny reports
  it only when the `c1` call before it is gone (measured). `decreases c` alone gives one, at the
  call on `c`. `decreases f,
  c` (as on `Exec`) works, and so does `decreases c, f` here, because no call both enlarges the
  command and lowers the fuel.
- **`.value` only of the run in the hypothesis.** `Exec(c1, s, f).value` is known to be `Some`
  because the whole run is. `Exec(c2, s, f).value` in the `Seq` case gives "destructor 'value' can
  only be applied to datatype values constructed by 'Some'", and the call that uses it a
  precondition error.
- **Split on the test first.** In the `While` case without `if BEval(b, s)`, `f - 1` may be
  negative and the body's run may not exist: three errors, "value does not satisfy the subset
  constraints of 'nat'", the destructor error, and a precondition error at the call on `c`. In the
  `If` case, a call on `c1` outside the split gives a precondition error at the call and a
  postcondition error at `case If(b, c1, c2) =>`.
- **`f - 1` and `g - 1` together.** Calling the loop's hypotheses with `g` instead of `g - 1`
  verifies the call but proves a fact about another run; the postcondition fails at the loop's
  `if`.
- **Fuel is a bound, not a budget.** `Seq` runs `c2` with the same `fuel` as `c1`, not with what
  `c1` "left over", so the `Seq` calls of `Mono` use `f` and `g` unchanged; only a loop pass
  lowers them, by one, for the body and the rest of the loop alike.
- **Only a `decreases` on the editable line.** The checker freezes the text between the
  `BEGIN SPEC`/`END SPEC` markers, not the line under them. A `requires` written there would
  weaken `Mono`; `MonoAll`'s frozen call then fails with a precondition error whose related
  location is that `requires` (measured with `requires false` and with `requires f == g`).
- **Only finished runs.** `Mono` says nothing about a run that gives `None`: more fuel can turn
  `None` into `Some`, so "more fuel gives the same result" holds only from a finished run. This is
  partial correctness, the only kind of theorem this topic proves about object programs.
- **`inv` is ignored.** `While(b, inv, body)` carries a loop invariant for a later
  verification-condition generator. `Exec` never reads it, so the proof never mentions it: match
  it with `_`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| the middle state of a finished `Seq` | `var s1 := Exec(c1, s, f).value;` | R1 |
| a measure for an induction over a fuel interpreter | `decreases f, c` after `// END SPEC`, before `{` (nothing else on that line) | R2 |
| one induction hypothesis per sub-run | `Mono(c1, s, f, g, s1); Mono(c2, s1, f, g, s2);` | R2 |
| the branch the run took | `if BEval(b, s) { Mono(c1, …); } else { Mono(c2, …); }` | R3 |
| a loop pass with two fuels | inside `if BEval(b, s)`: calls at `f - 1` and `g - 1` | R3 |
| why `f > 0` in a loop pass | the run finished and the test was true; `f <= g` then gives `g > 0` | R3 |
| a hypothesis that needs an earlier call | call the lemma on the first sub-run before the second | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
