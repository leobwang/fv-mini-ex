# M094 · Sign analysis: sound and best: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is function or method **Rn** there
(R3's step sits in the method `R3_Below`, after the sample functions `Sm` and `Bg`). Toggle its step
and watch the same errors appear. The guide's proofs are `method`s, not lemmas: the exercise bans
the words `lemma` and `induction` outside its spec regions, and the guide follows the same line. A
method's `requires`, `ensures` and body are checked as a lemma's are, and Dafny never applies
automatic induction to a method. Write the same bodies inside the exercise's lemmas (a lemma
cannot call a method). Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: functions, predicates, lemmas, `requires`/`ensures`, datatypes, `match`
on one value, recursive functions; M091's `match` on a pair and its structural induction under
`{:induction false}` (one call of the lemma per child). **New here:** a table over an enumeration
proved sound by its `ensures`, instantiating a `forall` hypothesis at chosen values, sample
functions that do that for a value the proof does not know, and letting the verifier split a
finite datatype into its cases by itself.

**Words.** **Abstract interpretation** runs a program on descriptions of values instead of values.
Here a description is a **sign**: `Neg`, `Zero`, `Pos`, or `Top` ("any sign", nothing known). The
**concretization** `Gamma(s, n)` says which integers `n` a sign `s` describes. An **abstract
operator** (a **transformer**) such as `AbsAdd` computes the sign of `x + y` from the signs of `x`
and `y`. It is **sound** when the result describes every `x + y` it could stand for, and **best**
(optimal) when every other sound answer is at least as coarse: `Leq(AbsAdd(a, b), s)`, with
`Leq(a, b)` meaning `a == b` or `b == Top`. The best transformer is the most precise sound one, so
soundness and optimality together fix the table. **The modeling rules:** values are unbounded
`int` (no overflow), variables are strings looked up in a total environment
`env: string -> int` (and `aenv: string -> Sign` for signs), and nothing in this language can fail
at run time.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M094` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | on that path (a `match` case, or the body's opening brace) the context does not imply that `ensures` | the missing table case, the missing recursive call, or the missing instantiation |
| Related location: this proposition could not be proved (pointing into `Gamma`) | the failing `ensures` mentions `Gamma`, and this is the clause that does not hold, e.g. `n > 0` | in `AbsEvalSound`: the call on a child; in a table: a case that claims too much |
| Related location: this proposition could not be proved (pointing at `\|\|` in `Leq`) | an optimality lemma: some sign `s` is neither the table's answer nor `Top` and was not ruled out | samples that rule it out (R2, R3), or a table entry that claims too little |
| assertion might not hold | the asserted fact is not known there | the step that supplies it |
| in a lemma, calls are allowed only to lemmas | a lemma body calls a method (a guide method copied into the exercise) | write the proof inside the spec lemma itself |
| `./check`: banned for this problem: lemma (or induction) | a `lemma` or an `{:induction}` attribute outside the spec regions | delete it and do its work in the spec lemma's body; helper functions are fine |
| Warning: this branch is redundant | the cases above already cover this one, often a general pattern placed before a specific one. Warnings fail the checker | put the specific patterns first |

---

## Part 1 · `AbsAdd`

Statement: write the body of `AbsAdd(a, b)`, the sign of `x + y` when `x` has sign `a` and `y` has
sign `b`. `AbsEvalSound` (Part 3) rejects an entry that claims too much, `AbsAddBest` (Part 4) an
entry that claims too little.

### A table over an enumeration

**R1 · `match (p, q)` over two values of an enumeration** changes the **context** of each case:
its own pattern, and that no case above it fit. An abstract operator is such a table. In the guide
the soundness `ensures` of `R1_ParSub`, `forall x, y :: In(p, x) && In(q, y) ==> In(R1_ParSub(p,
q), x - y)`, is proved case by case with no step of yours. The default case knows that neither
operand is `AnyP` only because the cases above it come first. Without the first case, `AnyP - Even`
falls to the default and comes out `Odd`, which `0 - 0` contradicts. Placeholders: the parity
domain `Par = Even | Odd | AnyP` with `In(p, n)`, and `R1_ParSub(p, q)`, the parity of `x - y`.

| Experiment | Verifier |
|---|---|
| off R1 `case (AnyP, _) => AnyP` | ✗ postcondition `ensures forall x, y :: In(p, x) && In(q, y) ==> In(R1_ParSub(p, q), x - y)` |
| probe `assert p != AnyP && q != AnyP;` | ✓ known |
| probe `assert p == q;` | ✗ unknown |

## Part 2 · `AbsMul`

Statement: write the body of `AbsMul(a, b)`, the sign of `x * y`. The same construct as Part 1
(R1). The difference is the order: some pairs fit two patterns, one for each operand, and the
first case that fits decides. Put first the pattern whose answer is right for every pair it
catches (see Traps).

## Part 3 · `AbsEvalSound`

Statement: if every variable's value has the sign `aenv` gives it
(`forall x :: Gamma(aenv(x), env(x))`), then `Eval(e, env)` has the sign `AbsEval(e, aenv)`. The
lemma carries `{:induction false}`: Dafny's automatic induction would prove it with an empty body,
and the exercise is to write that induction yourself. The card's `BANNED: lemma, induction` line
keeps it that way: no helper lemma, and no `{:induction}` attribute, outside the spec regions.

### Worked combination: soundness by induction

**W1 · R1 + structural induction:** the guide's `AbsVal(t, aenv)` runs the subtraction language
on parities, with R1's table for `Sub`. `W1_AbsValSound` is M091's induction: `match t`, and in
the case `Sub(l, r)` one call per child. It is a method, so it gets no automatic induction and
needs no `{:induction false}`; the exercise's lemma gets the same effect from the attribute. The
requires talks about `aenv` and `env` only, so it holds at each call as it stands. The table's soundness comes from R1's `ensures`; in the exercise
`AbsAdd` and `AbsMul` have no `ensures`, and Dafny unfolds them at each use instead (they are not
recursive).

| Experiment | Verifier |
|---|---|
| probe `assert In(AbsVal(l, aenv), Val(l, env));` | ✗ unknown |
| off W1 `W1_AbsValSound(l, aenv, env);` | ✗ postcondition `ensures In(AbsVal(t, aenv), Val(t, env))` |
| off W1 `W1_AbsValSound(r, aenv, env);` | ✗ postcondition `ensures In(AbsVal(t, aenv), Val(t, env))` |

Without either call: two errors at `case Sub(l, r) =>`, related locations `In`'s clauses
`n % 2 == 0` and `n % 2 == 1`. The exercise has six cases instead of three. `Negate` has one child, and `IfPos(c, t, f)` has
three. The call on the condition `c` is the one that matters most: its fact,
`Gamma(AbsEval(c, aenv), Eval(c, env))`, tells the verifier which branch `Eval` takes when
`AbsEval(c, aenv)` is `Pos`, `Neg` or `Zero`.

## Part 4 · `AbsAddBest`

Statement: for all signs `a`, `b`, `s`: if `s` holds for every `x + y` with `x` of sign `a` and `y`
of sign `b`, then `Leq(AbsAdd(a, b), s)`. To prove it, the hypothesis must be used at well-chosen
pairs `(x, y)`.

### Using a forall hypothesis

**R2 · instantiating a `forall` in the requires** changes the **context**. The verifier uses
`forall x, y :: In(p, x) && In(q, y) ==> In(r, x - y)` at a pair only when both terms `In(p, x)`
and `In(q, y)` occur in the proof (they are its **trigger**). It never picks values by itself. An
`assert` of the two facts at chosen values puts the terms in, and the conclusion at that pair is
known from then on. Placeholders: `p == Odd`, `q == Even`, values `1` and `0`.

| Experiment | Verifier |
|---|---|
| probe `assert In(r, 1);` | ✗ unknown |
| off R2 `assert In(p, 1) && In(q, 0);` | ✗ postcondition `ensures r != Even` |
| probe `assert In(r, 1 - 0);` | ✓ known |

The first probe sits before the step: nothing has instantiated the hypothesis yet.

### Samples for a value you do not know

**R3 · sample functions** change the **context** for a symbolic value. In an optimality lemma the
signs are parameters: `Gamma(a, 1)` is false when `a` is `Neg`, so it cannot be asserted. Functions
`Sm(p)` and `Bg(p)` that return two members of `p` (for `AnyP` one even and one odd) make
`In(p, Sm(p)) && In(p, Bg(p))` true for **every** `p`. Asserting it instantiates the hypothesis at
the samples, and the verifier then splits `p` and `q` into their finitely many cases by itself: no
`match` is needed. Placeholders: `Sm`, `Bg`, and `R3_Below(p, q)`: if every member of `p` is a
member of `q`, then `Below(p, q)`.

| Experiment | Verifier |
|---|---|
| probe `assert In(p, 0);` | ✗ unknown |
| probe `assert In(p, Sm(p));` | ✓ known |
| off R3 `assert In(p, Sm(p)) && In(p, Bg(p));` | ✗ postcondition `ensures Below(p, q)` |

The second probe is the point of R3: the verifier proves a fact about `Sm(p)` for an unknown `p`
by trying every case of `p`. In the exercise, `AbsAddBest` needs two samples of each operand:
`Top` needs one negative and one positive member (with `-1` and `0`, `Top + Neg` has only
negative sums), and `Neg` (or `Pos`) needs two different members, so that the sums of `Pos + Neg`
have two different signs (`1 + -2 < 0 < 2 + -1` with H3's samples).

### Worked combination: an optimal operator

**W2 · R2 + R3:** the best abstract operator for doubling. `Twice(p)` is always `Even`, even for
`AnyP`, because `2 * x` is even for every `x`. That is the parity version of `Zero * Top == Zero`.
`W2_TwiceBest` proves optimality with one assert of the samples.

| Experiment | Verifier |
|---|---|
| off W2 `assert In(p, Sm(p)) && In(p, Bg(p));` | ✗ postcondition `ensures Below(Twice(p), r)` |

## Part 5 · `AbsMulBest`

Statement: as Part 4, for `x * y`. The same samples and the same assert (R2, R3) work: `Top`'s
samples `-1` and `1` give products of both signs, and every sample of `Zero` gives `0`.

## Traps

- **`{:induction false}` on `AbsEvalSound`.** Without it, Dafny's automatic induction proves the
  lemma with an empty body. With it, an empty body gives three postcondition errors at the opening
  brace, related locations `Gamma`'s clauses `n < 0`, `n == 0` and `n > 0`. The attribute covers
  only the lemma it is on: a helper lemma with the same `ensures` and no attribute is proved by
  automatic induction again, and so is `assert forall e2: Expr {:induction} :: …` in the body.
  Both would skip the exercise, so the card bans `lemma` and `induction` outside the spec regions
  and `./check` reports either as FAIL. Helper functions (the samples) are fine.
- **`Zero * Top` is `Zero`, not `Top`.** A table where `Top` absorbs everything is sound but not
  best: `AbsMulBest` fails at its opening brace. Put the `Zero` cases before the `Top` cases.
- **`Pos + Neg` is `Top`.** Any single sign is unsound there (`1 + -2 < 0 < 2 + -1`);
  `AbsEvalSound` fails at its `Add` case.
- **Soundness alone does not fix the table.** `Top` for every entry is sound. Optimality is what
  forces the precise entries; the two lemmas together have exactly one solution.
- **Assert members, not values.** `assert Gamma(a, 1);` is false when `a` is `Neg`. Assert
  `Gamma(a, Lo(a))` with a sample function, which is true for every `a` (R3).
- **One sample per sign is not enough.** With one member each for `Neg` and `Pos` (`-1` and `1`),
  `Pos + Neg` gives the single sum `0`, which rules out `Neg` and `Pos` but not `Zero`:
  `AbsAddBest` fails at its opening brace (`AbsMulBest` still verifies). Give `Top` one negative
  and one positive member, and `Neg` or `Pos` two members.
- **Call on the condition.** In `IfPos(c, t, f)`, the calls on `t` and `f` alone are not enough:
  without the call on `c`, three errors at that case.
- **Most specific pattern first.** A general pattern before a specific one makes the specific one
  dead, which Dafny reports as "this branch is redundant", an error under the checker.
- **`x * 0` becomes `0` only because nothing can fail.** `AbsMul(Zero, Top) == Zero` is sound here
  because evaluating the other operand always succeeds. Once the language has run-time errors, an
  analysis has to say what an error's sign is. M095 (peephole optimization refines undefined
  behaviour) is about that change.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a table over two enumeration values | `match (a, b) case (Zero, _) => … case (_, Zero) => … case _ => …` | R1 |
| what a case knows | its own pattern, and that no case above it fit | R1 |
| use a `forall x, y` hypothesis at a pair | `assert In(p, 1) && In(q, 0);` (true facts, mentioning the trigger terms) | R2 |
| a member of an unknown abstract value | a function `Lo(s)` with `Gamma(s, Lo(s))` true in every case | R3 |
| instantiate the hypothesis for unknown operands | `assert Gamma(a, Lo(a)) && Gamma(a, Hi(a)) && Gamma(b, Lo(b)) && Gamma(b, Hi(b));` | R3, W2 |
| a case split over a finite datatype | nothing: the verifier tries every constructor once the facts are there | R3 |
| soundness of an abstract evaluator | `match e`, one call per child, the condition's call included | W1 |
| best = most precise sound | `Leq(Abs(a, b), s)` for every sound `s` | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
