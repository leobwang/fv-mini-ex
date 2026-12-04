# E099 · Smart constructor for addition: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is function or lemma **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: functions with `requires`/`ensures`, `if-then-else` expressions, `match`
on a datatype, `forall` in specifications. **New here:** an expression language as a datatype with
an evaluator over environments (`env: string -> int`), discriminators `e.C?` and destructors
`e.f`, equality with a constructor value, function `ensures` checked branch by branch, a
`forall env` in an `ensures`, and the smart-constructor pattern.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails), or the error it causes |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny E099` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | the value built on the branch the error points to breaks that `ensures` | a branch of its own for that clause, tested by its left-hand side (R2), or a correct value on that branch (R3) |
| destructor 'n' can only be applied to datatype values constructed by 'Const' | `e.n` where `e.Const?` is not known | read the field only behind its test: `e.Const? && …`, `if e.Const? then …` (R1) |
| assertion might not hold | the asserted fact is not known there (or is false) | the step that would supply it |

---

## Part 1 · `MkAdd`

Statement: `Expr` is an expression language with constants `Const(n)`, variables `Var(name)` named
by a string, and sums `Add(a, b)`. Values are unbounded `int`s, so there is no overflow. An
**environment** `env: string -> int` gives every variable name a value, and `Eval(e, env)` is the
value of `e` in `env`. A **smart constructor** builds the same thing as the plain constructor
`Add(a, b)` but simplifies on the way. Its first `ensures` is semantic: the result is worth
`Eval(a, env) + Eval(b, env)` in every environment. The other three are syntactic: they say which
tree comes out. Two constants give `Const` of their sum, and a `Const(0)` on either side gives the
other side. The semantic clause alone would accept `Add(a, b)` everywhere; the syntactic ones force
the simplifications.

### Reading a datatype value

**R1 · `t.Lit?` (discriminator) and `t.k` (destructor)** change the **context** and the **goal**.
`t.Lit?` is true exactly when `t` was built by `Lit`. Every value is built by exactly one
constructor, so ruling out two decides the third. `t.k` reads `Lit`'s field and adds the goal
`t.Lit?`, so it goes behind a test: `t.Lit? ==> …`, `if t.Lit? …`, or `t.Lit? && …`. Comparing
with a constructor value, `t == Lit(0)`, tests the constructor and the field at once: it means
`t.Lit? && t.k == 0`, in both directions. Placeholders: the guide's
`datatype Term = Lit(k: int) | Ref(x: string) | Neg(t: Term)`, and `R1_read(t)` with
`requires t.Lit? ==> t.k > 0`.

| Experiment | Verifier |
|---|---|
| probe `assert t.k > 0;` | ✗ "destructor 'k' can only be applied to datatype values constructed by 'Lit'" |
| probe `if t.Lit? { assert t.k > 0; }` | ✓ known |
| probe `assert !t.Lit? && !t.Ref? ==> t.Neg?;` | ✓ known |
| off R1 `requires t == Lit(0)` | ✗ postcondition `ensures t.Lit? && t.k == 0` |
| probe `assert t.Lit? && t.k == 0 ==> t == Lit(0);` | ✓ known |

The first probe fails before the fact is even considered: on `Ref` or `Neg` there is no `k`.
Inside `if t.Lit?` it is the `requires`. Without the R1 step both halves of the `ensures` fail.

### One branch per clause

**R2 · `ensures` on a function that returns a datatype** changes the **goal list**: every
`ensures` is a goal on every branch of the body. In `if c then e1 else e2`, `e1` is checked with
`c` known and `e2` with `!c` known. A clause `P ==> F(t) == e` is a real goal only on branches
where `P` can hold, so each such clause usually gets its own branch, with `P` as its test.
Placeholders: `R2_Strip(t)` is `t` without one outer `Neg`.

| Experiment | Verifier |
|---|---|
| off R2 `if t.Neg? then t.t else` | ✗ postcondition `ensures t.Neg? ==> R2_Strip(t) == t.t` |
| probe `if t.Lit? then Lit(0) else` | ✗ postcondition `ensures !t.Neg? ==> R2_Strip(t) == t` |

The error sits on the branch that breaks the clause: without the step, at the last line `t`; with
the probe's extra branch, at `Lit(0)`. An extra branch is checked against every `ensures` too.

### Worth the same in every environment

**R3 · `ensures forall env :: …`** changes the **goal**: the body is proved for an arbitrary
environment `env`. For that, the verifier unfolds `Val` one level on the term the branch builds,
with no step. Callers then know the fact at every environment they mention. Being worth the same
everywhere is weaker than being the same term: `Neg(Neg(t))` and `t` agree in every `env`, yet
they are different trees. Placeholders: `Val(t, env)` (the guide's evaluator), `R3_Twice(t)`
(`t` negated twice), a fixed environment `e0`, and `R3_use(u, e0)`, where `u` is worth `0`
everywhere.

| Experiment | Verifier |
|---|---|
| probe `assert Val(R3_Twice(t), e0) == Val(t, e0);` | ✓ known |
| probe `assert R3_Twice(t) == t;` | ✗ unknown |
| off R3 `requires forall env :: Val(u, env) == 0` | ✗ postcondition `ensures Val(Neg(u), e0) == 0` |

The first probe is the forall at the one environment `e0`. The second is the gap between
"same value" and "same term": the exercise's syntactic clauses use `==` on terms, the semantic
clause uses `Eval` under `forall env`.

### Worked combinations

**W1 · R1 + R2 + R3:** a smart negation. It builds a term worth `-Val(t, env)` in every
environment and simplifies: a literal becomes the negated literal, and a double negation cancels.
One line per simplifying `ensures`, with that clause's left-hand side as its test (R2). Fields are
read only behind their test (R1). The plain node `Neg(t)` comes last. The forall-env clause needs
no step (R3), but a wrong shortcut breaks it: the probe returns a variable without negating it.

| Experiment | Verifier |
|---|---|
| off W1 `if t.Lit? then Lit(-t.k) else` | ✗ postcondition `ensures t.Lit? ==> W1_MkNeg(t) == Lit(-t.k)` |
| off W1 `if t.Neg? then t.t else` | ✗ postcondition `ensures t.Neg? ==> W1_MkNeg(t) == t.t` |
| probe `if t.Ref? then t else` | ✗ postcondition `ensures forall env :: Val(W1_MkNeg(t), env) == -Val(t, env)` |

`MkAdd` is W1 for a binary node: three simplifying lines instead of two, and two tests can hold
at once (both constants, one of them `Const(0)`). There the clauses agree, so the order of the
lines does not matter.

## Traps

- **The semantic clause does not fix the shape.** `Add(a, b)` is worth `a + b` everywhere, so the
  stub already satisfies the first `ensures`. The three syntactic clauses fail on it, one error
  each, all pointing at `Add`.
- **Read a field only behind its test.** `if b.Const? then Const(a.n + b.n)` is rejected:
  "destructor 'n' can only be applied to datatype values constructed by 'Const'" at `a.n`. Test
  both sides: `a.Const? && b.Const?`.
- **"Is a constant" is not "is the constant 0".** `if b.Const? then a` breaks the semantic
  clause: `MkAdd(x, Const(5))` would be worth `x`, not `x + 5`. Test `b == Const(0)`, which checks
  the constructor and the field at once (R1).
- **Overlapping rules must agree.** `Const(3)` plus `Const(0)` meets both the two-constants rule
  and the zero rule. Here they give the same tree (`Const(3 + 0) == Const(3)`), so any order of the
  three lines verifies. A spec whose rules disagreed on an overlap would have no correct body.
- **No overflow in this topic.** Values are Dafny's unbounded `int`, so `Const(a.n + b.n)` is
  always the true sum.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| test which constructor built `e` | `e.Const?`, `e.Var?`, `e.Add?` | R1 |
| read a field | `e.n`, where `e.Const?` is known (`e.Const? && … e.n …`) | R1 |
| "`e` is exactly the constant 0" | `e == Const(0)` (= `e.Const? && e.n == 0`) | R1 |
| one result per simplification rule | `if P1 then r1 else if P2 then r2 else … else Add(a, b)` | R2, W1 |
| the branch a postcondition error points to | the expression it marks is the value that breaks the related `ensures` | R2 |
| "worth the same in every environment" | `ensures forall env :: Eval(F(a, b), env) == …` | R3 |
| use that fact at one environment | mention `Eval(F(a, b), e0)`; the forall is instantiated there | R3 |
| same value vs. same tree | `forall env :: Eval(x, env) == Eval(y, env)` vs. `x == y` | R3 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
