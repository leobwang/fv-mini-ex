# H108 · Noninterference for a security type system: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas, `requires`/`ensures`, `if`, datatypes and `match`, ghost
functions; a hand-written induction with `{:induction false}` (M173); a two-run lemma proved by
induction from two related states (M179, which has no branches and so only explicit flows).
**New here:** structural induction on an expression tree by `match`; induction on a fuel-indexed
big-step semantics that returns an `Option`, with the intermediate state named by `.val`; which
measure Dafny uses when a lemma has no `decreases`; a confinement lemma (one run) used once per run
to close the two-run case where the runs take different branches.

**Symbols.** `Level`: `Low` (public) or `High` (secret). `Join(a, b)`: `High` if either is `High`.
`Flows(a, b)`: data at `a` may go to `b`, i.e. `a == Low || b == High`. `G: string -> Level` labels
every variable; a `Store` (`string -> int`) gives every variable a value; `Upd(s, x, v)` is `s`
with `x` set to `v`. `Eval(e, s)`: the value of expression `e` in `s` (`Lt` gives `1` or `0`).
`Lv(G, e)`: the `Join` of the labels of `e`'s variables, `Low` for a constant. `Exec(c, s, fuel)`:
`Some(t)` if `c` run from `s` finishes in `t` within the fuel, else `None`. Fuel is not a shared
budget: every `While` pass costs one unit and the body and the rest of that loop run with
`fuel - 1`, while both parts of a `Seq` (and an `If`'s branch) get the same fuel as the whole. `Typed(G, pc, c)`: `c` is well typed in a context
whose guards are at most `pc`; `x := e` needs `Flows(Join(pc, Lv(G, e)), G(x))`, and an `If`'s
branches or a `While`'s body are typed at `Join(pc, Lv(G, guard))`. `LowEq(G, s1, s2)`: the stores
agree on every `Low` variable. **Termination-insensitive**: only runs that both finish are
compared.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny H108` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related locations: the `ensures`, and inside `LowEq` the `forall`) | at that case (or `if`) the context does not give the two stores' agreement | the missing call: on a sub-term (R1), on a part or on the rest of the loop (R2), or Confine on a run (R4) |
| a precondition for this call could not be proved | the callee's `requires` is not known at these arguments | point at the related location: `Typed …` (a High guard handled like a Low one), the second run's `Exec … == Some(t2)` (the guard is not yet known equal in both runs), `LowEq …` (the middle stores are not yet known low-equivalent), `Lv(G, e) == Low` (EvalLow on a High assignment) |
| decreases clause might not decrease | the recursive call does not lower the `decreases` you wrote | drop it (the default works for the exercise) or use `decreases fuel, c` |
| cannot prove termination; try supplying a decreases clause (+ decreases expression at index 0 must be bounded below by 0) | the default measure (the parameters in order) does not go down: an `int` parameter that comes first changes | write `decreases` on what shrinks (R3) |
| destructor 'val' can only be applied to datatype values constructed by 'Some' | `.val` of an `Exec` that may be `None`, e.g. a loop body's run before the guard test, or run 2's body before `EvalLow` on a `Low` guard | name the middle store only inside the case where the whole run is known to finish |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `Noninterference`

Statement: a command typed at `pc = Low`, run with the same fuel from two stores that agree on the
`Low` variables, ends, if both runs finish, in two stores that agree on the `Low` variables. The
attacker chooses the `High` variables of both starts and reads the `Low` variables at the end, so
this says the secrets cannot influence what the attacker sees: neither by an assignment
(`l := h`, rejected by `Flows`) nor by a branch (`if h then l := 1 else l := 0`, rejected because
the branches are typed at `High`). The milestones `EvalLow`, `Confine` and `NIHigh` are optional.

### Structural induction on an expression

**R1 · `match t` with a call on each sub-term** changes the **context**. In each case the verifier
knows `t` is that constructor, so functions defined by `match` on `t` unfold one level (the probe),
and a call of the lemma on a sub-term adds its `ensures` there: the induction hypothesis. Sub-terms
are structurally smaller, so the default measure accepts the calls. `{:induction false}` turns off
Dafny's own induction, so the calls are the only hypotheses; without it Dafny would prove this
lemma, and the exercise's `EvalLow`, by itself. Placeholders: `Tm` (`Lit`, `Neg`, `Add`), `Val`,
`Flip` (negate every literal).

| Experiment | Verifier |
|---|---|
| off R1 `R1_Flip(u);` | ✗ postcondition `ensures Val(Flip(t)) == -Val(t)` |
| probe `assert Val(Flip(t)) == Val(Flip(a)) + Val(Flip(b));` | ✓ known |
| off R1 `R1_Flip(a);` | ✗ postcondition `ensures Val(Flip(t)) == -Val(t)` |
| off R1 `R1_Flip(b);` | ✗ postcondition `ensures Val(Flip(t)) == -Val(t)` |

### The middle state of a run

**R2 · the middle state `Go(a, x, fuel).get`** changes the **context**. A run of `Both(a, b)` that
finishes (`== Just(y)`) tells the verifier that the first part finished (the probe) and that the
second part ran from its result. A call on each part, the second from that result, chains the two
facts. A loop pass is the same with the body and the rest of the loop, both at `fuel - 1`. In the
exercise the option type is `Option` with field `val`, and `Exec`'s `Seq` and `While` cases are
written with `match`; the verifier knows the same facts. Placeholders: `Task` (`Idle`, `Bump(k)`,
`Both(a, b)`, `Loop(a)`: repeat `a` while `x < 10`), `Go(t, x, fuel): Maybe<int>`, `Up(t)` (every
bump adds at least `0`).

| Experiment | Verifier |
|---|---|
| probe `assert Go(a, x, fuel).Just?;` | ✓ known |
| off R2 `R2_Grow(a, x, fuel, Go(a, x, fuel).get);` | ✗ postcondition `ensures x <= y` |
| off R2 `R2_Grow(b, Go(a, x, fuel).get, fuel, y);` | ✗ postcondition `ensures x <= y` |
| off R2 `R2_Grow(a, x, fuel - 1, Go(a, x, fuel - 1).get);` | ✗ postcondition `ensures x <= y` |
| off R2 `R2_Grow(t, Go(a, x, fuel - 1).get, fuel - 1, y);` | ✗ postcondition `ensures x <= y` |

### Termination of the induction

**R3 · `decreases n`** changes the **goal list**: every recursive call must lower `n`. With no
`decreases`, Dafny uses the parameters in order, compared lexicographically; in `R3_Climb` that
starts with `x`, which the call raises. **Function-typed parameters are left out of that default**
(the probe lemma changes `f` and needs no `decreases`). That is why the guide's `R2_Grow`, whose
counter `x` changes, needs `decreases fuel, t`, while the exercise's `Confine` and `Noninterference`
need none: their stores and `G` are functions, so the default is the command, then the fuel. A
loop's rest keeps the command and lowers the fuel; a part keeps the fuel and is a smaller command.
Placeholders: `Climb(x, n)` (add `1`, `n` times).

| Experiment | Verifier |
|---|---|
| off R3 `decreases n` | ✗ termination `R3_Climb(x + 1, n - 1);` |
| probe `lemma R3_Fn(f: int -> int, n: nat) ensures true { if n > 0 { R3_Fn(z => f(z) + 1, n - 1); } }` | ✓ known |

### One-run facts for two runs

**R4 · a one-run lemma called once per run** changes the **context**: each call adds its
`ensures` for that run, and the verifier chains them with the `requires` by itself (here
`x0 <= x1 <= y1`). Before the second call nothing is known about run 2 (the probe). In the
exercise `NIHigh` is this, with `Confine` as the one-run lemma and `LowEq` chained instead of
`<=`. Placeholders: R2's `R2_Grow`, three starts `x0 <= x1`, `x0 <= x2`.

| Experiment | Verifier |
|---|---|
| off R4 `R2_Grow(t, x1, fuel, y1);` | ✗ postcondition `ensures x0 <= y1 && x0 <= y2` |
| probe `assert x0 <= y2;` | ✗ unknown |
| off R4 `R2_Grow(t, x2, fuel, y2);` | ✗ postcondition `ensures x0 <= y1 && x0 <= y2` |

### Worked combination

**W1 · R1 + R2 + R3 + R4:** two runs of a task from starts of equal parity. `Even(t)`: every bump
adds an even number; `Ok(t)`: every `Loop` has an `Even` body. A `Loop`'s number of passes depends
on `x`, so the two runs may pass it a different number of times, and then no call of the two-run
lemma relates them. **Keep** (one run, the confinement lemma): an `Even` task keeps the parity of
`x`; R2's induction, with R3's `decreases`. **Same** (two runs): `match t` (R1); `Both`: name the
two middle states, one per run, and call `Same` on each part (R2); `Loop`: the whole loop is
`Even` (the probe), so `Keep` on each run (R4).

| Experiment | Verifier |
|---|---|
| off W1 `W1_Keep(a, x, fuel, Go(a, x, fuel).get);` | ✗ postcondition `ensures x % 2 == y % 2` |
| off W1 `W1_Keep(b, Go(a, x, fuel).get, fuel, y);` | ✗ postcondition `ensures x % 2 == y % 2` |
| off W1 `W1_Keep(a, x, fuel - 1, Go(a, x, fuel - 1).get);` | ✗ postcondition `ensures x % 2 == y % 2` |
| off W1 `W1_Keep(t, Go(a, x, fuel - 1).get, fuel - 1, y);` | ✗ postcondition `ensures x % 2 == y % 2` |
| off W1 `W1_Same(a, x1, x2, fuel, m1, m2);` | ✗ precondition `requires Ok(t) && x1 % 2 == x2 % 2` |
| off W1 `W1_Same(b, m1, m2, fuel, y1, y2);` | ✗ postcondition `ensures y1 % 2 == y2 % 2` |
| probe `assert Even(t);` | ✓ known |
| off W1 `W1_Keep(t, x1, fuel, y1);` | ✗ postcondition `ensures y1 % 2 == y2 % 2` |
| off W1 `W1_Keep(t, x2, fuel, y2);` | ✗ postcondition `ensures y1 % 2 == y2 % 2` |

The exercise is W1 with one change: a guard's level is not fixed by the construct (every `Loop`
"secret", no branches) but computed by `Lv`. So `If` and `While` each have two cases. Under a
`High` guard the runs may diverge, and the whole command is typed at `High` (the verifier sees
that by itself, as W1's probe sees `Even(t)`): `NIHigh`, which is `Keep` on each run. Under a
`Low` guard the runs move in lockstep once `EvalLow` (R1) shows the guard has one value in both;
that call must come before the recursive calls. Assignments add the explicit flows: `EvalLow` on
the right-hand side when the target is `Low`.

## Traps

- **No induction hypothesis relates two runs that took different branches.** Recursing on the
  branches under a `High` guard, as under a `Low` one, gives "a precondition for this call could
  not be proved" at the first recursive call, several times, with the related location
  `requires Typed(G, Low, c) …` and a proposition inside `Typed`: the branches are typed at
  `High`, not `Low`. (In an `If` one more copy points at the second run's `Exec`; in a `While`
  the middle-store line also gets the destructor error.) Use confinement on each run (W1's `Keep`, the milestones `Confine` and
  `NIHigh`).
- **Test the guard's level first, then call `EvalLow` before the recursive calls.** In an `If`,
  without `EvalLow` or with it after the calls, both calls fail their `requires` about the second
  run's `Exec`: the verifier does not know that run 2 takes the same branch. In a `While` the
  errors differ: the line naming the two middle stores gets "destructor 'val' can only be
  applied …" (run 2 is not known to pass the loop again), only the call on the rest of the loop
  fails the `Exec` requires, and without `EvalLow` at all the `if` on the guard also gets the
  postcondition error (run 1 may stop at the guard while run 2 passes the loop again).
- **`EvalLow` on an assignment only when the target is `Low`.** Unconditionally, its
  `requires Lv(G, e) == Low` fails: a `High` target may receive a `High` expression. A `High`
  target needs no step at all.
- **Name a middle store only where the run is known to finish.** `Exec(body, s, fuel - 1).val`
  before the guard test gives "destructor 'val' can only be applied to datatype values
  constructed by 'Some'" (and, with `fuel - 1` at `fuel == 0`, a `nat` subset error).
- **In `Confine`, call it on the branch the guard picks, not on both.** Both calls give
  "a precondition for this call could not be proved": run `c1` from `s` finishing in `t` is not
  known when the guard is `0`.
- **Write no `decreases`, or `decreases fuel, c`.** `decreases c` fails at the call on the rest
  of the loop (same command), `decreases fuel` at the calls on `Seq`'s first part and on the `If`'s
  branches (same fuel), both with
  "decreases clause might not decrease". `Noninterference`'s signature is frozen without one;
  the default measure is enough because function-typed parameters are left out of it (R3).
- **`{:induction false}` sits on `EvalLow` only.** Dafny would prove `EvalLow` by itself, so the
  attribute makes it a hole. `Confine` and `Noninterference` fail with empty bodies either way:
  Dafny's automatic induction does not find the middle stores. (The guide's lemmas carry the
  attribute because on a plain `int` counter it would supply some of their calls.)
- **Termination-insensitive means equal fuel and both runs finished.** Do not try to show that run
  2 finishes when run 1 does: a `While` under a `High` guard can loop in one run and stop in the
  other.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| structural induction on a tree | `match t` and one call per sub-term, under `{:induction false}` | R1 |
| the state after the first part of a finished run | `F(a, x, fuel).val` (`.get` in the guide); known to exist when the whole run finished | R2 |
| induction on a fuel-indexed semantics | calls on the parts (same fuel) and on the loop's body and rest (`fuel - 1`) | R2 |
| a termination measure | none if the changing parameters are functions; else `decreases fuel, c` | R3 |
| a two-run fact from a one-run lemma | call the lemma once per run; the verifier chains the results | R4 |
| two runs that may diverge (secret guard) | confinement on each run, for the whole command | W1 |
| two runs in lockstep (public guard) | show the guard is equal in both runs first, then recurse | W1 |
| an explicit flow `x := e` | the expression lemma, only when `x` is `Low` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
