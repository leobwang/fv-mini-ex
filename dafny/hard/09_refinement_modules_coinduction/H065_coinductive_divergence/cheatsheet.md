# H065 · Diverging loops by coinduction: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** M112 and M115 (a `greatest predicate`, a `greatest lemma {:induction false}` that
calls itself at the next state), H003 (a lemma with a lexicographic `decreases`), and Dafny basics:
datatypes, `match`, functions, lemmas, `requires`/`ensures`, `var x :| P(x);`.
**New here:** a **fuel evaluator** (`Eval(c, x, f)`, where `f` bounds how many iterations any
single loop may run, and a `Seq` gives both of its parts the same `f`) and "halts" as an `exists`
over the fuel; **divergence as a greatest predicate** whose body has an
`exists` of a halting value; a greatest lemma that supplies that **witness**; an induction on
`(fuel, program)` that follows the evaluator; a **forall statement** over every witness; proving a
**negated** greatest predicate by induction; joining two runs at **one common fuel**; and a **case
split on an `exists`** inside a greatest lemma.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails); a probe that is a whole declaration lists its errors instead |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny H065` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related locations: the `ensures`, and "this proposition could not be proved" at `exists f: nat :: Eval(c, x, f) == Some(y)` in `Halts`) | a halting goal: no fuel was found, because no term `Eval(c, x, F)` is in the proof | `assert Eval(c, x, F) == Some(y);` at a concrete fuel `F` (R1) |
| assertion might not hold (at such an `assert Eval(…, F) == …`) | the fuel `F` is too small in some case (`None`), or the value is wrong | a larger fuel: one that is enough in every case (R1) |
| a postcondition could not be proved on this return path (+ related locations: the `ensures`, and "this proposition could not be proved" at the `\|\|` of the While case in `Diverges`'s body) | a greatest lemma for a loop: the guard holds, but neither side of the disjunction is shown | the halting fact at the next value and the recursive call there (R3) |
| a postcondition could not be proved on this return path, at a `case …` line or an `if` (+ related location: the `ensures` only) | an induction: that branch misses a call (an induction hypothesis, or the forall over the witnesses) | the call at the arguments the definition recurses on (R4, R6, W2) |
| cannot prove termination; try supplying a decreases clause (also: decreases expression at index 1 must be bounded below by 0) | a recursive call keeps the program and changes `x`, so the default measure `(c, x, f)` does not go down | `decreases f, c` between the signature and the `{` (R4) |
| possible violation of postcondition of forall statement | the body of a `forall z \| … ensures Q(z) { … }` does not prove `Q` for an arbitrary `z` | name the fuel with `:\|` and call the lemma that gives `Q` (R5), or bring in the term the context needs (R8) |
| a precondition for this call could not be proved (+ related location: the callee's `requires`) | a lemma is called where its `requires` is not known: a fuel fact about an arbitrary witness, or a "runs out of every fuel" fact | the alignment lemma first (`Agree`, R5), or a forall statement that proves the `requires` (R8) |

---

## Part 1 · `CountUp`

Statement: `While(true, Inc)` adds 1 while `x >= 0`, so from any `x >= 0` it never stops:
`Diverges(While(true, Inc), x)`. `Diverges` is a greatest predicate: a loop diverges if its guard
holds and either its body diverges, or its body halts at some `z` (`Halts(body, x, z)`, an `exists`
over the fuel) and the loop diverges from `z`.

### Halting needs a fuel witness

**R1 · `assert Run(p, x, F) == Just(y);` before an `exists f :: Run(p, x, f) == Just(y)` goal**
changes the **context**. The verifier never invents a fuel: it tries only terms already in the
proof. The assert puts the term `Run(p, x, F)` in, `Run` unfolds at the literal fuel `F`, and the
`exists` follows with `f = F`. Too little fuel gives `Nothing`, more than enough gives the same
result. So one fuel that is enough in every case covers a case split: in `R1_cases`, `x = 0` needs
no pass of the loop and `x = 1` needs one, so fuel 1 works for both and fuel 0 does not. The fuel is
**not a total budget**: it bounds the passes of any single loop, and `Then` gives both of its parts
the same fuel. In `R1_shared`, `Rep(Add(-1))` from 2, then `Add(2)`, then `Rep(Add(-1))` again runs
four passes in all, and stops with fuel 2 (the most passes one loop makes), not 4. Placeholders: the guide's language `Prog` (`Add(k)`, `Then(p, q)`,
`Rep(body)` = "while `x > 0`"), `Run`, `Stops` (its `Halts`).

| Experiment | Verifier |
|---|---|
| off R1 `assert Run(Then(Add(1), Add(1)), x, 0) == Just(x + 2);` | ✗ postcondition `ensures Stops(Then(Add(1), Add(1)), x, x + 2)` |
| probe `assert Run(Rep(Add(-1)), 2, 1) == Just(0);` | ✗ unknown |
| off R1 `assert Run(Rep(Add(-1)), 2, 2) == Just(0);` | ✗ postcondition `ensures Stops(Rep(Add(-1)), 2, 0)` |
| probe `assert Run(Rep(Add(-1)), x, 0) == Just(0);` | ✗ unknown |
| off R1 `assert Run(Rep(Add(-1)), x, 1) == Just(0);` | ✗ postcondition `ensures Stops(Rep(Add(-1)), x, 0)` |
| probe `assert Run(Then(Rep(Add(-1)), Then(Add(2), Rep(Add(-1)))), 2, 2) == Just(0);` | ✓ known |
| probe `assert Run(Then(Rep(Add(-1)), Then(Add(2), Rep(Add(-1)))), 2, 1) == Just(0);` | ✗ unknown |

Each `off` row also has the related location "this proposition could not be proved" at
`exists f: nat :: Run(p, x, f) == Just(y)` in `Stops`'s body: no fuel was found.

### Divergence as a greatest predicate

**R2 · `greatest predicate Spins(p, x)` with an `exists z :: Stops(…, z) && Spins(…, z)` in its
body** changes the **context** where it is known and the **goal** where it must be proved. It is
the greatest solution of its equation: `p` spins from `x` unless finitely many unfoldings show that
it stops. A known `Spins(Rep(b), x)` unfolds by itself to the guard `x > 0` and the disjunction. A
negated `Spins` is often known by unfolding alone: `Add` never spins, a `Rep` whose guard fails
does not, and neither does a `Then` of two `Add`s (each side of its body is `false` after one more
unfolding). A positive `Spins` is an infinite claim: not even `Spins(Rep(Add(1)), 1)` follows by
itself. Placeholders: `b: Prog`, `k x: int`.

| Experiment | Verifier |
|---|---|
| off R2 `requires Spins(Rep(b), x)` | ✗ postcondition `ensures x > 0` |
| probe `assert Spins(b, x) \|\| exists z :: Stops(b, x, z) && Spins(Rep(b), z);` | ✓ known |
| probe `assert !Spins(Add(k), x);` | ✓ known |
| probe `assert !Spins(Rep(Add(k)), 0);` | ✓ known |
| probe `assert !Spins(Then(Add(-1), Add(1)), x);` | ✓ known |
| probe `assert Spins(Rep(Add(1)), 1);` | ✗ unknown |

The last probe's related location is the `Rep` case of `Spins`'s body: the guard holds, the
disjunction is not shown. In the exercise the stub's error points to the `||` of the While case for
the same reason.

### Proving that a loop diverges

**R3 · `greatest lemma {:induction false} L(x) … { assert <body stops at z>; L(z); }`** changes the
**goal list**. As in M115, a greatest lemma proves the predicate up to a hidden depth, for every
depth at once. Unfolded once, the goal is the guard (the `requires`) and a disjunction: prove the
side `exists z :: Stops(b, x, z) && Spins(Rep(b), z)`. Its two halves come from two steps. The
body's halting fact at the next value `z` (R1's fuel witness, or a lemma that ensures it). And the
recursive call at `z`, which gives `Spins(Rep(b), z)` one level shallower. The `exists` then needs no
extra step: both facts contain the term `z` (`x + 3` here), and the verifier matches the `exists`'s
`z` to it. A call at the same `x` gives `Spins` at `x` again, not at `x + 3`. Without
`{:induction false}` Dafny tries the coinduction by itself and still fails here, because it never
invents the next value: the attribute is there to keep every such lemma honest. Placeholders:
`x: int`, `Rep(Add(3))`.

| Experiment | Verifier |
|---|---|
| off R3 `assert Run(Add(3), x, 0) == Just(x + 3);` | ✗ postcondition `ensures Spins(Rep(Add(3)), x)` |
| off R3 `R3_up(x + 3);` | ✗ postcondition `ensures Spins(Rep(Add(3)), x)` |
| probe `greatest lemma {:induction false} R3_same(x: int) requires x > 0 ensures Spins(Rep(Add(3)), x) { assert Run(Add(3), x, 0) == Just(x + 3); R3_same(x); }` | ✗ postcondition `R3_same(x); }` |
| probe `greatest lemma R3_auto(x: int) requires x > 0 ensures Spins(Rep(Add(3)), x) { assert Run(Add(3), x, 0) == Just(x + 3); }` | ✗ postcondition `greatest lemma R3_auto(x: int)` |

In the exercise the body is `Inc`, the next value is `x + 1`, and `Eval(Inc, x, 0)` is the fuel
witness: `Inc` needs no fuel at all.

## Part 2 · `Nested` (milestone `BodyHalts`)

Statement: `While(true, Seq(Dec, While(false, Inc)))` from `x >= 0`: each pass subtracts 1, and when
that makes the register `-1` the inner loop (guard `x < 0`) adds 1 back. So the register counts down
to 0 and stays there, and the loop never stops. `BodyHalts` says where one pass ends: at `x - 1`, or
at `0` when `x = 0`.

Nothing new to learn here: `BodyHalts` is R1 with a case split (one fuel that is enough for `x = 0`,
where the inner loop runs once, and for `x > 0`, where it does not run), and `Nested` is R3 with the
halting fact from a call of `BodyHalts`. W1 combines the two on another nested loop. At `x = 0` the
next value is `0` again: the call `Nested(0)` there is correct, because the loop really is back
where it started; a call `Nested(x)` for every `x` is not.

## Part 3 · `Exclusive` (milestones `Mono`, `Agree`)

Statement: if `c` stops from `x` with some fuel `f`, it does not diverge:
`Eval(c, x, f).Some? ==> !Diverges(c, x)`. `Mono`: more fuel never changes a result. `Agree`: two
fuels at which `c` stops give the same result.

### An induction that follows the evaluator

**R4 · `decreases f, p` on a lemma that follows `Run`'s recursion** changes the **goal list**:
every recursive call must lower `(fuel, program)` lexicographically, exactly as `Run`'s own calls
do. The body repeats `Run`'s case split and calls the lemma once at each place where `Run` calls
itself, at the same arguments. In a `Rep` whose guard holds that is fuel `f - 1`, for the body and
for the loop from the body's result. That last call keeps the program and changes `x`, so the
default measure, the parameters in order `(p, x, f)`, fails there. `Grows(p)`: every `Add` in `p`
adds `k >= 0`, and the lemma says a run of such a program never ends below where it started.
Placeholders: `p: Prog`, `x: int`, `f: nat`.

| Experiment | Verifier |
|---|---|
| off R4 `decreases f, p` | ✗ termination `R4_grows(p, Run(b, x, f - 1).v, f - 1);` |
| off R4 `R4_grows(p1, x, f);` | ✗ postcondition `ensures Run(p, x, f).v >= x` |
| off R4 `R4_grows(q, Run(p1, x, f).v, f);` | ✗ postcondition `ensures Run(p, x, f).v >= x` |
| off R4 `R4_grows(b, x, f - 1);` | ✗ postcondition `ensures Run(p, x, f).v >= x` |
| off R4 `R4_grows(p, Run(b, x, f - 1).v, f - 1);` | ✗ postcondition `ensures Run(p, x, f).v >= x` |
| probe `lemma R4_auto(p: Prog, x: int, f: nat) requires Grows(p) && Run(p, x, f).Just? ensures Run(p, x, f).v >= x decreases f, p { }` | ✓ known |

The postcondition errors point at the branch (`case Then(p1, q) =>` or `if x > 0 {`) whose call is
missing. `R4_auto` has no `{:induction false}`: Dafny's own induction supplies all four calls.
`Mono` is R4 on `Eval`; with `{:induction false}` on it, the four calls are yours. In the exercise, the same
`decreases f, c` goes on `Exclusive`, written after `// END SPEC` and before its `{`.

### Every witness, not just one

**R5 · `forall y | Stops(p, x, y) ensures Q(y) { var f: nat :| Run(p, x, f) == Just(y); … }`**
changes the **goal list**: it proves `Q` for every value `y` the program can stop at, one arbitrary
`y` at a time. Inside, `Stops(p, x, y)` is known (the first probe: it unfolds to its `exists`), and
the `:|` turns that `exists` into a fuel `f` that a lemma about `Run` can take. `RepEnd` (a guide
object): when a `Rep` stops, the register is `<= 0`. Placeholders: `b: Prog`, `x y: int`.

| Experiment | Verifier |
|---|---|
| probe `assert exists f: nat :: Run(Rep(b), x, f) == Just(y);` | ✓ known |
| off R5 `var f: nat :\| Run(Rep(b), x, f) == Just(y); RepEnd(b, x, f);` | ✗ forall postcondition `forall y \| Stops(Rep(b), x, y) ensures y <= 0 {` |

In the exercise, `!Diverges(Seq(c1, c2), x)` asks for `!Diverges(c2, z)` at **every** `z` with
`Halts(c1, x, z)`, not only at the value `Eval(c1, x, f)` gives. Inside the forall, `:|` names the
fuel `g` of `Halts(c1, x, z)`, and `Agree(c1, x, f, g)` makes `Eval(c1, x, f) == Some(z)`. Then
`Eval(Seq(c1, c2), x, f)`, known to be `Some` from the `requires`, unfolds to `Eval(c2, z, f)`, which
is the `requires` of the call `Exclusive(c2, z, f)`. No extra assert is needed for that last step.

### Proving that something does not diverge

**R6 · a negated greatest predicate `!Spins(p, x)` as a goal** changes the **goal**: `Spins(p, x)`
equals its body, so the goal is the negated body, every disjunct false, for every witness `z` of the
`exists`. When that needs `!Spins` somewhere else, the proof is an ordinary induction, not a greatest
lemma: "does not diverge" is a finite fact. The countdown loop from `x` needs `!Spins` from `x - 1`,
the induction hypothesis; the `z` of the `exists` is pinned to `x - 1` by unfolding `Stops(Add(-1),
x, z)`, with no step. Placeholders: `x: int`, `Rep(Add(-1))`.

| Experiment | Verifier |
|---|---|
| probe `assert !Spins(Rep(Add(-1)), x - 1);` | ✗ unknown |
| off R6 `R6_down(x - 1);` | ✗ postcondition `ensures !Spins(Rep(Add(-1)), x)` |
| probe `lemma R6_auto(x: int) ensures !Spins(Rep(Add(-1)), x) { }` | ✓ known |

`R6_auto` has no `{:induction false}` and verifies by Dafny's own induction; `Exclusive` does not
(it needs the forall of R5), so its attribute only stops partial help.

## Part 4 · `Adequate` (milestones `SeqHalts`, `LoopHalts`)

Statement: if `c` runs out of every fuel from `x`, it diverges:
`(forall f: nat :: Eval(c, x, f).None?) ==> Diverges(c, x)`. With `Exclusive`, `Diverges(c, x)`
holds exactly when no fuel is enough. `SeqHalts` and `LoopHalts` join two halting facts into one
halting run of a `Seq` or of one more loop iteration.

### One fuel for two runs

**R7 · `var m := if g <= h then h else g;` plus a monotonicity lemma at both runs** changes the
**context**: two runs that stop with their own fuels `g` and `h` stop with the same results at the
larger fuel `m`. That is how two halting facts become one run that contains both: after the
`DownMono` calls the verifier knows `Down(x1, m)` and `Down(x2, m)`, and these terms are the
witnesses for the `exists m`. The guide's object here is `Down(x, f)`, a countdown from `x` to 0 that
spends one unit of fuel per step, and `DownMono` (more fuel never changes its result), an induction
on `f`. The larger fuel is already enough, because in a `Seq` both parts get the same fuel
(`R1_shared`); the sum `g + h` also verifies, it is just more than needed. Placeholders: `x1 x2: int`, `g h: nat`.

| Experiment | Verifier |
|---|---|
| probe `assert Down(x1, m).Just?;` | ✗ unknown |
| off R7 `DownMono(x1, g, m);` | ✗ postcondition `ensures exists m: nat :: Down(x1, m).Just? && Down(x2, m).Just?` |
| off R7 `DownMono(x2, h, m);` | ✗ postcondition `ensures exists m: nat :: Down(x1, m).Just? && Down(x2, m).Just?` |

In the exercise, `SeqHalts` takes the two fuels from `Halts` with `:|` (R5), lifts both to `m` with
`Mono`, and asserts `Eval(Seq(c1, c2), x, m) == Some(y)` (R1). `LoopHalts` is the same at `m + 1`:
the extra unit pays for the iteration itself.

### Halts, or runs out of every fuel

**R8 · `if y :| Stops(p, x, y) { … } else { … }`** changes the **context** of each branch: in the
first, `y` is a value `p` stops at; in the second, no such value exists. Using the second fact at a
fuel `f` needs the term `Stops(p, x, <value>)`: if `Run(p, x, f)` were `Just`, its value would be a
`y` that the branch rules out, so assert `Stops` at that value inside a forall over `f`.
Placeholders: `p: Prog`, `x: int`.

| Experiment | Verifier |
|---|---|
| off R8 `if Run(p, x, f).Just? { assert Stops(p, x, Run(p, x, f).v); }` | ✗ forall postcondition `forall f: nat ensures Run(p, x, f).Nothing? {` |

In the exercise's `Seq` case: if `c1` halts at some `z`, then `c2` runs out of every fuel from `z`
(a forall over `f`: were `Eval(c2, z, f)` a `Some`, `SeqHalts` would give `Halts(Seq(c1, c2), x,
…)`). No assert is needed for the contradiction there: `Halts`'s `exists` gives a fuel `g` with the
term `Eval(c, x, g)`, and the `requires` `forall f :: Eval(c, x, f).None?` fires on it. Then the
recursive call at `(c2, z)`. If `c1` halts nowhere, R8's forall gives "runs out of every fuel" for
`c1` from `x`, then the recursive call at `(c1, x)`. In the `Inc` and `Dec` cases (and a loop whose
guard fails) the contradiction needs the term: `assert Eval(c, x, 0).Some?;` lets the `requires`
fire at fuel 0 (R1's principle).

## Worked combinations

**W1 · R1 + R3:** an outer loop whose body contains an inner loop. From `x = 1` or `x = 2`, the body
`Then(Rep(Add(-1)), Add(1))` counts down to 0 and adds 1, so it stops at 1. Fuel 2 is enough in both
cases (R1). The halting fact is a lemma of its own, `W1_body`; the greatest lemma calls it, then
calls itself at the value the body stops at, `1` (R3). From `x = 1` that is the same argument, which
is right there; a call at `x` is wrong when `x = 2` (the probe).

| Experiment | Verifier |
|---|---|
| off W1 `assert Run(Then(Rep(Add(-1)), Add(1)), x, 2) == Just(1);` | ✗ postcondition `ensures Stops(Then(Rep(Add(-1)), Add(1)), x, 1)` |
| off W1 `W1_body(x);` | ✗ postcondition `ensures Spins(Rep(Then(Rep(Add(-1)), Add(1))), x)` |
| off W1 `W1_spin(1);` | ✗ postcondition `ensures Spins(Rep(Then(Rep(Add(-1)), Add(1))), x)` |
| probe `greatest lemma {:induction false} W1_same(x: int) requires 1 <= x <= 2 ensures Spins(Rep(Then(Rep(Add(-1)), Add(1))), x) { W1_body(x); W1_same(x); }` | ✗ postcondition `W1_same(x); }` |

`Nested` with `BodyHalts` has W1's shape.

**W2 · R6 by structural induction, with a forall over the witnesses:** a program with no `Rep`
(`Flat(p)`) never spins. For `Then(p1, q)`, `!Spins` needs `!Spins(p1, x)` (the induction hypothesis
at `p1`) and `!Spins(q, z)` for every `z` where `p1` might stop: a forall statement whose body is one
call, `forall z { W2_flat(q, z); }`. A single call at `x` covers only `z = x` (the probe).

| Experiment | Verifier |
|---|---|
| off W2 `W2_flat(p1, x);` | ✗ postcondition `ensures !Spins(p, x)` |
| off W2 `forall z { W2_flat(q, z); }` | ✗ postcondition `ensures !Spins(p, x)` |
| probe `lemma {:induction false} W2_one(p: Prog, x: int) requires Flat(p) ensures !Spins(p, x) { match p case Add(_) => case Then(p1, q) => W2_one(p1, x); W2_one(q, x); }` | ✗ postcondition `W2_one(q, x); }` |

`Exclusive` is W2 with fuel: the induction runs on `(f, c)` (R4), and the forall over `z` needs the
fuel alignment of R5, because the induction hypothesis at `(c2, z, f)` requires `Eval(c2, z, f)` to
stop.

## Traps

- **`{:induction false}` on every lemma, milestones included.** Without it, Dafny's own induction
  proves lemmas like `R4_auto` and `R6_auto` with an empty body, so a milestone without the
  attribute may skip the very induction that `Exclusive` needs. The spec lemmas fail with empty
  bodies even without the attribute: `CountUp` because Dafny never invents the next value
  (`R3_auto`), `Exclusive` because of the forall over witnesses.
- **`Exclusive` needs `decreases f, c`.** Write it after `// END SPEC`, before the `{`. Without it
  the call for the loop from `z` fails twice: "cannot prove termination; try supplying a decreases
  clause" and "decreases expression at index 1 must be bounded below by 0".
- **Every witness, not only Eval's.** In `Exclusive`, a call at `Eval(c1, x, f).val` alone leaves
  "a postcondition could not be proved" at the `case Seq` line: `Diverges` could pick another `z`.
  Use a forall over `z`, and `Agree` inside it, or the inner call's `requires` fails.
- **Fuel is per loop, not a total.** `Eval` gives both halves of a `Seq` the same fuel, and the
  body and the rest of a loop both get `f - 1`, so the fuel bounds the iterations of any single
  loop. In `SeqHalts` the larger of the two fuels is already enough (the sum verifies too, it is
  just more than needed). `BodyHalts` with fuel 0 fails at `x = 0` ("assertion might not hold");
  fuel 1 covers both cases. `LoopHalts` needs `m + 1`, not `m` ("assertion might not hold").
- **The recursive call goes to the next value.** `CountUp(x)` instead of `CountUp(x + 1)` gives the
  same postcondition error as no call. `Nested(x - 1)` fails its `requires` at `x = 0`; the next
  value there is `0`.
- **The verifier tries only terms in the proof.** A halting goal needs `assert Eval(…, F) == …`
  (R1), and "runs out of every fuel" from "halts nowhere" needs `assert Halts(…, value)` (R8). In
  `Adequate`'s `Inc` case, `assert Eval(c, x, 0).Some?;` lets the `requires` fire.
- **`:|` in a greatest lemma is fine here.** `Adequate`'s `if z :| Halts(c1, x, z)` verifies: the
  recursive call's `requires` is a fact about `Eval`, proved by a forall statement, not a greatest
  predicate obtained from the `:|`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| prove "halts at `y`" (`exists f :: Eval(c, x, f) == Some(y)`) | `assert Eval(c, x, F) == Some(y);` with `F` enough in every case | R1 |
| what a known `Diverges(While(b, body), x)` gives | the guard and the disjunction, by unfolding once | R2 |
| prove a loop diverges | `greatest lemma {:induction false} L(x) … { <halting fact at z>; L(z); }` | R3 |
| a lemma that follows `Eval` | `decreases f, c`, the same `match`, a call at each recursive `Eval` | R4 |
| a fact for every halting value | `forall z \| Halts(c, x, z) ensures Q(z) { var g: nat :\| Eval(c, x, g) == Some(z); … }` | R5 |
| prove `!Diverges(c, x)` | an ordinary induction that refutes every disjunct of the body | R6, W2 |
| two runs at one fuel | `var m := if g <= h then h else g;` then `Mono` at both | R7 |
| halts, or runs out of every fuel | `if z :\| Halts(c, x, z) { … } else { … }` | R8 |
| "runs out of every fuel" from "halts nowhere" | `forall f: nat ensures Eval(c, x, f).None? { if Eval(c, x, f).Some? { assert Halts(c, x, Eval(c, x, f).val); } }` | R8 |
| a contradiction with `forall f :: Eval(c, x, f).None?` | `assert Eval(c, x, 0).Some?;` (when it stops at fuel 0) | R1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
