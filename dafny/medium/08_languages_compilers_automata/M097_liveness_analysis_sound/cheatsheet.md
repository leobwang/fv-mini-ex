# M097 · Liveness analysis is sound: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: datatypes, functions defined by `match`, lemmas with
`requires`/`ensures`, sequences and slices `s[1..]`, sets with `{k}`, `+` (union), `-`
(difference) and `in`; calling a lemma (its `requires` becomes a goal, its `ensures` a known
fact); structural induction under `{:induction false}` (E100, whose `EvalAgree` the exercise
calls). **New here:** induction on a sequence with the recursive call at new states, a two-run
(relational) property, using a `forall` hypothesis at a new point by mentioning a term, and the
`forall` statement.

**Words.** A **straight-line program** is a sequence of assignments `x := e` with no branches or
loops; `Run(code, s)` runs it from the front. A variable is **live** before a program point when
its current value can still affect what we care about afterwards (the variables in `out`).
**Liveness analysis** computes, backwards, a set of variables that over-approximates the live
ones: for `x := e` followed by `rest`, it is what `rest` needs, minus `x` (the assignment
**kills** `x`: its old value is overwritten) plus `FV(e)` (the assignment **uses** the variables
of `e`). The analysis is **sound** when that set really is enough: two runs that start in states
agreeing on it end in states agreeing on `out`. A **two-run** or **relational** property relates
two executions of the same code, here from two different start states. **The modeling rules:**
values are unbounded `int` (no overflow), variables are a fixed enumeration `Var` read and
written through `Get`/`Upd` on a record `State`, and nothing in this language can fail at run
time.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M097` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`, and "this proposition could not be proved" at `Agree`'s `forall`) | on that path (the body's opening brace, or `if \|code\| > 0 {`) the context does not give agreement on every variable of the set | the recursive call (R1), at the right states |
| a precondition for this call could not be proved (+ related locations: `LiveSound`'s `requires` and `Agree`'s `forall`) | at the recursive call, the new states are not known to agree on `Live(code[1..], out)` | prove that first, with a `forall` statement (R3) |
| possible violation of postcondition of forall statement | the body of a `forall` statement does not prove its `ensures` for an arbitrary variable | the case split with the mention (R2), and the `EvalAgree` call for the assigned variable |
| assertion might not hold | the asserted fact is not known there (or is false: `x` need not be live before `x := e`) | guard it with the case it holds in, `if v != x { … }` |
| cannot prove termination; try supplying a decreases clause | the lemma calls itself on `code` instead of `code[1..]` | call it on the rest of the program |

---

## Part 1 · `LiveSound`

Statement: `requires Agree(s1, s2, Live(code, out))`, `ensures Agree(Run(code, s1), Run(code,
s2), out)`: if two start states agree on every variable that liveness says is live before
`code`, they agree on every variable of `out` after it. `Run` and `Live` both peel off
`code[0]`, so the proof is an induction on `code`. The lemma carries `{:induction false}`, so
the induction hypothesis is exactly the recursive call you write. `EvalAgree(e, s1, s2)` (E100)
is given, proved: two states that agree on `FV(e)` give `e` the same value.

### The induction

**R1 · induction on a sequence, with the recursive call at new arguments** changes the
**context**: the call adds the lemma's `ensures` for `ops[1..]` at the arguments you pass. A
function that runs a sequence from the front (`Exec` in the guide, `Run` in the exercise)
continues with the rest **from the state after the first element**, so that is where the
hypothesis is needed: at `Wr(m, ops[0].k, ops[0].n)`, not at `m`. The lemma holds for every value
of its parameters, so the call may pick any state. Its `requires` at the new arguments is a
goal at the call. Inside `if |ops| > 0` the function unfolds one level by itself (first probe).
The second probe is the same lemma with the call at the old box: it fails. Placeholders: a box
`m` of three slots `A`, `B`, `C`, read with `Rd(m, k)` and written with `Wr(m, k, n)`; ops
`Put(k, n)` run by `Exec(ops, m)`; `Written(ops)`, the slots some op writes; `R1_Keep`: a slot
no op writes keeps its value.

| Experiment | Verifier |
|---|---|
| probe `assert Exec(ops, m) == Exec(ops[1..], Wr(m, ops[0].k, ops[0].n));` | ✓ known |
| off R1 `R1_Keep(ops[1..], Wr(m, ops[0].k, ops[0].n), j);` | ✗ postcondition `ensures Rd(Exec(ops, m), j) == Rd(m, j)` |
| probe `lemma {:induction false} R1_Bad(ops: seq<Op>, m: Box, j: Slot) requires j !in Written(ops) ensures Rd(Exec(ops, m), j) == Rd(m, j) { if \|ops\| > 0 { R1_Bad(ops[1..], m, j); } }` | ✗ postcondition `ensures Rd(Exec(ops, m), j) == Rd(m, j)` |

In the exercise the two states after `x := e` are `t1 = Upd(s1, x, Eval(e, s1))` and `t2` the
same from `s2`, and the call is `LiveSound(code[1..], out, t1, t2)`. Its `requires`,
`Agree(t1, t2, Live(code[1..], out))`, is the real work: R2 and R3.

### Using the hypothesis at a new variable

**R2 · mentioning a term** changes the **context**. A `forall` fact (the body of a `requires`
predicate such as `Same(m1, m2, S - {j})`, or `Agree(s1, s2, Live(code, out))`) is used only at
terms already in the proof that match its trigger: here `k in S - {j}` or `Rd(m1, k)`. A goal
about `Rd(Wr(m1, j, n), k)` is evaluated by cases on `j` and `k` by itself (second probe: no
frame lemma about `Rd`/`Wr` is needed), but that never produces either trigger term, so the
hypothesis stays unused (first probe). The step asserts the membership for `k != j`; for
`k == j` both sides are `n`. Asserting the fact you want, `Rd(m1, k) == Rd(m2, k)`, mentions a
trigger term as well and works too (third probe). Placeholders: boxes `m1 m2`, a slot set `S`, a
written slot `j` with value `n`, a slot `k in S`.

| Experiment | Verifier |
|---|---|
| probe `assert Rd(Wr(m1, j, n), k) == Rd(Wr(m2, j, n), k);` | ✗ unknown |
| probe `assert Rd(Wr(m1, j, n), k) == Rd(m1, k) \|\| k == j;` | ✓ known |
| probe `assert k != j ==> Rd(m1, k) == Rd(m2, k);` | ✓ known |
| off R2 `if k != j { assert k in S - {j}; }` | ✗ postcondition `ensures Rd(Wr(m1, j, n), k) == Rd(Wr(m2, j, n), k)` |

Which set is which. The hypothesis covers a set that **contains** every member you need, and
the goal is about a member you got from another set. In R2 the `requires` covers `S - {j}`, and
the goal is about a `k` known only as `k in S`; for `k != j` that `k` is in `S - {j}`, but the
verifier does not build the term `k in S - {j}` by itself. In the exercise the `requires`
covers `Live(code, out)`, which contains `Live(code[1..], out) - {x}`; the `forall` gives a `v`
known only as `v in Live(code[1..], out)`, and for `v != x` the term `v in Live(code, out)`
has to be mentioned: `if v != x { assert v in Live(code, out); }`.

### Proving agreement on a whole set

**R3 · `forall k | R(k) ensures Q(k) { … }`** (a `forall` statement) changes the **context**: it
proves `Q(k)` for an arbitrary `k` with `R(k)`, using its body, and afterwards
`forall k :: R(k) ==> Q(k)` is known. That is the body of an agreement predicate, so
`Same(w1, w2, S)` (in the exercise `Agree(t1, t2, Live(code[1..], out))`) follows. The verifier
cannot prove such a quantified goal alone when each instance needs a step (the probe). The body
may call a lemma at `k` (here R2's) or hold the steps inline (W1, and the exercise).
Placeholders: as R2, with `w1 = Wr(m1, j, n)`, `w2 = Wr(m2, j, n)`.

| Experiment | Verifier |
|---|---|
| probe `assert Same(w1, w2, S);` | ✗ unknown |
| off R3 `forall k \| k in S ensures Rd(w1, k) == Rd(w2, k) { R2_Use(m1, m2, S, j, n, k); }` | ✗ postcondition `ensures Same(Wr(m1, j, n), Wr(m2, j, n), S)` |

### Worked combinations

**W1 · R1 + R2 + R3:** the guide's own backward analysis is sound. `Need(ops, S)` is what must
agree before `ops` for the boxes to agree on `S` after them: what the rest needs, minus the slot
`Put(k, n)` writes (a constant overwrites it). `W1_NeedSound`: boxes that agree on
`Need(ops, S)` agree on `S` after `ops`. The recursive call is at the boxes after `ops[0]` (R1).
Its `requires` comes from a `forall` statement (R3) over `Need(ops[1..], S)`, whose body mentions
`k in Need(ops, S)` for every slot other than the written one (R2). The written slot holds the
same constant in both boxes.

| Experiment | Verifier |
|---|---|
| off W1 `if k != j { assert k in Need(ops, S); }` | ✗ forall postcondition `forall k \| k in Need(ops[1..], S) ensures Rd(w1, k) == Rd(w2, k) {` |
| off W1 `W1_NeedSound(ops[1..], S, w1, w2);` | ✗ postcondition `ensures Same(Exec(ops, m1), Exec(ops, m2), S)` |

The exercise adds one ingredient. `x := e` writes a value **computed from the state**, so the
two runs write equal values only when `s1` and `s2` agree on `FV(e)`. Call
`EvalAgree(e, s1, s2)` before the `forall`: its `requires` holds by itself (`Live(code, out)`
contains `FV(e)`, and the goal mentions `Get(s1, v)`), and its `ensures`,
`Eval(e, s1) == Eval(e, s2)`, settles the case `v == x`. That is also why `Live` adds `FV(e)`
while W1's `Need` adds nothing.

## Traps

- **`{:induction false}` on `LiveSound`.** The attribute switches off Dafny's own induction, so
  the only induction hypothesis is the recursive call you write. Here the automatic induction
  would not have found the proof either (the empty body fails without the attribute too), so a
  helper lemma does not skip the exercise, but its recursive calls still have to be written.
- **The hypothesis at the new states.** `LiveSound(code[1..], out, s1, s2)` type-checks but gives
  two errors: the postcondition at `if |code| > 0 {` (the rest runs from `t1`, `t2`, not from
  `s1`, `s2`) and the precondition at the call. The lemma is for every pair of states; use that.
- **Agreement on `x` comes from `EvalAgree`, on every other variable from `v != x`.** Without the
  `EvalAgree` call, the `forall` statement fails ("possible violation of postcondition of forall
  statement"). Without the mention, it fails the same way.
- **`assert v in Live(code, out);` needs its guard.** The assigned variable `x` is in
  `Live(code[1..], out)` when `rest` uses it, but it need not be live before `x := e` (it is
  killed); unguarded, the assert fails with "assertion might not hold".
- **No frame lemma is needed.** `Get(Upd(s, x, n), v)` is evaluated by cases on `x` and `v` by
  itself (R2's second probe); what is missing is the term that fires the hypothesis (R2).
- **Call the lemma on `code[1..]`.** A call on `code` itself is "cannot prove termination".
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| induct on a program | `if \|code\| > 0 { … LiveSound(code[1..], out, t1, t2); }` | R1 |
| the states after `x := e` | `var t1, t2 := Upd(s1, x, Eval(e, s1)), Upd(s2, x, Eval(e, s2));` | R1 |
| `Run(code, s)` one step | nothing: inside `if \|code\| > 0` it unfolds by itself | R1 |
| the new value agrees | `EvalAgree(e, s1, s2);` (before the `forall`) | prose after W1 (E100) |
| use a `forall` hypothesis at `v` | mention a trigger term, guarded: `if v != x { assert v in Live(code, out); }` | R2 |
| agreement on a whole set | `forall v \| v in L ensures Get(t1, v) == Get(t2, v) { … }` | R3 |
| a killed variable | case split `if v != x { … }`; `x` itself is the `EvalAgree` case | R2, W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
