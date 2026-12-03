# E046 · Ghost predicate vs compiled code: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods with `ensures`, `if`, lemmas and lemma calls, `exists`, and the
integer operators `%` and `/` (for a positive divisor `d`, `n % d` is in `0 .. d - 1` and
`n == d * (n / d) + n % d`, also for negative `n`). **New here:** `ghost predicate`, the split
between ghost (specification-only) and compiled code, and supplying a witness for an `exists` goal.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny E046` checks that.

Breaking the ghost/compiled rule is a **resolution** error, reported before any verification, and it
stops Dafny from verifying anything in the file. So those lines are not probes: the entries quote
them, and the table below gives their messages.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | on some path, what the verifier knows at the end does not imply that `ensures` | the step that supplies the missing fact (here: a witness, R2) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |
| a call to a ghost predicate is allowed only in specification contexts (consider declaring the predicate without the 'ghost' keyword) | resolution error: compiled code (an assignment to a non-ghost variable, a compiled `if` guard, a return value) calls a ghost predicate | compute a compilable test instead, and relate it to the predicate in the `ensures` (R1) |
| assignment to non-ghost variable is not allowed in this context, because the statement is in a ghost context | resolution error: the statement sits under a ghost condition, e.g. `if IsEven(n) { b := true; }` | branch on a compilable test instead |
| ghost variables such as c are allowed only in specification contexts. c was inferred to be ghost based on its declaration or initialization. | resolution error: `var c := P(n);` with ghost `P` made `c` ghost, and compiled code then read `c` | the same: compute a compilable value |
| quantifiers in non-ghost contexts must be compilable, but Dafny's heuristics can't figure out how to produce or compile a bounded set of values for 'k' | resolution error: a non-ghost `predicate`/`function` quantifies over all `int`s | declare it `ghost` (it is a specification), or bound the quantifier |
| out-parameter 'b', which is subject to definite-assignment rules, might be uninitialized at this return point | some path never assigns `b` (the empty stub) | assign `b` on every path |

---

## Part 1 · `Even`

Statement: return `b`, true exactly when `n` is even, where "even" is the ghost predicate
`IsEven(n)`: `n == 2 * k` for some integer `k`.

### Ghost and compiled code

**R1 · `ghost predicate P(x) { … }` and compiled code.** A ghost predicate (likewise a
`ghost function`) exists only for the verifier and is erased before the program runs. Its body may
use what no program can run, such as `exists k :: …` over every `int`. It may appear in
specification contexts: `requires`, `ensures`, `assert`, `invariant`, lemmas, `ghost var`, and an
`if` whose branches contain only ghost code. Compiled code may not call it: `r := Mult3(n);` is the
resolution error "a call to a ghost predicate is allowed only in specification contexts". So a
method computes a test it can run, and its `ensures` (the **goal list**) ties that test to the ghost
predicate. Wherever the predicate is mentioned, the verifier unfolds it to its body.
Placeholders: `ghost predicate Mult3(n: int) { exists k :: n == 3 * k }`, the result `r`, which
starts as `false`, and `ensures Mult3(n) ==> r`.

| Experiment | Verifier |
|---|---|
| probe `assert Mult3(n) ==> r;` | ✗ unknown |
| off R1 `r := n % 3 == 0;` | ✗ postcondition `ensures Mult3(n) ==> r` |
| probe `ghost var g := Mult3(n);` | ✓ known |
| probe `if Mult3(n) { assert r; }` | ✓ known |
| probe `assert r ==> Mult3(n);` | ✗ unknown |

The first probe fails because `r` is still `false`, while some `n` (0, 3, -6, …) are multiples of
3. With the step, `Mult3(n) ==> r` verifies by itself: from `n == 3 * k` the verifier gets `n % 3 == 0`. A ghost
variable and a ghost `if` (only an `assert` inside) may mention `Mult3` in a compiled method. The
last probe is the other direction, `r ==> Mult3(n)`: still unknown, because it needs a witness (R2).

### A witness for `exists`

**R2 · `assert P(t);` for a goal `exists k :: P(k)`** changes the **goal**: the verifier does not
invent a value for `k`, so you name a term `t`. Proving `P(t)` is an ordinary goal, and afterwards
the **context** holds `P(t)`, from which `exists k :: P(k)` follows. Here `t = n / 3`, and
`n == 3 * (n / 3)` follows from `n % 3 == 0`. Placeholders: `n: int`, `requires n % 3 == 0`,
`ensures Mult3(n)`.

| Experiment | Verifier |
|---|---|
| probe `assert Mult3(n);` | ✗ unknown |
| off R2 `assert n == 3 * (n / 3);` | ✗ postcondition `ensures Mult3(n)` |

### Worked combinations

**W1 · R1 + R2:** the direction `r ==> Mult3(n)` in a compiled method, with a **lemma call** as
the ghost step. A lemma call inside a compiled method is ghost code: the compiler erases it, and
the verifier adds the lemma's `ensures` to the context. It sits under the compiled guard `if r`,
which is fine: ghost code may run under a compiled condition, not the other way round.
`var c := Mult3(n);` is accepted (Dafny infers that `c` is ghost), but a later `r := c;` is the
resolution error "ghost variables such as c are allowed only in specification contexts".

| Experiment | Verifier |
|---|---|
| off W1 `if r { R2_witness(n); }` | ✗ postcondition `ensures r ==> Mult3(n)` |
| probe `var c := Mult3(n);` | ✓ known |

The exercise combines them: a compilable test assigned to `b` (R1), and on the path where `b` is
true a witness for the `exists` inside `IsEven` (R2 inline, or a lemma call as in W1).

## Traps

- **A ghost predicate cannot be called from compiled code, not even in an `if` guard.**
  `b := IsEven(n);` and `if IsEven(n) { b := true; } else { b := false; }` are both resolution
  errors, and a resolution error stops all verification of the file.
- **`var c := IsEven(n);` is silently ghost.** The error only appears when compiled code reads `c`.
- **Dropping `ghost` is no way out.** A plain `predicate` whose body is `exists k :: n == 2 * k`
  fails with "quantifiers in non-ghost contexts must be compilable": `k` ranges over all integers.
- **Only one direction needs help.** With `b := n % 2 == 0;` alone the verifier proves
  `IsEven(n) ==> b`, but reports one postcondition error on `ensures b <==> IsEven(n)`, because
  `b ==> IsEven(n)` needs a witness (R2).
- **The checker cannot force the witness `assert`.** A compiled test that already contains the
  witness term, `b := n == 2 * (n / 2);`, verifies with no `assert`: the term `2 * (n / 2)` is in
  front of the verifier, so it gets `k = n / 2` for free. That is the same idea as R2, built into the
  test. The ghost/compiled split is forced: there is no way to call `IsEven` from the method body.
- **The empty stub** gives two errors: "out-parameter 'b' … might be uninitialized" and the
  postcondition error.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a specification-only predicate (unbounded `exists`/`forall`) | `ghost predicate P(n: int) { exists k :: … }` | R1 |
| use it in a compiled method | only in `ensures`/`requires`/`assert`/`invariant`, `ghost var`, ghost `if`, lemma calls | R1 |
| compute the same answer at run time | a compilable test, e.g. `r := n % 3 == 0;`, tied to `P` by `ensures b <==> P(n)` | R1 |
| prove `exists k :: P(k)` | `assert P(t);` with a concrete term `t` | R2 |
| a witness under a compiled condition | `if r { assert P(t); }` or `if r { L(n); }` (a lemma call is ghost) | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
