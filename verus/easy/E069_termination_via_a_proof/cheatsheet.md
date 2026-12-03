# E069 · Termination via a proof: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `spec fn` with `decreases`, `proof fn` with `requires`/`ensures`,
`assert`, calling a lemma (its `ensures` become known at the call), and
`assert(F) by (nonlinear_arith) requires A, B;` (prove `F` from `A, B` only, with reasoning about
`x * y` and `x / y` that Verus otherwise does not do). **New here:** `decreases e via f` with a
`#[via_fn]` proof fn `f`: a termination proof written as its own proof body.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E069` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| could not prove termination, pointing at a recursive call | the measure after `decreases` is not shown to be smaller at that call's arguments | a `via` proof fn whose body proves it (R1), or a fact the via fn is missing |
| requires not satisfied, pointing at a `requires` of an `assert .. by (nonlinear_arith)` | that fact is not known where the `assert` stands; in a via fn, nothing about the parameters is known at the top | put the `assert` inside an `if` that restates the branch (R1) |
| assertion failed | the asserted fact is not known there; `n / b < n` is not known without nonlinear reasoning | `by (nonlinear_arith)` with the facts it needs as `requires` |
| decreases_by/recommends_by function cannot have requires clauses (or ensures clauses), before any verification | a `#[via_fn]` proof fn has a contract | delete it; restate conditions with `if` inside the body |

A termination failure shows no ✔/✘ tree: the error just points at the call whose measure did not
shrink.

---

## Part 1 · `num_digits_decreases`

Statement: make the frozen `num_digits` pass Verus's termination check. `num_digits(n, b)` is the
number of digits of `n: nat` written in base `b: nat` (for `b >= 2`; it is 1 when `b < 2`): 1 when
`n < b`, otherwise one more than the digits of `n / b`. Its `decreases n via num_digits_decreases`
says the measure is `n` and the proof that it shrinks is the body of the proof fn
`num_digits_decreases`.

### A termination proof as a proof fn

**R1 · `decreases e via f` with `#[via_fn] proof fn f`** changes the **goal list**: the termination
goal of each recursive call (the measure `e` at the call's arguments is smaller than `e` at the
parameters) is no longer proved from the spec fn's body alone. It moves to the end of `f`'s body,
where it is proved with every fact `f`'s body established, under the condition of the branch that
makes the call. `f` takes the spec fn's parameters (same names and types) and may have no
`requires` or `ensures`, so its body starts knowing nothing about them: restate the branch with an
`if`, and prove the measure's decrease inside it. A plain `decreases n` on such a function fails
with "could not prove termination", because Verus does not see `n / b < n` for a variable `b`.
Placeholders: `digit_sum(n, b)`, the sum of the digits of `n` in base `b` (0 when `b < 2` or
`n == 0`, otherwise `n % b + digit_sum(n / b, b)`).

| Experiment | Verifier |
|---|---|
| probe `assert(b >= 2);` | ✗ unknown |
| probe `assert(n / b < n) by (nonlinear_arith) requires b >= 2, n > 0;` | ✗ unknown |
| probe `assert(n / b < n);` | ✗ unknown |
| off R1 `assert(n / b < n) by (nonlinear_arith) requires b >= 2, n > 0;` | ✗ termination `digit_sum(n / b, b)` |

The first probe, at the top of the via fn, shows that no branch condition is known there. The
second is the step moved above the `if`: Verus reports "requires not satisfied" twice, once for
each `requires`. The third is the step without `by (nonlinear_arith)`, inside the `if`: an
assertion failure. Without the step, the via fn proves nothing, and the error is the termination
failure on `digit_sum`'s recursive call, as if there were no `via` at all.

### Worked combinations

**W1 · R1 + a lemma call:** a via fn's body is an ordinary proof body, so a lemma proved elsewhere
can supply the fact. `steps_down(n, k)` recurses on `n * k / (k + 1)`, and the lemma
`shrink(n, k)` (requires `n > 0`) ensures `n * k / (k + 1) < n`: one call inside the restated
branch proves termination.

| Experiment | Verifier |
|---|---|
| off W1 `shrink(n, k);` | ✗ termination `steps_down(n * k / (k + 1), k)` |

The exercise needs only R1: an `if` that restates the recursive branch, and one
`assert .. by (nonlinear_arith)` inside it.

## Traps

- **The via fn knows nothing at the top** (R1). It has no `requires`, and Verus rejects one with
  "cannot have requires clauses". A nonlinear `assert` whose `requires` are the branch's facts must
  sit inside an `if` that restates that branch, or it fails with "requires not satisfied".
- **Restate the branch exactly.** The recursive call in `num_digits` is in the `else` of
  `if b < 2 || n < b`, so the branch condition is `!(b < 2 || n < b)`, which gives `b >= 2` and
  `n >= b`.
- **Division by a variable is nonlinear.** `n / b < n` is not known from `b >= 2` and `n >= b`
  without `by (nonlinear_arith)` (or a library lemma such as
  `vstd::arithmetic::div_mod::lemma_div_decreases(n as int, b as int)`, which also works here).
- **`decreases e when c` is a different tool.** It says the function is only meant for arguments
  where `c` holds, and Verus then checks termination only there (e.g.
  `decreases n - i when i <= n` for a count from `i` up to `n`). It does not replace a via fn: the
  frozen `num_digits` already recurses only when `b >= 2`, and the missing fact, `n / b < n`, still
  has to be proved somewhere.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| prove termination in a separate proof body | `decreases e via f` on the spec fn, then `#[via_fn] proof fn f(<same params>) { … }` | R1 |
| use the branch that makes the recursive call | `if <branch condition> { … }` in `f`'s body | R1 |
| show a quotient is smaller | `assert(n / b < n) by (nonlinear_arith) requires b >= 2, n > 0;` | R1 |
| supply the decrease from a lemma | a lemma call inside the `if` in `f` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
