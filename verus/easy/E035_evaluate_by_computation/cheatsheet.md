# E035 · Evaluate by computation: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `spec fn` with `decreases`, `proof fn` with `requires`/`ensures`,
`assert`. E009 (*Unfold pow2 by hand*): a recursive spec fn unfolds only one level per call that
appears in a goal (its *fuel* is 1), so a concrete value takes a chain of asserts. **New here:**
`assert(F) by (compute);`, which evaluates a closed term with Verus's interpreter instead of
unfolding it in the SMT solver.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E035` checks that.
A failing `by (compute)` probe does not report an ordinary failed goal: the interpreter stops Verus
with one error and no `verification results` line. Those rows say `✗ unknown`, and the paragraph
above the table gives the error.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | the SMT solver unfolds a recursive spec fn one level per use, so it cannot reach a value such as `pow2(40)` | evaluate the clause with the interpreter: `assert(F) by (compute);` (R1) |
| assertion failed | a plain `assert(F);` gets the same single unfolding, so a deep value is not known | add `by (compute)` to it (R1) |
| ``expression simplifies to `a == b`, which evaluates to false`` | the interpreter computed the value and it differs from the one you wrote | fix the number (R1) |
| `assert_by_compute exceeded maximum recursion depth`, pointing into a spec fn's body | a recursive call has a variable argument (`fact(n)`), so evaluation never reaches the base case | assert the closed term (`fact(12)`) instead (R2) |

These interpreter errors end the run before the `verification results` line, so `./check` reports
`FAIL`, not `TODO`.

---

## Part 1 · `concrete_values`

Statement: `pow2(40) == 1099511627776` and `tri(100) == 5050`, where `pow2(n)` is `2^n`
(`pow2(0) == 1`, `pow2(n) == 2 * pow2(n - 1)`) and `tri(n)` is `0 + 1 + … + n`
(`tri(0) == 0`, `tri(n) == n + tri(n - 1)`).

### Evaluation by the interpreter

**R1 · `assert(F) by (compute);`** changes the **goal**: before the SMT solver sees `F`, Verus runs
its interpreter on it. The interpreter unfolds every call of a spec fn, as deep as needed, and does
the arithmetic; the solver gets what is left (for a true closed equation: `true`). Afterwards `F`
is known. A plain `assert(F);` gets one unfolding per call (E009), so `fact(20)` would need a chain
of 20 asserts. A wrong value does not fail quietly: Verus stops with ``expression simplifies to
`2432902008176640000 == 2432902008176640001`, which evaluates to false``. Placeholders: `fact(n)`,
the factorials `1, 1, 2, 6, 24, …` (`fact(n) == n * fact(n - 1)`).

| Experiment | Verifier |
|---|---|
| probe `assert(fact(20) == 2432902008176640000);` | ✗ unknown |
| probe `assert(fact(20) == 2432902008176640001) by (compute);` | ✗ unknown |
| off R1 `assert(fact(20) == 2432902008176640000) by (compute);` | ✗ postcondition `fact(20) == 2432902008176640000,` |

### Closed terms only

**R2 · `assert(F) by (compute);` on a closed term** `F` (no variables: only spec fns, literals and
arithmetic) changes the **goal** `F` to `true`, and `F` is known afterwards. The interpreter does
not read the context, so `n == 12` from the `requires` does not help it: `fact(n)` never reaches its base case, and Verus stops with `assert_by_compute exceeded
maximum recursion depth`. Evaluate the closed term `fact(12)` instead; the SMT solver then puts it
together with `n == 12` to prove the `ensures`. Placeholders: `fact`, `n: nat` with
`requires n == 12`.

| Experiment | Verifier |
|---|---|
| probe `assert(fact(n) == 479001600) by (compute);` | ✗ unknown |
| off R2 `assert(fact(12) == 479001600) by (compute);` | ✗ postcondition `fact(n) == 479001600,` |

The exercise's two clauses are already closed terms: each is one R1 line.

## Traps

- **The default fuel is 1** (E009: one unfolding per call in a goal). With an empty body both `ensures` clauses fail: the solver
  unfolds `pow2(40)` to `2 * pow2(39)` and stops there.
- **Assert the clause itself.** `by (compute)` proves exactly the `F` in front of it; a computed
  fact about a different term does not help the clause unless the solver can bridge the gap (R2).
- **The interpreter ignores `requires` and variables** (R2). Give it closed terms.
- **A wrong number is caught by the interpreter**, with ``expression simplifies to `a == b`, which
  evaluates to false``, and the run stops before the results line (R1).
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| the value of a recursive spec fn at a concrete argument | `assert(f(40) == v) by (compute);` | R1 |
| check a computed value | `by (compute)` stops with ``evaluates to false`` if `v` is wrong | R1 |
| a variable whose value is known | assert the closed term `f(12) == v` by (compute); SMT substitutes | R2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
