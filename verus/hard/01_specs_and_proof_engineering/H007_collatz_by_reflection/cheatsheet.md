# H007 · Collatz below 1000 by reflection: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `spec fn` with `decreases`, `proof fn` with `requires`/`ensures`,
`assert`, a lemma call; induction with a `proof fn` that calls itself (M005); E070:
`assert(F) by (compute_only);` evaluates a closed term (no free variables) with Verus's
interpreter instead of the SMT solver. **New here:** proof by reflection (a checker spec fn, one
evaluation, a soundness lemma, a bridge to the forall); the interpreter's recursion depth limit
and a divide-and-conquer checker that stays under it; why compute never proves a forall.

**Reflection** in one sentence: to prove `∀ n ∈ [lo, hi). P(n)` for concrete `lo, hi`, write a
boolean spec fn `check(lo, hi)` that tests `P` on every value of the range, let the interpreter
evaluate the closed term `check(lo, hi)` to `true`, and prove once, by induction, that
`check(lo, hi) == true` implies `P(n)` for each `n` in the range.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H007` checks that.
A failing `by (compute_only)` probe does not report an ordinary failed goal: the interpreter stops
Verus with one error and no `verification results` line. Those rows say `✗ unknown`, and the
paragraph above the table gives the error.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied on `check(1, 1001)` (or `all_lin(0, 100, 7)`) | the SMT solver unfolds the checker one level and stops; it never evaluates a closed term all the way | `assert(check(1, 1001)) by (compute_only);` (R1) |
| `assert_by_compute_only failed to simplify down to true. Instead got: (forall \|n\| …)` | `compute_only` was asked to prove a forall: it unrolls the body for a symbolic `n` and cannot decide it | reflect: a checker on the closed range plus a soundness lemma (R1–R4) |
| no answer after 90 s on `by (compute_only)` / `by (compute)` of the forall goal | the same, on `reaches_one(n, 178)`: two branches per step, 178 steps deep | stop it; never put `compute` on a forall |
| `assert_by_compute exceeded maximum recursion depth`, pointing into the checker | the interpreter nests one call per recursive call; a checker that peels one value per call, or a split checker with no one-element case, goes too deep | split the range in halves and keep the case `hi - lo == 1` (R2) |
| ``expression simplifies to false`` | the interpreter finished and the checker is false: some value fails | fix the range or the fuel |
| precondition not satisfied on `requires check(lo, hi)` at a soundness call | the evaluation fact is not known at the call | call the lemma that evaluates the checker first (W1) |
| assertion failed on the `#[trigger]` term of an `assert forall … implies … by { }` | the block does not prove the property for its arbitrary `n` | call the soundness lemma at that `n` inside the block (R4) |
| postcondition not satisfied on the soundness lemma's `ensures` | an induction step is missing: `n` lies in a part of the range the proof did not recurse into | one recursive call per part of the range, on the part containing `n` (R3) |
| recursive function must have a decreases clause | the soundness lemma calls itself without `decreases`; nothing is verified | `decreases hi - lo,` after its `ensures` (R3) |
| a ✔/✘ tree under the error, with `clip(nat, 0 + 1)` | Verus writes the cast `(x + 1) as nat` (and the `nat` result of `+`) as `clip(nat, …)` | read it as the plain number |

These interpreter errors end the run before the `verification results` line, so `./check` reports
FAIL for them, not TODO.

---

## Part 1 · `lemma_reaches_one_below_1000`

Statement: `forall|n: nat| 1 <= n <= 1000 ==> reaches_one(n, 178)`. `next(n)` is one Collatz step
(`n / 2` for even `n`, `3n + 1` for odd `n`), and `reaches_one(n, fuel)` says that at most `fuel`
steps take `n` to 1. This part also plans the three milestones at the end of `problem.rs`:
`check`, `lemma_check_true` and `lemma_check_sound`.

### Evaluating a closed checker term

**R1 · `assert(F) by (compute_only);` on a closed term** changes the **goal**: Verus's interpreter
evaluates `F` call by call down to `true`, and the SMT solver never sees it. A checker call with
concrete arguments, `all_lin(0, 100, 7)`, is closed, so it evaluates. The SMT solver alone unfolds
the definition one level and cannot finish (first probe). A forall is not a closed term: the
interpreter does not try `n = 0, 1, 2, 3` one by one; it unrolls the body for a symbolic `n` and
stops with "failed to simplify down to true" (second probe). With `halves(n, 3)` that error comes at
once. With the exercise's `reaches_one(n, 178)`, each step has two branches, and the same attempt
runs past 90 s without an answer: never write it. Placeholders: `halves(n, k)`, "halving `n`
reaches 0 within `k` steps" (so `n < 2^k`), and the linear checker `all_lin(lo, hi, k)`, which
tests `halves(lo, k)` and recurses on `[lo + 1, hi)`.

| Experiment | Verifier |
|---|---|
| probe `assert(all_lin(0, 100, 7));` | ✗ unknown |
| probe `assert(forall\|n: nat\| n < 4 ==> #[trigger] halves(n, 3)) by (compute_only);` | ✗ unknown |
| off R1 `assert(all_lin(0, 100, 7)) by (compute_only);` | ✗ postcondition `all_lin(0, 100, 7),` · ✘ `all_lin(clip(nat, 0 + 1), 100, 7)` |

The second probe's error is `assert_by_compute_only failed to simplify down to true. Instead got:
(forall |n| (n < 4 ==> if n == 0 { true } else { … }))`: the forall is still there.

### Staying under the recursion depth limit

**R2 · a checker that splits its range** changes how deep the interpreter recurses, and so whether
the **goal** of R1 can be evaluated at all. The interpreter nests one call per recursive call that
is still open. `all_lin` keeps one open call per value, so `all_lin(0, 3000, 12)` stops Verus with
`assert_by_compute exceeded maximum recursion depth` (measured; Verus stops, so it is not a probe).
`all_split(lo, hi, k)` tests both halves `[lo, mid)` and `[mid, hi)` with `mid = (lo + hi) / 2`,
about `log2(hi - lo)` calls deep, and evaluates the same range. Its definition has three cases: an
empty range is `true`, a one-element range `[lo, lo + 1)` is `halves(lo, k)`, and a longer range is
both halves. The one-element case is needed: without it `[lo, lo + 1)` splits into `[lo, lo)` and
itself, the recursion never ends, and the evaluation stops with the same depth error (with no
evaluation in the file, the definition gives "could not prove termination"). Its measure is
`decreases hi - lo`. Placeholders: `all_split(lo, hi, k)`.

The experiment shows only that the split checker evaluates on a range where `all_lin` cannot:
switched off, it is the R1 failure again. The contrast with `all_lin(0, 3000, 12)` is not a row,
because a depth abort stops Verus before any results line.

| Experiment | Verifier |
|---|---|
| off R2 `assert(all_split(0, 3000, 12)) by (compute_only);` | ✗ postcondition `all_split(0, 3000, 12),` · ✘ `all_split(0, clip(nat, 0 + 3000) / 2, 12)` |

In the exercise the depth is the checker's plus that of one `reaches_one` (up to 178 more calls).
The depth limit is a fixed count proportional to `--rlimit`, so a given Verus gives the same answer
on every machine. A linear checker over 1000 values sits at the edge: measured on the exercise, it
evaluates at `--rlimit 7` and above, so `./check` (at `--rlimit 10`) says PASS, and it stops with
the depth error at `--rlimit 6` and below, including `--rlimit 5`, where the reference solution is
checked. The split checker passes at both. `./check` cannot force the split; to see the limit on
your own checker, run from the repo root
`.toolchain/verus/verus --crate-type=lib --no-cheating --rlimit 5 <path to problem.rs>`.

### The soundness lemma

**R3 · a soundness lemma by induction that follows the checker's recursion** changes the
**context** of its callers: from "the checker is `true` on `[lo, hi)`" and `lo <= n < hi` it gives
the property at `n`. Give it the checker's own measure, `decreases hi - lo`, after its `ensures`.
The body mirrors the checker: where the checker recurses on a part of the range, the lemma calls
itself on the part that contains `n`. A precondition `all_lin(lo, hi, k)` unfolds one level by
itself (the probe), so the case `n == lo` needs no call. For a split checker the lemma has one call
per half, each under the test that puts `n` in that half (`n < mid` or not), and the one-element
range needs no call. Placeholders: `r3_sound(lo, hi, k, n)` for `all_lin`.

| Experiment | Verifier |
|---|---|
| probe `assert(halves(lo, k) && all_lin(lo + 1, hi, k));` | ✓ known |
| off R3 `r3_sound(lo + 1, hi, k, n);` | ✗ postcondition `halves(n, k),` · ✘ `halves(old(n) / 2, clip(nat, old(k) - 1))` |

Without `decreases hi - lo,` Verus stops with "recursive function must have a decreases clause" and
verifies nothing.

### The bridge to the forall

**R4 · `assert forall|n| R(n) implies #[trigger] P(n) by { … }`** changes the **context**: inside
the block `n` is arbitrary with `R(n)` known, and the block must prove `P(n)`. Here the soundness
lemma at that `n` does it. Afterwards `∀ n. R(n) ⟹ P(n)` is known, and the `ensures` follows. The
`#[trigger]` term `P(n)` is what a later use must mention for the forall to fire: `halves(42, 7)`
matches it. Without the call the block proves nothing, and the failure points at the trigger term.
Placeholders: `requires all_lin(0, 100, 7)`, the property `halves(n, 7)`.

| Experiment | Verifier |
|---|---|
| probe `assert(halves(n, 7));` | ✗ unknown |
| off R4 `r3_sound(0, 100, 7, n);` | ✗ assertion `assert forall\|n: nat\| n < 100 implies #[trigger] halves(n, 7) by {` |
| probe `assert(halves(42, 7));` | ✓ known |

### Worked combination

**W1 · R1 + R3 + R4, the whole pipeline**, with a linear checker on a small range: evaluate the
checker on the closed range, then bridge to the forall through the soundness lemma at the whole
range. The evaluation is what the soundness call needs: without it, the call's `requires` fails.
A closed negated fact is one `compute_only` assert (last probe: 64 needs 7 halvings, not 6).

| Experiment | Verifier |
|---|---|
| off W1 `assert(all_lin(50, 100, 7)) by (compute_only);` | ✗ precondition `all_lin(lo, hi, k),` · ✘ `all_lin(50, 100, 7)` |
| off W1 `r3_sound(50, 100, 7, n);` | ✗ assertion `assert forall\|n: nat\| 50 <= n < 100 implies #[trigger] halves(n, 7) by {` |
| probe `assert(!halves(64, 6)) by (compute_only);` | ✓ known |

The exercise is W1 with the split checker of R2 (and its soundness lemma) in place of the linear
one: `check(lo, hi)` on `[1, 1001)` with `reaches_one(·, 178)`.

## Part 2 · `lemma_reaches_one_871_tight`

Statement: `!reaches_one(871, 177)`: 871 needs exactly 178 steps, so the fuel 178 in Part 1 cannot
be lowered. The goal is a closed term: one `assert(…) by (compute_only);` (R1, as in W1's last
probe). Without it: "postcondition not satisfied", since the SMT solver unfolds `reaches_one` one
level only.

## Traps

- **Never `by (compute)` or `by (compute_only)` on the forall goal.** The interpreter does not
  enumerate a range: it unrolls `reaches_one(n, 178)` for a symbolic `n`, two branches per step, and
  runs past 90 s with no answer. The same holds inside `assert forall … by { assert(reaches_one(n, 178)) by
  (compute_only); }`, where `n` is a variable too. Only closed terms evaluate.
- **The interpreter's depth limit stops Verus, it is not a failed goal.** `exceeded maximum
  recursion depth` and `timed out` end the run before the `verification results` line, so
  `./check` says FAIL. Split the checker (R2), and keep its one-element case.
- **A linear checker is at the edge.** On 1000 values it evaluates at the learner limit
  `--rlimit 10` but not at `--rlimit 5`: the depth limit grows with `--rlimit`. `./check` says
  PASS for it, so run the `--rlimit 5` command of R2 yourself. Split the range.
- **The interpreter has a budget too.** It grows with `--rlimit`: the reference's evaluation of
  `check(1, 1001)` passes at `--rlimit 4` and above, and stops with `assert_by_compute timed out`
  at `--rlimit 3`. Check each value once; do not re-check ranges.
- **The soundness lemma needs its own `decreases`.** The checker's `decreases hi - lo` does not
  carry over to the lemma.
- **Recurse into the half that contains `n`.** For `n < mid` that is `[lo, mid)`, else
  `[mid, hi)`; both calls are needed, one per branch.
- **`rlimit` is banned:** `#[verifier::rlimit(N)]` on a function would override the checker's limit.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| evaluate a closed term | `assert(check(1, 1001)) by (compute_only);` | R1 |
| a closed negated fact | `assert(!halves(64, 6)) by (compute_only);` | R1 |
| a checker that stays shallow | `if hi <= lo { true } else if hi - lo == 1 { P(lo) } else { c(lo, mid) && c(mid, hi) }`, `mid = (lo + hi) / 2`, `decreases hi - lo` | R2 |
| "checker true" ⟹ property at `n` | lemma `requires c(lo, hi), lo <= n < hi ensures P(n) decreases hi - lo`, recursing on the part containing `n` | R3 |
| the forall from the lemma | `assert forall\|n: nat\| R(n) implies #[trigger] P(n) by { sound(lo, hi, n); }` | R4 |
| the whole pipeline | evaluate, then bridge | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
