# E079 · A calc chain: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `spec fn` with `decreases`, `proof fn` with `requires`/`ensures`,
`assert`, calling a lemma (its `requires` must hold at the call, its `ensures` become known), and a
`calc!` chain of `(==)` steps, each proved in its own block (E052, Calc chain). **New here:** a
chain whose top relation is `(<=)`, with steps that state their own relation (`(==)`, `(<=)`), and a
lemma with a `requires` called inside a step's block.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E079` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| assertion failed, pointing at the whole `calc! { … }` | one step of the chain is not proved; the line under `note: diagnostics via expansion` is that step | the lemma call that proves that step, inside that step's block (R1) |
| precondition not satisfied, at a lemma call inside a block (`failed precondition` under the lemma's `requires`) | the lemma's `requires` at those arguments is not known there | other arguments, or a fact before the chain that gives the `requires` (R2) |
| `` inconsistent relation `>=` with `<=` ``, before any verification | a step's own relation does not fit the top relation | `(==)` or `(<=)` steps only in a `(<=)` chain |
| postcondition not satisfied | the chain's conclusion, first term `<=` last term, is not the `ensures` clause | start and end the chain with the two sides of the clause |

The note shows the step as the verifier sees it, e.g.
`clip(nat, trip(x) + trip(y)) == trip(clip(nat, x + y))` for R1's first step: `clip(nat, e)` is `e`
cast to `nat` (Verus computes `x + y` on `nat` as an `int`). Only one failed step is reported at a
time: fix it, save, and the next one appears.

---

## Part 1 · `square_le`

Statement: `pow2(n) * pow2(n) <= pow2(2 * n + k)` for every `n, k: nat`, where `pow2(e)` is `2^e`
(a recursive spec fn in the problem). The given lemmas: `lemma_pow2_add(a, b)` ensures
`pow2(a + b) == pow2(a) * pow2(b)`; `lemma_pow2_mono(a, b)` requires `a <= b` and ensures
`pow2(a) <= pow2(b)`.

### Steps with their own relation

**R1 · `calc! { (<=) e1; (==) { … } e2; (<=) { … } e3; }`** changes the **goal** of each step:
the step proves its own relation, here `e1 == e2` and then `e2 <= e3`, from what is known plus what
its block adds. The chain concludes its top relation, `e1 <= e3`, and nothing about the steps is
known after it. In a `(<=)` chain a step may say `(==)` or `(<=)`; a step with no relation of its
own uses the top one. Placeholders: `trip(n) = 3 * n`, written as a recursion so the verifier needs
the lemma `lemma_trip_adds(m, n)`, which ensures `trip(m + n) == trip(m) + trip(n)`. The second step
`trip(x + y) <= trip(x + y + 1)` needs nothing: one unfolding of `trip` is automatic.

| Experiment | Verifier |
|---|---|
| off R1 `lemma_trip_adds(x, y);` | ✗ assertion `trip(x) + trip(y); (==) {` |
| probe `assert(trip(x) + trip(y) == trip(x + y));` | ✗ unknown |

Without the call the note is `clip(nat, trip(x) + trip(y)) == trip(clip(nat, x + y))`. The probe
sits after the chain: the step's fact did not leave its block, only `trip(x) + trip(y) <=
trip(x + y + 1)` is known there.

### A lemma with a precondition inside a step

**R2 · a lemma with `requires`, called in a step's block,** adds a **goal**: its `requires` at those
arguments, proved where the call stands. Inside a block the verifier knows the function's
`requires` and every fact from before the chain, but nothing from the other steps' blocks.
Placeholders: `lemma_trip_mono(m, n)` requires `m <= n` and ensures `trip(m) <= trip(n)`; the
function requires `x <= y`.

| Experiment | Verifier |
|---|---|
| off R2 `lemma_trip_mono(x, y);` | ✗ assertion `trip(x); (<=) {` |
| probe `lemma_trip_mono(y, x);` | ✗ precondition `lemma_trip_mono(y, x);` · ✗ precondition `m <= n,` |

Without the call the note is `trip(x) <= trip(y)`. The probe calls the lemma the wrong way round:
`y <= x` is not known, so the call itself fails, whatever the step needs.

### Worked combinations

**W1 · R1 + R2:** a `(<=)` step first, then an `(==)` step, proving
`trip(x) + trip(y) <= trip(2 * y)` from `x <= y`. The first block's lemma call needs the function's
`requires`; the second block splits `2 * y` as `y + y`.

| Experiment | Verifier |
|---|---|
| off W1 `lemma_trip_mono(x, y);` | ✗ assertion `trip(x) + trip(y); (<=) {` |
| off W1 `lemma_trip_adds(y, y);` | ✗ assertion `trip(x) + trip(y); (<=) {` |
| probe `assert(trip(x) <= trip(y));` | ✗ unknown |

The two steps give the same error on the whole chain; the note tells them apart:
`clip(nat, trip(x) + trip(y)) <= clip(nat, trip(y) + trip(y))` without the first call,
`clip(nat, trip(y) + trip(y)) == trip(clip(nat, 2 * y))` without the second. The probe, after the
chain, is the first block's lemma fact: it did not leave its block.

The exercise has the same two kinds of step, in the other order: an `(==)` step with
`lemma_pow2_add`, then a `(<=)` step with `lemma_pow2_mono`.

## Traps

- **Each block proves only its own step** (R1). A lemma call in one block does not help the other
  step, and nothing from the blocks is known after the chain.
- **The lemma's requires must hold at the arguments you pick** (R2). `lemma_pow2_mono(2 * n, k)`
  is the wrong comparison: `2 * n <= k` is not known, so the call fails with "precondition not
  satisfied" (and the step fails too).
- **A `(<)` step is accepted in a `(<=)` chain**, since `<` implies `<=`, but then the verifier must
  prove the strict step. `pow2(2 * n) < pow2(2 * n + k)` is false at `k = 0`, so that step fails.
  A `(>=)` step is the compile error `` inconsistent relation `>=` with `<=` ``.
- **Top relation `(==)` with a `(<=)` step** is the compile error
  `` inconsistent relation `<=` with `==` ``: the top relation must be the weakest one in the chain.
- **The step relations are optional.** With top relation `(<=)` and no step relations, both steps
  are `(<=)` steps and the chain still verifies; writing `(==)` says what the step really is.
- **The chain must end at the `ensures` terms.** A chain that stops at `pow2(2 * n)` proves
  `pow2(n) * pow2(n) <= pow2(2 * n)`, and the postcondition is not satisfied.
- **The checker cannot force `calc!`.** The two lemma calls alone, with no chain, also verify. The
  exercise is to write each call in the step it justifies.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| import the macro | `use vstd::calc_macro::calc;` | R1 |
| prove `e1 <= e3` through `e2` | `calc! { (<=) e1; (==) { lemma(..); } e2; (<=) { lemma(..); } e3; }` | R1 |
| a step with its own relation | `e1; (==) { … } e2;` (must fit the top relation) | R1 |
| a step that needs no help | an empty block: `e1; (<=) { } e2;` | R1 |
| a lemma with `requires` in a step | call it in the block with arguments where the `requires` is known | R2 |
| `2^(a + b)` as a product | `lemma_pow2_add(a, b);` gives `pow2(a + b) == pow2(a) * pow2(b)` | |
| `2^a <= 2^b` | `lemma_pow2_mono(a, b);` with `a <= b` known | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
