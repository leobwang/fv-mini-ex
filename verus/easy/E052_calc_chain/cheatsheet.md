# E052 · Calc chain: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `spec fn` with `decreases`, `proof fn` with `requires`/`ensures`,
`assert`, and calling a lemma (its `ensures` become known at the call). **New here:** `calc!`
(imported with `use vstd::calc_macro::calc;`), a chain of steps each proved in its own block, and
steps with their own relation (`(<)`, `(<=)`, `(==)`).

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E052` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| assertion failed, pointing at the whole `calc! { … }` | one step of the chain is not proved; the line under `note: diagnostics via expansion` is that step | the lemma call that proves that step, inside that step's block (R1) |
| `inconsistent relation` (e.g. `` `<` with `==` ``), before any verification | a step states a relation that does not fit the chain's top relation | drop the step's own relation, or change the top one (W1) |
| postcondition not satisfied | the chain's conclusion, first term R last term, is not the `ensures` clause | make the chain start and end with the two sides of the clause |

The note shows the step as the verifier sees it, e.g.
`dbl(clip(nat, clip(nat, x + y) + z)) == clip(nat, dbl(x) + dbl(clip(nat, y + z)))` for the
first step of R1: `clip(nat, e)` is `e` cast to `nat` (Verus computes `x + y` on `nat` as an
`int`). Only one failed step is reported at a time (with `note: not all errors may have been
reported`): fix it, save, and the next one appears.

---

## Part 1 · `pow2_three`

Statement: `pow2(a + b + c) == pow2(a) * pow2(b) * pow2(c)` for every `a, b, c: nat`, where
`pow2(e)` is `2^e` (vstd's `vstd::arithmetic::power2::pow2`). The library lemma
`lemma_pow2_adds(e1, e2)` ensures `pow2(e1 + e2) == pow2(e1) * pow2(e2)`.

### The chain

**R1 · `calc! { (R) e1; { … } e2; { … } e3; }`** changes the **goal**: instead of one goal
`e1 R e3`, the verifier proves one goal per step, `e1 R e2` and then `e2 R e3`. Each step is proved
from what is already known plus what its own block `{ … }` adds, here a lemma call; those facts
stay inside the block. After the chain `e1 R e3` is known, and none of the steps. Each step needs
the lemma at the split its terms use: the first step below splits `x + y + z` as `x + (y + z)`.
Placeholders: `dbl(n) = 2 * n`, written as a recursion so the verifier needs the lemma
`lemma_dbl_adds(m, n)`, which ensures `dbl(m + n) == dbl(m) + dbl(n)`.

| Experiment | Verifier |
|---|---|
| probe `assert(dbl(x + y + z) == dbl(x) + dbl(y) + dbl(z));` | ✗ unknown |
| off R1 `lemma_dbl_adds(x, y + z);` | ✗ assertion `dbl(x + y + z); {` |
| off R1 `lemma_dbl_adds(y, z);` | ✗ assertion `dbl(x + y + z); {` |
| probe `assert(dbl(y + z) == dbl(y) + dbl(z));` | ✗ unknown |

The two steps give the same error on the whole chain; the note tells them apart. Without the first
call it is `dbl(clip(nat, clip(nat, x + y) + z)) == clip(nat, dbl(x) + dbl(clip(nat, y + z)))`,
without the second `clip(nat, dbl(x) + dbl(clip(nat, y + z))) == clip(nat, clip(nat, dbl(x) +
dbl(y)) + dbl(z))`. The last probe sits after the chain: the second block's lemma fact did not
leave its block.

### Worked combinations

**W1 · R1 with other relations:** the top relation, here `(<)`, is what the chain concludes. A step
may state its own relation just before its block, `(==) { … }`, when it fits the top one: `(==)`
and `(<=)` steps are allowed in a `(<)` chain, and a step with no relation of its own uses the top
one. The steps `dbl(x) < dbl(x) + 2` and `dbl(x) + 2 == dbl(x + 1)` need nothing (one unfolding of
`dbl` is automatic); the last one, `dbl(x + 1) <= dbl(y)` for `x < y`, needs the lemma.

| Experiment | Verifier |
|---|---|
| off W1 `lemma_dbl_adds(x + 1, (y - x - 1) as nat);` | ✗ assertion `dbl(x); (<) { }` |
| probe `assert(dbl(x + 1) <= dbl(y));` | ✗ unknown |

Without the call the note is `dbl(clip(nat, x + 1)) <= dbl(y)`. The probe, after the chain, shows
again that only `dbl(x) < dbl(y)` is known there, not the steps.

The exercise needs only R1: an `(==)` chain of two steps, one `lemma_pow2_adds` call per block.

## Traps

- **Each block proves only its own step** (R1). A lemma call in step 1's block does not help step 2,
  and nothing from the blocks is known after the chain.
- **The lemma's arguments are the split the step uses.** Step 1 rewrites `pow2(a + b + c)`, which
  Verus reads as `pow2((a + b) + c)`; `lemma_pow2_adds(a, b + c)` there gives a fact about
  `pow2(a + (b + c))` split the other way, and step 1 still fails.
- **The checker cannot force `calc!`.** The two lemma calls written before the chain (with the
  blocks left empty), or the two calls alone with no chain at all, also verify: blocks see the facts
  known before the chain. The exercise is to put each call in the step it justifies.
- **Only one failed step is reported at a time.** With both blocks empty, Verus reports one step;
  fix it and save to see the other.
- **A step's relation must fit the top one** (W1). A `(<)` step in an `(==)` chain is the compile
  error `` inconsistent relation `<` with `==` ``. A `(<)` chain whose steps are all `(<=)` is
  accepted, but then the verifier must still prove `first < last` and usually cannot.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| import the macro | `use vstd::calc_macro::calc;` | R1 |
| prove `e1 == e3` through `e2` | `calc! { (==) e1; { lemma(..); } e2; { lemma(..); } e3; }` | R1 |
| a step that needs no help | an empty block: `e1; { }` | R1 |
| a step with its own relation | `e1; (<=) { … } e2;` (must fit the top relation) | W1 |
| conclude a strict inequality | top relation `(<)`, at least one step `(<)`, others `(==)`/`(<=)` | W1 |
| `2^(e1 + e2)` as a product | `lemma_pow2_adds(e1, e2);` gives `pow2(e1 + e2) == pow2(e1) * pow2(e2)` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
