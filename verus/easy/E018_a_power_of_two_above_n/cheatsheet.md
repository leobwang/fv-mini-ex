# E018 · A power of two above n: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `spec fn` with `decreases`, `proof fn` with `requires`/`ensures`,
`assert`, calling a lemma (its `ensures` become known). **New here:** `assert(P) by { … }` and what
survives its block, proving an `exists` with a witness, and the trigger that decides which witnesses
the verifier tries.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E018` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under the `ensures` clause) | what the verifier knows at the end does not imply that clause; for an `exists`, it found no witness among the terms it has seen | an `assert` (or assert-by, R1) that states the clause's body at a concrete witness (R2) |
| assertion failed | the asserted fact is not known there | the lemma call or step that would supply it |

A failed `exists` postcondition shows no ✔/✘ tree. `note: diagnostics via expansion` repeats the
clause as the verifier sees it, e.g. `(exists \|k\| pow2(k) > old(n))`: `old(n)` is the parameter
`n` as it was passed in, and `clip(nat, e)` (in other clauses) is `e` cast to `nat`.

---

## Part 1 · `exists_pow2_above`

Statement: for every `n: nat` there is a `k: nat` with `pow2(k) > n`, where `pow2(k)` is `2^k`,
defined by `pow2(0) == 1` and `pow2(k) == 2 * pow2(k - 1)` for `k ≥ 1`. The lemma
`lemma_pow2_gt(n)`, which gives `pow2(n) > n`, is provided.

### Proving a fact with a lemma, locally

**R1 · `assert(P) by { lemma(x); }`** changes the **goal**: `P` is proved using what the block adds,
here the lemma's `ensures` at `x`, and afterwards only `P` is known. The block's own facts stay
inside it. In the guide the lemma gives `pow3(m) > 2 * m`; the assert keeps the weaker
`pow3(m) > m`, and the stronger fact is gone after the block. Placeholders: `pow3(n) = 3^n`, the
lemma `lemma_pow3_gt(n)` with `ensures pow3(n) > 2 * n` (proved by induction), `m: nat`.

| Experiment | Verifier |
|---|---|
| probe `assert(pow3(m) > m);` | ✗ unknown |
| off R1 `assert(pow3(m) > m) by { lemma_pow3_gt(m); }` | ✗ postcondition `pow3(m) > m,` |
| probe `assert(pow3(m) > 2 * m);` | ✗ unknown |

The first probe sits above the step: without the lemma, one unfolding of `pow3` does not give
`pow3(m) > m`. The last probe sits below it: the lemma's own fact did not leave the block.

### Proving an exists

**R2 · a witness for `exists|k: nat| Q(k)`** changes the **goal**: the verifier must find a `w` with
`Q(w)` known. It does not search the numbers. It tries only terms it has already seen that match
the quantifier's **trigger**, the function call in `Q` (here `pow3(k)`, so it tries every
`pow3(t)` in view). The step states `Q(w)` for a concrete `w`, which puts `pow3(w)` in view. In the
guide `w = n + 1`, and `Q(n + 1)` is one unfolding of `pow3`, which the verifier proves by itself;
without the step it never looks at `pow3(n + 1)`. Placeholders: `pow3`, `n: nat`, the goal
`exists|k: nat| k > n && pow3(k) == 3 * pow3(n)`.

| Experiment | Verifier |
|---|---|
| probe `assert(exists\|k: nat\| k > n && pow3(k) == 3 * pow3(n));` | ✗ unknown |
| off R2 `assert(pow3(n + 1) == 3 * pow3(n));` | ✗ postcondition `exists\|k: nat\| k > n && pow3(k) == 3 * pow3(n),` |

### Worked combinations

**W1 · R1 + R2:** an `exists` whose witness needs a lemma. `pow3(k) > 2 * n + 2` holds at
`k = n + 1` by `lemma_pow3_gt(n + 1)`. The assert-by makes that a known fact (R1), and its `P`
mentions `pow3(n + 1)`, the witness's term (R2), so the `exists` follows.

| Experiment | Verifier |
|---|---|
| off W1 `assert(pow3(n + 1) > 2 * n + 2) by { lemma_pow3_gt(n + 1); }` | ✗ postcondition `exists\|k: nat\| pow3(k) > 2 * n + 2,` |

The exercise is W1's shape with `pow2` and the provided lemma: pick the witness the lemma speaks
about, and state the lemma's fact there.

## Traps

- **Only `P` leaves an assert-by block** (R1). `assert(n >= 0) by { lemma_pow2_gt(n); }` proves
  nothing useful: the lemma's `pow2(n) > n` stays inside, and the `exists` still fails. State the
  fact you need as `P`.
- **The witness's term must appear** (R2). The verifier instantiates the `exists` only with terms
  matching its trigger `pow2(k)`, so the known fact must mention `pow2(w)` for your witness `w`.
- **A plain lemma call also works here.** `lemma_pow2_gt(n);` on its own line adds `pow2(n) > n`
  to the context for the rest of the body; the assert-by form keeps the context small and says
  which fact the call is for.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| prove `P` with a lemma, keep only `P` | `assert(P) by { lemma(x); }` | R1 |
| prove `exists\|k: nat\| Q(k)` | make `Q(w)` known for a concrete witness `w`: `assert(Q(w));` | R2 |
| the verifier finds no witness | state a fact that mentions the trigger term at `w` (`pow2(w)`) | R2 |
| a witness that needs a lemma | `assert(Q(w)) by { lemma(w); }` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
