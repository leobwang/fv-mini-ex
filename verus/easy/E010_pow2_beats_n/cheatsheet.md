# E010 · pow2 beats n: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `spec fn` with `decreases`, `proof fn` with `requires`/`ensures`, `if`,
`assert`, and that a recursive spec fn unfolds one level by itself. **New here:** induction in a
`proof fn` (the lemma calls itself on a smaller argument), and `decreases` on a `proof fn`.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E010` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under the `ensures` clause) | one unfolding of the definition is not enough: the fact for the smaller argument is missing | the recursive call that supplies it, the induction hypothesis (R1) |
| recursive function must have a decreases clause (on the lemma's name) | the lemma calls itself, and Verus will not accept recursion without a measure | `decreases n,` after `ensures`, before the body (R2) |
| could not prove termination (on a recursive call) | the call's argument is not shown to make the measure smaller | guard the call (`if n > 0`), so that `(n - 1) as nat` really is below `n` (R2) |
| precondition not satisfied (on a recursive call) | the call's argument does not meet the lemma's `requires` | a guard under which the `requires` holds (W1) |
| assertion failed | the asserted fact is not known there | the step that would supply it |

A postcondition that fails for lack of an induction hypothesis shows no ✔/✘ tree: the clause is one
comparison. `note: diagnostics via expansion` repeats it as the verifier sees it, e.g.
`pow2(old(n)) > old(n)` (`pow2(n)` is `2^n`, defined in Part 1): `old(n)` is the parameter `n` as it
was passed in.

---

## Part 1 · `lemma_pow2_gt`

Statement: `pow2(n) > n` for every `n: nat`, where `pow2(n)` is `2^n`, defined by `pow2(0) == 1`
and `pow2(n) == 2 * pow2(n - 1)` for `n ≥ 1`.

### The induction hypothesis

**R1 · a recursive call `r1_odd((n - 1) as nat);` inside `if n > 0`** changes the **context**: the
lemma's own `ensures` at `n - 1` become known. That is the induction hypothesis. With it and the one
unfolding of the definition that the verifier does by itself, the `ensures` at `n` follows. The
base case `n == 0` needs no call: one unfolding gives `pow3(0) == 1`. Placeholders: `pow3(n) = 3^n`,
the claim "`pow3(n)` is odd".

| Experiment | Verifier |
|---|---|
| probe `assert(pow3(n) == 3 * pow3((n - 1) as nat));` | ✓ known |
| probe `assert(pow3((n - 1) as nat) % 2 == 1);` | ✗ unknown |
| off R1 `r1_odd((n - 1) as nat);` | ✗ postcondition `pow3(n) % 2 == 1` |
| probe `assert(pow3(n) % 2 == 1);` | ✓ known |

The probes above the call show the gap: one unfolding is known, the fact about `n - 1` is not. Below
the call the claim for `n` is known.

### The measure

**R2 · `decreases n` on a `proof fn`** changes the **goal list**, exactly as on a `spec fn`: every
recursive call must make the measure smaller (a `nat` measure is never negative). Without it Verus
rejects the recursion outright, because a lemma that called itself on the same argument would
"prove" anything. The clause goes after `ensures`, just before the body. The guard `if n > 0` is
what makes `(n - 1) as nat` smaller than `n`: at `n == 0` no `nat` is smaller than `n`. Placeholders:
`pow3`, the claim `pow3(n) >= 1`.

| Experiment | Verifier |
|---|---|
| off R2 `decreases n,` | ✗ termination `proof fn r2_positive(n: nat)` |
| probe `r2_positive((n - 1) as nat);` | ✗ termination `r2_positive((n - 1) as nat);` |

The probe is the call without its guard: at `n == 0` its argument cannot be below `n`.

### Worked combinations

**W1 · R1 + R2 with a `requires`:** `pow3(m) <= pow3(n)` whenever `m <= n`. Induction on `n`. The
recursive call must meet the `requires` too, so the guard is `n > m`, not `n > 0`; at `n == m` the
claim holds without a call.

| Experiment | Verifier |
|---|---|
| probe `if n > 0 { w1_mono(m, (n - 1) as nat); }` | ✗ precondition `m <= n` |
| off W1 `w1_mono(m, (n - 1) as nat);` | ✗ postcondition `pow3(m) <= pow3(n)` |

The exercise needs only R1 and R2: one measure, one guarded recursive call.

## Traps

- **`decreases` goes below the frozen region,** just before the body: the spec region ends after
  `ensures`, and the measure is part of your proof (R2).
- **The call needs `as nat`.** `n - 1` on a `nat` is an `int` in Verus, so `lemma_pow2_gt(n - 1)`
  is a type error ("expected `nat`, found `int`"); write `(n - 1) as nat`.
- **An unguarded recursive call does not terminate** (R2 probe): at `n == 0` no `nat` is below `n`,
  so Verus reports "could not prove termination".
- **The base case is free.** One level of `pow2` unfolds by itself, so `n == 0` needs no code.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| the induction hypothesis for `n - 1` | `if n > 0 { lemma((n - 1) as nat); }` | R1 |
| a measure for a recursive lemma | `decreases n,` after `ensures`, before the body | R2 |
| induction when the lemma has a `requires` | guard the call so its `requires` holds (`if n > m`) | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
