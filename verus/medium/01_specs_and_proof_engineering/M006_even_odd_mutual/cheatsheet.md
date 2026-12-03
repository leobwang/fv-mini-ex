# M006 · Even/odd mutual recursion: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `spec fn`, `proof fn`, `fn` with `requires`/`ensures`, `assert`, `nat`
and the cast `as nat`. **New here:** proof by induction (a `proof fn` that calls itself, with
`decreases`), mutually recursive spec fns and how far Verus unfolds them, simultaneous induction
(one lemma for two facts), calling a lemma from exec code with `proof { }`.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M006` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the end does not imply that clause | the lemma call (R1, R4) or the extra ensures (R3) that supplies the missing fact |
| recursive function must have a decreases clause | a `proof fn` (or `spec fn`) calls itself, directly or through another function, without `decreases` | add `decreases n,` after the ensures (R1, R2) |
| could not prove termination | a recursive call does not make the `decreases` measure smaller | guard the call: `if n > 0 { l((n - 1) as nat); }` (R1) |
| assertion failed | the asserted fact is not known there | the step that would supply it |
| `reached fuel limit for recursion` in the ✔/✘ tree | Verus stopped unfolding a recursive spec fn there (R2) | a fact for every `n` comes from an induction lemma (R1, R3), not from more unfolding |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the trees Verus writes `x as nat` as `clip(nat, x)`, and an int expression used as a nat (`n + 2`
compared with `blue(n)`) as `clip(nat, n + 2)`; `old(n)` is `n` at the start of the function (for a
value parameter, simply `n`).

---

## Part 1 · `lemma_parity`

Statement: `is_even(n)` is `true` at 0 and `is_odd(n - 1)` above; `is_odd(n)` is `false` at 0 and
`is_even(n - 1)` above. Prove that `is_even(n)` holds exactly when `n % 2 == 0`, and `is_odd(n)`
exactly when `n % 2 == 1`.

### Induction

**R1 · a `proof fn` that calls itself** is a proof by induction. The call changes the **context**:
its `ensures` at `n - 1`, the induction hypothesis, become known. `decreases n` changes the
**goal list**: every recursive call must make `n` smaller, so the call sits under `if n > 0` (at
`n == 0`, `(n - 1) as nat` is `0` again). Without the call, `dbl(n)` unfolds only to
`dbl(n - 1) + 2`, and nothing is known about `dbl(n - 1)`. Placeholders: `dbl(n) = 2 * n` by
recursion.

| Experiment | Verifier |
|---|---|
| off R1 `decreases n,` | ✗ termination `proof fn r1_induction(n: nat)` |
| probe `r1_induction((n - 1) as nat);` | ✗ termination `r1_induction((n - 1) as nat);` |
| probe `assert(dbl((n - 1) as nat) == 2 * (n - 1));` | ✗ unknown |
| off R1 `r1_induction((n - 1) as nat);` | ✗ postcondition `dbl(n) == 2 * n` |

The first row's message is "recursive function must have a decreases clause"; the unguarded call
(second row) gives "could not prove termination". The third row is the gap the recursive call
closes: before the call, the fact at `n - 1` is not known.

### Mutual recursion

**R2 · mutually recursive spec fns** each carry `decreases n`, and Verus checks the group's
termination together: each call from one to the other must make `n` smaller. In a proof, each
function of the group unfolds **once** per use (fuel 1): `ping(n + 1)` unfolds to `pong(n) + 1` and
that to `ping(n - 1) + 2`, but that `ping` is not unfolded again. So `ping(1) == 1` is known and
`ping(2) == 2` is not; a fact for every `n` needs induction. This changes the **context** only as far
as those unfoldings reach. Placeholders: `ping(n) = pong(n - 1) + 1`, `pong(n) = ping(n - 1) + 1`,
both `0` at `0`.

| Experiment | Verifier |
|---|---|
| off R2 `decreases n,` | ✗ termination `pub open spec fn ping(n: nat) -> nat` |
| probe `assert(ping(n) == pong((n - 1) as nat) + 1);` | ✓ known |
| probe `assert(ping(1) == 1);` | ✓ known |
| probe `assert(ping(2) == 2);` | ✗ unknown |
| probe `assert(ping(n + 1) == ping((n - 1) as nat) + 2);` | ✓ known |

In the exercise the same holds for `is_even` and `is_odd`: `is_even(n)` unfolds to `is_odd(n - 1)`,
and the stub's ✔/✘ tree says `reached fuel limit for recursion` at that `is_odd`.

### Simultaneous induction

**R3 · one lemma that ensures both facts** changes the **context** after its recursive call by
both facts at `n - 1`. That is what mutual recursion needs: `ping(n)` unfolds to `pong(n - 1) + 1`,
so it needs the fact about `pong` at `n - 1`, and `pong(n)` needs the one about `ping`. A lemma
about `ping` alone, with a call on `n - 1`, has only `ping(n - 1)` in its induction hypothesis,
which `ping(n)` no longer mentions after unfolding. (A call on `n - 2` does verify: two unfoldings
take `ping(n)` to `ping(n - 2) + 2`, as the R2 probe on `ping(n + 1)` shows.) Placeholders: `ping`, `pong` from R2.

| Experiment | Verifier |
|---|---|
| off R3 `pong(n) == n,` | ✗ postcondition `ping(n) == n` |
| off R3 `r3_both((n - 1) as nat);` | ✗ postcondition `ping(n) == n` · ✗ postcondition `pong(n) == n` · ✘ `ping(old(n)) == old(n)` |
| probe `assert(pong((n - 1) as nat) == n - 1);` | ✓ known |

The first row is the single-fact lemma: with `pong(n) == n` gone from the `ensures`, the induction
hypothesis no longer gives `pong(n - 1)`, and `ping(n) == n` fails.

### Worked combination

**W1 · R1 + R2 + R3** with three mutually recursive functions: `red(n) = green(n - 1)`,
`green(n) = blue(n - 1)`, `blue(n) = red(n - 1) + 3`, with values `0, 1, 2` at `0`. The lemma
states all three closed forms, because each function's case needs the next one's fact. Dropping any
one of the three `ensures` breaks the function that calls it.

| Experiment | Verifier |
|---|---|
| off W1 `red(n) == n,` | ✗ postcondition `blue(n) == n + 2` · ✘ `blue(old(n)) == clip(nat, old(n) + 2)` |
| off W1 `green(n) == n + 1,` | ✗ postcondition `red(n) == n` · ✘ `red(old(n)) == old(n)` |
| off W1 `blue(n) == n + 2,` | ✗ postcondition `green(n) == n + 1` · ✗ postcondition `r == blue(n as nat)` |
| off W1 `w1_colors((n - 1) as nat);` | ✗ postcondition `red(n) == n` · ✗ postcondition `blue(n) == n + 2` |

The third row also breaks W2 below, which uses the `blue` fact of this lemma.

## Part 2 · `check_even`

Statement: return `true` exactly when `is_even(n as nat)`, for `n: u64`, in constant time.

**R4 · `proof { l(x); }` inside an exec `fn`** changes the **context** of the exec code: the
lemma's `ensures` at `x` become known for the lines after it (its `requires` at `x` become a goal).
Exec code cannot call a `proof fn` directly; the `proof` block is the bridge. Here the lemma links
the recursive `dbl` to a closed form the exec code can compute. Placeholders: `n: u32`, the result
`r: u64`.

| Experiment | Verifier |
|---|---|
| probe `assert(dbl(n as nat) == 2 * n);` | ✗ unknown |
| off R4 `proof { r1_induction(n as nat); }` | ✗ postcondition `r == dbl(n as nat)` |

**W2 · R4** on W1's lemma: compute `blue(n)` in constant time as `n + 2`.

| Experiment | Verifier |
|---|---|
| off W2 `proof { w1_colors(n as nat); }` | ✗ postcondition `r == blue(n as nat)` |

The exercise does the same: call `lemma_parity` in a `proof` block, then compute the `% 2` test.

## Traps

- **Prove both facts in ONE lemma** (R3): `is_even`'s case needs `is_odd`'s fact at `n - 1`, and
  vice versa. Two separate lemmas, each by induction on `n - 1` (one call on `n - 1`), both fail.
  (Separate lemmas that step down by 2, with a call on `n - 2`, also verify: two unfoldings lead
  from `is_even(n)` back to `is_even(n - 2)`. The exercise's SKELETON uses the one-lemma form.)
- **`decreases n` goes after `END SPEC`**, between the frozen `ensures` and the body's `{`. The
  spec region ends before it, so adding it does not change the frozen statement.
- **Guard the recursive call with `if n > 0`.** At `n == 0`, `(n - 1) as nat` is `0`, so an unguarded
  call does not decrease `n` ("could not prove termination").
- **`n - 1` on a `nat` is an `int`.** The call needs `lemma_parity((n - 1) as nat)`; without the
  cast it does not type-check.
- **More unfolding is not a proof.** Verus unfolds each function of the group once per use (R2), so
  `is_even(n)` for a symbolic `n` is never settled by unfolding alone.
- **Exec code cannot call a `proof fn` directly.** Wrap the call: `proof { lemma_parity(n as nat); }`
  (R4), before the line whose result the `ensures` talks about.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a lemma by induction on `n: nat` | `decreases n,` then `if n > 0 { l((n - 1) as nat); }` | R1 |
| termination of mutually recursive spec fns | `decreases n,` on each function of the group | R2 |
| how far Verus unfolds | each function of the group once per use (fuel 1) | R2 |
| facts about two functions that call each other | one lemma whose `ensures` states both; one recursive call | R3 |
| a lemma's fact in exec code | `proof { l(x as nat); }` before the code that needs it | R4 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
