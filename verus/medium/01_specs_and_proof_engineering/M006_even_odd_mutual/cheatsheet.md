# M006 · Even/odd mutual recursion: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `spec fn`, `proof fn`, `fn` with `requires`/`ensures`, `assert`, `nat`
and the cast `as nat`, a `while` loop with `invariant` and `decreases`. **New here:** proof by
induction (a `proof fn` that calls itself, with `decreases`), mutually recursive spec fns and how far
Verus unfolds them, simultaneous induction (one lemma for two facts), calling a lemma from exec code
with `proof { }`, a loop invariant that names a recursive spec fn.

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
| invariant not satisfied at end of loop body | the invariant, at the values after one pass, does not follow from what is known there | a lemma call in the loop body that supplies the missing link (R5) |
| loop must have a decreases clause | a `while` loop without `decreases` | `decreases n - i,` under the invariant |
| assertion failed | the asserted fact is not known there | the step that would supply it |
| `reached fuel limit for recursion` in the ✔/✘ tree | Verus stopped unfolding a recursive spec fn there (R2) | a fact for every `n` comes from an induction lemma (R1, R3), not from more unfolding |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the trees Verus writes `x as nat` as `clip(nat, x)` (`is_odd((n - 1) as nat)` appears as
`is_odd(clip(nat, old(n) - 1))`), and an int expression passed as a nat the same way (`is_even(a + b)`
appears as `is_even(clip(nat, old(a) + old(b)))`); `old(n)` is `n` at the start of the function (for
a value parameter, simply `n`).

---

## Part 1 · `lemma_even_xor_odd`

Statement: `is_even(n)` is `true` at 0 and `is_odd(n - 1)` above; `is_odd(n)` is `false` at 0 and
`is_even(n - 1)` above. Prove that exactly one of them holds at every `n`:
`is_even(n) != is_odd(n)`.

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

### Worked combination

**W1 · R1 + R2** on one fact that mentions both functions: `ping(n) == pong(n)`. Unfolding turns
`ping(n)` into `pong(n - 1) + 1` and `pong(n)` into `ping(n - 1) + 1`, so the fact at `n` is the
fact at `n - 1` read the other way round, and the one recursive call supplies it.

| Experiment | Verifier |
|---|---|
| probe `assert(pong(n) == ping((n - 1) as nat) + 1);` | ✓ known |
| probe `assert(pong((n - 1) as nat) == ping((n - 1) as nat));` | ✗ unknown |
| off W1 `w1_same((n - 1) as nat);` | ✗ postcondition `ping(n) == pong(n)` |

## Part 2 · `lemma_parity_add`

Statement: for all `a`, `b`, `is_even(a + b)` holds exactly when `is_even(a)` and `is_even(b)` agree,
and `is_odd(a + b)` exactly when they differ.

### Simultaneous induction

**R3 · one lemma that ensures both facts** changes the **context** after its recursive call by
both facts at `n - 1`. That is what mutual recursion needs: `ping(n)` unfolds to `pong(n - 1) + 1`,
so it needs the fact about `pong` at `n - 1`, and `pong(n)` needs the one about `ping`. A lemma
about `ping` alone, with a call on `n - 1`, has only `ping(n - 1)` in its induction hypothesis,
which `ping(n)` no longer mentions after unfolding. (A call on `n - 2` does verify: two unfoldings
take `ping(n)` to `ping(n - 2) + 2`, as the R2 probe on `ping(n + 1)` shows.) Placeholders: `ping`,
`pong` from R2.

| Experiment | Verifier |
|---|---|
| off R3 `pong(n) == n,` | ✗ postcondition `ping(n) == n` · ✗ invariant maintained `r == ping(i as nat),` |
| off R3 `r3_both((n - 1) as nat);` | ✗ postcondition `ping(n) == n` · ✗ postcondition `pong(n) == n` · ✘ `ping(old(n)) == old(n)` |
| probe `assert(pong((n - 1) as nat) == n - 1);` | ✓ known |

The first row is the single-fact lemma: with `pong(n) == n` gone from the `ensures`, the induction
hypothesis no longer gives `pong(n - 1)`, and `ping(n) == n` fails. It also breaks R5 below, which
uses the `pong` fact of this lemma.

### Worked combination

**W2 · R1 on the second argument, plus another lemma.** `ping(a + b) == ping(a) + ping(b)` by
induction on `b`, with `a` fixed: `decreases b`, and the recursive call at `(a, b - 1)`.
`ping(a + b)` unfolds to `pong(a + b - 1) + 1` and `ping(b)` to `pong(b - 1) + 1`, but the induction
hypothesis speaks of `ping(a + b - 1)` and `ping(b - 1)`. Calls of W1's lemma at those two points
link them: a lemma call adds its `ensures` at its argument, whichever lemma it is. Each of the three
calls is needed.

| Experiment | Verifier |
|---|---|
| off W2 `decreases b,` | ✗ termination `proof fn w2_add(a: nat, b: nat)` |
| off W2 `w2_add(a, (b - 1) as nat);` | ✗ postcondition `ping(a + b) == ping(a) + ping(b)` |
| off W2 `w1_same((a + b - 1) as nat);` | ✗ postcondition `ping(a + b) == ping(a) + ping(b)` |
| off W2 `w1_same((b - 1) as nat);` | ✗ postcondition `ping(a + b) == ping(a) + ping(b)` |

The exercise combines R3 and W2: its two clauses give each other the facts at `b - 1`, and
`lemma_even_xor_odd` trades an `is_odd` for a `!is_even` where the unfolding produces one.

## Part 3 · `check_even`

Statement: return `true` exactly when `is_even(n as nat)`, for `n: u64`, without `%`.

**R4 · `proof { l(x); }` inside an exec `fn`** changes the **context** of the exec code: the
lemma's `ensures` at `x` become known for the lines after it (its `requires` at `x` become a goal).
Exec code cannot call a `proof fn` directly; the `proof` block is the bridge. Here the lemma links
the recursive `dbl` to a closed form the exec code can compute. Placeholders: `n: u32`, the result
`r: u64`.

| Experiment | Verifier |
|---|---|
| probe `assert(dbl(n as nat) == 2 * n);` | ✗ unknown |
| off R4 `proof { r1_induction(n as nat); }` | ✗ postcondition `r == dbl(n as nat)` |

**R5 · a loop invariant that names a recursive spec fn**, `r == ping(i as nat)`, says what the loop
has computed so far. It changes the **goal list**: the invariant must hold again after each pass, at
`i + 1`. `ping(i + 1)` unfolds to `pong(i) + 1` (R2), and the invariant says nothing about
`pong(i)`, so the pass calls a lemma in a `proof` block (R4) whose `ensures` at `i` link `pong(i)` to
`ping(i)`. Without the invariant line, nothing about `r` survives the loop. (`r <= i` only keeps
`r + 1` in range.) Placeholders: `n: u32`, the counter `i: u32`, the result `r: u64`.

| Experiment | Verifier |
|---|---|
| off R5 `r == ping(i as nat),` | ✗ postcondition `r == ping(n as nat)` |
| probe `assert(ping((i + 1) as nat) == pong(i as nat) + 1);` | ✓ known |
| probe `assert(pong(i as nat) == r);` | ✗ unknown |
| off R5 `proof { r3_both(i as nat); }` | ✗ invariant maintained `r == ping(i as nat),` |

The exercise does the same with a `bool` that flips on each pass: `is_even(i + 1)` unfolds to
`is_odd(i)`, and `lemma_even_xor_odd` at `i` links that to `is_even(i)`.

## Traps

- **Both clauses of `lemma_parity_add` come from ONE induction** (R3): the `is_even` clause at `b`
  needs the `is_odd` clause at `b - 1`, and vice versa. A lemma with only the `is_even` clause and
  the same calls fails; it would need one more `lemma_even_xor_odd` call, at `a + b - 1`.
- **Induct on one argument and keep the other fixed** (W2). The SKELETON uses `b`; induction on `a`
  works the same way with the calls mirrored. `decreases b` goes after `END SPEC`.
- **The base case is not free.** At `b == 0` the `is_odd` clause is `is_odd(a) == !is_even(a)`,
  which the definitions do not give for a symbolic `a`: call `lemma_even_xor_odd(a)` there.
- **`decreases n` goes after `END SPEC`**, between the frozen `ensures` and the body's `{`. The
  spec region ends before it, so adding it does not change the frozen statement.
- **Guard the recursive call with `if n > 0`.** At `n == 0`, `(n - 1) as nat` is `0`, so an unguarded
  call does not decrease `n` ("could not prove termination").
- **`n - 1` on a `nat` is an `int`.** The call needs `lemma_even_xor_odd((n - 1) as nat)`; without
  the cast it does not type-check.
- **More unfolding is not a proof.** Verus unfolds each function of the group once per use (R2), so
  `is_even(n)` for a symbolic `n` is never settled by unfolding alone.
- **`%` is banned everywhere outside the spec**, in helper lemmas and asserts too, so no route goes
  through `n % 2`. (`/` is allowed: a constant-time `check_even` through `n / 2` and
  `lemma_parity_add` is a valid, harder alternative.)
- **Exec code cannot call a `proof fn` directly.** Wrap the call:
  `proof { lemma_even_xor_odd(i as nat); }` (R4), inside the loop body before the flip.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a lemma by induction on `n: nat` | `decreases n,` then `if n > 0 { l((n - 1) as nat); }` | R1 |
| termination of mutually recursive spec fns | `decreases n,` on each function of the group | R2 |
| how far Verus unfolds | each function of the group once per use (fuel 1) | R2 |
| one fact about both functions of the group | the induction hypothesis at `n - 1`, read the other way round | W1 |
| facts about two functions that call each other | one lemma whose `ensures` states both; one recursive call | R3 |
| induction on one argument of two | `decreases b,` and the call `l(a, (b - 1) as nat)` | W2 |
| a link the unfolding needs | call the lemma that states it, at the argument the unfolding reached | W2 |
| a lemma's fact in exec code | `proof { l(x as nat); }` before the code that needs it | R4 |
| a loop that computes a recursive spec fn | `invariant r == f(i as nat)`; a lemma call in the body for the step | R5 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
