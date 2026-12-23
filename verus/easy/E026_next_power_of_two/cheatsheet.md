# E026 · Next power of two: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `while` loops with invariants, `u32`/`u64`,
`spec fn`, `x as nat`, `proof { … }` blocks, loop isolation (the `requires` are not known inside a
loop: see ANNOTATION_EFFECTS.md). **New here:** ghost locals (`let ghost mut`) updated in proof
blocks, proving an `exists` from a witness, and a `decreases` measure that must stay `>= 0` after
the last pass.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E026` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied on an `exists\|j: nat\| …` clause | the verifier has no witness: no fact `r == f(t)` for a term `t` is known at the return | an invariant `r == f(k)` with a ghost `k` (R1), or `assert(r == f(t));` (R2) |
| invariant not satisfied at end of loop body | invariant + guard, then one pass of the body, do not give the invariant again | for an invariant on a ghost local: update the ghost in the body too (R1) |
| invariant not satisfied before loop | the invariant is false when the loop is entered | check it against the initial values of the loop variables |
| decreases not satisfied at end of loop | the measure did not shrink in one pass, or it went below 0 at the end of a pass | a measure with room to spare after the last pass (R3), or an invariant that makes each pass shrink it |
| loop must have a decreases clause | an exec `while` loop without `decreases` is rejected before any verification | add `decreases e` (R3) |
| possible arithmetic underflow/overflow | an exec `+ - *` may leave its type's range | a bound in `requires`, restated in the invariant |
| assertion failed | the asserted fact is not known there | the step that would supply it |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the trees `old(n)` is the parameter `n` (its value at the start of the function), and an `exists`
is printed without the type of its variable: `exists |j| …`.

---

## Part 1 · `next_pow2`

Statement: for `1 <= n <= 2^62`, return `r: u64` with `n <= r < 2 * n` and `r == pow2(k)` for some
`k: nat`, where `pow2(k)` is `2^k` (defined recursively in the problem). The bound on `n` makes
every doubling fit in `u64`.

### The exponent, only in the proof

**R1 · `let ghost mut k: nat = 0;` and `proof { k = k + 1; }`** change the **context**: `k` is a
**ghost local**, a value only the verifier tracks. It is erased from the compiled code, so it may
have a type the machine does not have (`nat`, `int`, `Seq<…>`), and invariants may mention it.
Exec code cannot assign it: a ghost update goes inside a `proof { … }` block. In a loop the ghost
can name an index the code never computes, so an invariant such as `x == f(k)` can say *which* `f`
value `x` is. Placeholders: the guide's `fives(j) = 5 * j`, an exec total `x: u64` that grows by 5
per pass, a countdown `c: u32`, and the ghost `k` counting the passes.

| Experiment | Verifier |
|---|---|
| off R1 `x == fives(k),` | ✗ postcondition `exists\|j: nat\| x == fives(j),` |
| off R1 `proof { k = k + 1; }` | ✗ invariant maintained `x == fives(k),` |
| probe `assert(x == fives(k));` | ✓ known |

Without the invariant, `k` is forgotten by the loop (like any variable the loop changes), so no
witness is left for the `exists`. Without the update, `k` stays 0 while `x` grows.

### Proving an `exists`

**R2 · `assert(r == fives(t));`** changes the **context**, and it is how an `exists` gets proved. To
prove `exists|j: nat| r == fives(j)` the verifier needs a **witness**: a term `t` with
`r == fives(t)` known. It does not search for `t` by itself, even when the arithmetic makes it
obvious (`r % 5 == 0` is known and still not enough). Once `r == fives(t)` is in the context, the
pattern `fives(j)` matches it and `j := t`. That is why the guide uses a spec fn `fives(j)` rather
than a bare `5 * j`, and why `pow2(k)` works in the exercise. After a loop, an invariant
`x == fives(k)` with a ghost `k` (R1) is such a fact. Placeholders: `a: u32`, `r == 5 * a`.

| Experiment | Verifier |
|---|---|
| probe `assert(r % 5 == 0);` | ✓ known |
| off R2 `assert(r == fives(a as nat));` | ✗ postcondition `exists\|j: nat\| r == fives(j),` |

### Termination

**R3 · `decreases e`** on a `while` loop changes the **goal list**: at the end of every pass, `e`
must be smaller than at the start of that pass **and still `>= 0`**. So `e` must stay `>= 0` after
the **last** pass too, the one that makes the guard false. A loop `while x < n` that steps past `n`
cannot use `n - x`: after the last step it may be negative. Add the slack one step can overshoot
by: `x` grows by 3 from below `n`, so it ends at most at `n + 2`, and `n + 2 - x` stays `>= 0`.
Placeholders: `n: u32`, `x: u64` growing by 3.

| Experiment | Verifier |
|---|---|
| off R3 `decreases n + 2 - x,` | ✗ termination `while x < n as u64` |
| probe `assert(n - x >= 0);` | ✗ unknown |
| probe `assert(n + 2 - x >= 0);` | ✓ known |
| probe `x = x + 1;` | ✗ termination `while x < n as u64` |

Without `decreases` the loop is rejected outright ("loop must have a decreases clause"). The two
assert probes sit at the end of the body: `n - x` is not known to be `>= 0` there, `n + 2 - x` is.
The last probe makes one pass add 4, which can end at `n + 3`: the measure `n + 2 - x` can then
be `-1`, and the same termination error appears.

### Worked combinations

**W1 · R1 + R2 + R3:** the smallest multiple of 5 that is `>= n`, by adding 5 to `x`. The ghost `k`
counts the passes, so `x == fives(k)` is an invariant (R1), and after the loop it is the witness
for the `exists` (R2). `x < n + 5` is kept for the upper bound, and the measure `n + 4 - x` has
the slack one step of 5 can overshoot by (R3).

| Experiment | Verifier |
|---|---|
| off W1 `x == fives(k),` | ✗ postcondition `exists\|j: nat\| x == fives(j),` · ✘ `x == fives(j)` |
| off W1 `x < n + 5,` | ✗ postcondition `x < n + 5,` · ✘ `x < old(n) + 5` |
| off W1 `proof { k = k + 1; }` | ✗ invariant maintained `x == fives(k),` |

The exercise has the same shape with doubling instead of adding: the overshoot is bounded by
`2 * n` rather than by `n + 4`, and two more facts are needed, the restated `requires` (so `p * 2`
cannot overflow) and `p >= 1` (so doubling makes `p` grow).

## Traps

- **`n - p` is not a measure** (R3): on the last pass `p` can jump past `n`, and the measure must
  stay `>= 0` after every pass. Measure the distance to a bound that `p` never passes.
- **`pow2(k) >= 1` is not known by itself.** Without `1 <= p` in the invariant the verifier cannot
  show that doubling makes `p` grow, and the measure fails ("decreases not satisfied").
- **`requires` are forgotten inside loops.** Restate `1 <= n <= 0x4000_0000_0000_0000` in the
  invariant, or `p * 2` may overflow ("possible arithmetic underflow/overflow").
- **Update the ghost with the exec variable** (R1): doubling `p` without `k = k + 1` breaks
  `p == pow2(k)` at the end of the body.
- **Ghost updates go in `proof { … }`** (R1). The ghost `k` is not in the compiled code, so it may
  be a `nat`, and nothing about it can overflow.
- **The `exists` needs a witness** (R2): `p == pow2(k)` in the invariant supplies it; without it
  the postcondition fails even though `p` is a power of two.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a value only the proof needs | `let ghost mut k: nat = 0;` | R1 |
| change it | `proof { k = k + 1; }` | R1 |
| relate it to an exec variable | `invariant x == f(k),` | R1 |
| prove `exists\|j: nat\| r == f(j)` | have `r == f(t)` known: an invariant with a ghost `t`, or `assert(r == f(t));` | R2 |
| a loop that steps past its bound terminates | `decreases bound + slack - x` (still `>= 0` after the last step) | R3 |
| a `requires` fact inside the loop | restate it in the invariant | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
