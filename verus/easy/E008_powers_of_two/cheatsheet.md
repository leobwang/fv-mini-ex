# E008 · Powers of two: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `spec fn`, `proof fn` with `requires`/`ensures`, `assert`, the types
`nat` (integers `>= 0`) and `int` (all integers), both unbounded. **New here:** a recursive
`spec fn` with a `decreases` clause, and subtraction on `nat` with the cast `as nat`.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E008` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| recursive function must have a decreases clause (pointing at the signature) | the function calls itself, and Verus accepts recursion only with a termination measure | `decreases n,` between the signature and the body (R1) |
| could not prove termination (pointing at a recursive call) | the call's argument is not shown smaller than `n` | call one step down, and make the base case cover every `n` where the argument would be negative (R2, W1) |
| mismatched types: expected `nat`, found `int` | `n - 1` on a `nat` is an `int`; a `nat` parameter needs a `nat` | `(n - 1) as nat` (R2) |
| expected `,` (on an `assert` with a cast) | `x as nat < y` does not parse | parenthesise the cast: `((n - 1) as nat) < n` |
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | the definition, unfolded one level, does not give that clause | fix the base value or the recursive case of the definition |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the trees Verus writes `(n - 1) as nat` as `clip(nat, n - 1)`, and the parameter `n` of a
`proof fn` as `old(n)`.

---

## Part 1 · `pow2`

Statement: define `pow2(n)`, which is `2^n` for every `n: nat`, as a recursive `spec fn`. The
frozen lemma `pow2_facts` pins the definition down: `pow2(0) == 1`, and
`pow2(n) == 2 * pow2(n - 1)` for `n > 0`.

### Recursion needs a measure

**R1 · `decreases n,`** changes the **goal list**. Verus accepts a recursive `spec fn` only with a
termination measure; with it, every recursive call adds a goal: the call's argument is smaller
than `n` (for a `nat` it is `>= 0` by itself). The clause goes between the signature and the body.
Once defined, each use of the function unfolds **one level** by itself, so a fact one level deep
needs no proof, while a concrete value several levels deep is not known (E009 and E077 unfold
further). Placeholders: `r1_tri(n) = 0 + 1 + … + n`, `n: nat`.

| Experiment | Verifier |
|---|---|
| off R1 `decreases n,` | ✗ termination `spec fn r1_tri(n: nat) -> nat` |
| probe `spec fn r1_loop(n: nat) -> nat decreases n, { if n == 0 { 0 } else { 1 + r1_loop(n) } }` | ✗ termination `1 + r1_loop(n)` |
| probe `assert(r1_tri(0) == 0);` | ✓ known |
| probe `assert(r1_tri(n + 1) == n + 1 + r1_tri(n));` | ✓ known |
| probe `assert(r1_tri(3) == 6);` | ✗ unknown |

Without the clause the error is "recursive function must have a decreases clause". The `r1_loop`
probe has a measure but calls itself at the same `n`, so its termination goal fails ("could not
prove termination"). The last two probes are why `pow2_facts` needs no proof: each of its clauses
is `pow2` unfolded one level.

### Subtraction on `nat`

**R2 · `(n - 1) as nat`, exact where `n > 0` is known.** On `nat`, `n - 1` is an `int` (it may be
`-1`), so it cannot be passed where a `nat` is expected; the first probe shows that type error.
`as nat` converts it back, and the result is `n - 1` only where `n > 0` is known; for a negative
value the cast is unspecified, not `0`. The step you toggle is not the cast but the fact `n > 0`
that the cast depends on: it changes the **context**, and without it `(n - 1) as nat < n` is not
provable. In a recursive `spec fn` the `else` branch of `if n == 0` supplies `n > 0` in the same
way, which is what makes the call's termination goal provable. Placeholders: `n: nat`.

| Experiment | Verifier |
|---|---|
| off R2 `n > 0,` | ✗ postcondition `((n - 1) as nat) < n,` |
| probe `let m: nat = n - 1;` | ✗ does not compile: mismatched types, expected nat, found int |
| probe `assert(((n - 1) as nat) == n - 1);` | ✓ known |

### Worked combinations

**W1 · R1 + R2:** `w1_half(n) = n / 2`, computed by stepping down 2 at a time. The call is at
`(n - 2) as nat`, so the base case must cover every `n` where `n - 2` would be negative: `n < 2`,
not just `n == 0`. With `n == 0` as the base, the call at `n = 1` is `(-1) as nat`, which is not
known to be smaller than `1`.

| Experiment | Verifier |
|---|---|
| off W1 `decreases n,` | ✗ termination `spec fn w1_half(n: nat) -> nat` |
| probe `spec fn w1_bad(n: nat) -> nat decreases n, { if n == 0 { 0 } else { 1 + w1_bad((n - 2) as nat) } }` | ✗ termination `1 + w1_bad((n - 2) as nat)` |

The exercise is simpler: it steps down 1, so `n == 0` is the right base case.

## Part 2 · `pow2_facts`

Statement: `pow2(0) == 1`, and `n > 0 ==> pow2(n) == 2 * pow2((n - 1) as nat)`. Nothing to write:
the empty body verifies once `pow2` is right, because each clause is `pow2` unfolded one level
(R1's last probes). If it fails, the ✘ in the tree says which clause, and so whether the base value
or the recursive case of `pow2` is wrong.

## Traps

- **`decreases` goes between the signature and the body,** i.e. on the line just below the frozen
  region (`// END SPEC`), before `{` (R1).
- **`n - 1` on a `nat` is an `int`.** Passing it where a `nat` is expected is a type error; write
  `(n - 1) as nat` (R2).
- **The cast is exact only where `n > 0` is known** (R2). Put the recursive call in the branch that
  knows it; a cast of a negative number is unspecified, and the termination goal fails (W1).
- **Parenthesise a cast before `<`:** `(n - 1) as nat < n` gives "expected `,`"; write
  `((n - 1) as nat) < n`.
- **A spec fn unfolds one level by itself** (R1). That is enough for `pow2_facts`; a concrete value
  such as `pow2(3) == 8` would need more.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a recursive spec fn on `nat` | `spec fn f(n: nat) -> nat decreases n, { if n == 0 { … } else { … f((n - 1) as nat) … } }` | R1 |
| where `decreases` goes | between the signature and `{` | R1 |
| `n - 1` as a `nat` | `(n - 1) as nat`, where `n > 0` is known | R2 |
| a step of 2 | base case `n < 2`, call at `(n - 2) as nat` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
