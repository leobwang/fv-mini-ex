# E011 · Remainder by subtraction: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `let mut`, `u32`/`u64`, `spec fn` with
`decreases`, `x as nat`. **New here:** `while` loops with `invariant` and `decreases`, and loop
isolation (the `requires` are not known inside a loop).

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E011` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows after the loop (the invariants and the negated guard) does not imply that clause | an invariant that carries the missing fact through the loop (R1) |
| invariant not satisfied at end of loop body | invariant + guard at the top of the body, then the body, do not give the invariant again | a stronger invariant, or a step in the body |
| invariant not satisfied before loop | the invariant is false at the start | fix the start values or the invariant |
| loop must have a decreases clause, before any verification | an exec `while` has no `decreases` | add `decreases e` (R2) |
| decreases not satisfied at end of loop | one pass is not shown to make the measure smaller while keeping it `>= 0` | a fact the loop forgot, restated in the invariant (R3), or a better measure |
| possible arithmetic underflow/overflow | an exec `+ - *` may leave its type's range | a bound from the guard or the invariant |

---

## Part 1 · `rem_loop`

Statement: return `rem(n, d)` for `n: u64` and `d: u64` with `d > 0`, where the frozen `spec fn rem`
is the remainder of `n` divided by `d`, defined by subtraction: `rem(n, d) = n` when `d == 0` or `n < d`,
and `rem(n - d, d)` otherwise (here always with `d > 0`). The body is a `while` loop that keeps subtracting `d`.

### The loop

**R1 · `while cond invariant J`** changes the **goal list**: three goals replace the loop. `J` must
hold before the first pass; one pass of the body, started from `J` and `cond`, must give `J` again;
and the code after the loop is proved from `J` and `!cond` only. Every other fact about a variable
the loop changes is forgotten. Placeholders: `n: u32`, the counter `c: u32`.

| Experiment | Verifier |
|---|---|
| off R1 `invariant c <= n,` | ✗ postcondition `c == n` |
| probe `assert(c < n);` | ✓ known |
| probe `assert(c >= n);` | ✓ known |

The probes show the guard: `c < n` at the top of the body, `!(c < n)` after the loop. Without the
invariant, after the loop the verifier knows only `c >= n`.

**R2 · `decreases e`** on a `while` loop changes the **goal list**: one more goal per pass, "`e` is
smaller after the pass than before, and still `>= 0`", which proves that the loop ends. An exec
`while` without it is rejected before verification starts. Placeholders: the countdown `k: u32`.

| Experiment | Verifier |
|---|---|
| off R2 `decreases k,` | ✗ termination `while k > 0` |

**R3 · loop isolation** changes the **context** inside a loop: the function's `requires` are not
known in the body, and the `decreases` goal is proved from the invariant, the guard and the body
alone. A precondition the loop needs is restated in the invariant, where it holds trivially before
the first pass. Placeholders: `lim: u32`, the step `s: u32` with `requires s > 0`, the counter
`x: u64`.

| Experiment | Verifier |
|---|---|
| off R3 `invariant s > 0,` | ✗ termination `while x < lim as u64` |

Without `s > 0` the verifier cannot rule out `s == 0`, where `x` never grows. The measure is
`lim + s - x` rather than `lim - x`: the last pass may take `x` past `lim`, and the measure must stay
`>= 0`.

### Worked combinations

**W1 · R1 + R2:** compute `odd_part(n)` (`n` with every factor 2 divided out; `odd_part(0) == 0`) by
halving `x` while it is even and nonzero. The invariant says that the answer has not changed:
`odd_part(x) == odd_part(n)`. After the loop `!cond` says `x` is 0 or odd, where `odd_part(x) == x`.

| Experiment | Verifier |
|---|---|
| off W1 `invariant odd_part(x as nat) == odd_part(n as nat),` | ✗ postcondition `y == odd_part(n as nat)` |
| probe `assert(x == 0 \|\| x % 2 == 1);` | ✓ known |

The exercise has the same shape: a loop that changes a variable without changing the answer, an
invariant that says so, and a guard whose negation is the base case of the spec function.

## Traps

- **`requires` are forgotten inside loops** (R3). `d > 0` must be restated in the invariant, or
  `decreases r` fails: with `d == 0`, `r - d` would not be smaller.
- **After the loop only the invariants and the negated guard are known** (R1). The negated guard
  `r < d` is the case where `rem(r, d) == r`; the invariant must connect `rem(r, d)` to the answer.
- **`r - d` cannot underflow**: the guard `r >= d` is known at the top of the body.
- **Casts in spec code.** `rem` takes `nat`: write `rem(r as nat, d as nat)`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a loop with facts that survive it | `while cond invariant J1, J2, decreases e, { … }` | R1 |
| prove the loop ends | `decreases e` (smaller after each pass, `>= 0`) | R2 |
| a `requires` fact inside the loop | restate it in the invariant | R3 |
| "the answer has not changed" | `invariant f(x as nat) == f(n as nat)` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
