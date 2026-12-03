# E017 · Triangular closed form: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: exec `fn` with `requires`/`ensures`, `u16`/`u32`/`u64`, `spec fn`,
`proof fn`, `assert`. E016 (*Square of a u32*): `assert(F) by (nonlinear_arith) requires A;` bounds
a product before it is computed, with the narrow bound of a widened copy restated in `requires`
(R2 reviews it). **New here:** calling a `proof fn` from exec code with a `proof { }` block (R1).

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E017` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under the `ensures`) | the context at the return does not link the exec result to the recursive spec fn | call the lemma that gives the closed form, in a `proof { }` block (R1) |
| possible arithmetic underflow/overflow (on a `*` of widened values) | the solver cannot show the product stays in the type's range: it does not multiply bounds | bound the product first with `by (nonlinear_arith)` (R2) |
| possible arithmetic underflow/overflow (on a `+` or `*` of the narrow type) | the result may leave the narrow type's range | widen first with `as u64` (R2) |
| assertion failed (on a `by (nonlinear_arith)` assert) | the prover's own `requires` and the variables' types do not imply the bound | restate the narrow bound in `requires` (R2) |
| error: The Verus types 'nat' and 'int' can only be used in ghost code (a compile error, before any verification) | exec code called a `proof fn` directly: its `n as nat` argument is ghost | wrap the call in `proof { … }` (R1) |
| error[E0308]: mismatched types, expected `nat`, found `u32` | a lemma over `nat` was given a machine integer | pass `n as nat` |

In the ✔/✘ tree `tmp%` is the left factor of the product (here `y`), `clip(u32, y + 2)` is `y + 2`
as a `u32`, and `4294967296` is 2^32 (in the probe on `u16`: `clip(u16, x + 2)` and `65536` = 2^16;
in the exercise without SKELETON step 3: `clip(u64, m + 1)` and `18446744073709551616` = 2^64).
`old(n)` is the argument `n`.

---

## Part 1 · `tri_fast`

Statement: for `n: u32`, return `r: u64` with `r == tri(n)`, where `tri(n) = 0 + 1 + … + n` is a
recursive `spec fn`, computed in O(1) as `n * (n + 1) / 2`. The provided `lemma_tri` proves
`2 * tri(n) == n * (n + 1)`.

### Calling a lemma from exec code

**R1 · `proof { lemma(x); }`** changes the **context**. A `proof { }` block inside an exec fn is
ghost code: it is erased when compiling, and it may call a `proof fn`, which exec code itself may
not. The call makes the lemma's `requires` at `x` a goal and its `ensures` at `x` known, for the
rest of the function. A closed form for a recursive spec fn (`dbl(n) == 2 * n` in the guide,
`2 * tri(n) == n * (n + 1)` in the exercise) needs induction, which the verifier does not do by
itself; the lemma did it once, and the call brings the result here. Placeholders: `n: u32`, the
guide's `dbl(n) = 2 + … + 2` (`n` times) with `lemma_dbl` proving `dbl(n) == 2 * n`.

| Experiment | Verifier |
|---|---|
| probe `assert(dbl(n as nat) == 2 * n);` | ✗ unknown |
| off R1 `lemma_dbl(n as nat);` | ✗ postcondition `r == dbl(n as nat),` |

The probe sits before the proof block: there the closed form is not yet known.

### A product that fits

**R2 · widening and `assert(F) by (nonlinear_arith) requires A;`** change the **goal**: an exec
`*` must stay in its type's range, and the solver does not multiply bounds by itself. Widen the
factors first (`x as u32`), then prove the bound `F` with the nonlinear prover. That prover sees
**only** its own `requires` and the **type** of each variable in `F`: after `let y = x as u32;`
the type of `y` says only `y < 2^32`, so the `u16` bound must be restated as
`requires y <= u16::MAX`. Afterwards `F` is known and covers the overflow goal. Placeholders:
`x: u16`, `y = x as u32`, the product `y * (y + 2)`, at most `(2^16 - 1)(2^16 + 1) = 2^32 - 1`.

| Experiment | Verifier |
|---|---|
| probe `let bad: u16 = x * (x + 2);` | ✗ overflow `x + 2` · ✗ overflow `x * (x + 2)` · ✘ `tmp% * clip(u16, x + 2) < 65536` |
| probe `assert(y * (y + 2) <= u32::MAX) by (nonlinear_arith);` | ✗ unknown |
| off R2 `assert(y * (y + 2) <= u32::MAX) by (nonlinear_arith) requires y <= u16::MAX;` | ✗ overflow `y * (y + 2)` · ✘ `tmp% * clip(u32, y + 2) < 4294967296` |

The exercise uses both: `m = n as u64`, a bound on `m * (m + 1)` with `m <= u32::MAX` restated,
and the lemma call that makes `m * (m + 1) / 2` equal to `tri(n)`. Dividing by the literal `2` is
linear, so it needs no help.

## Traps

- **Exec code cannot call a `proof fn` directly** (R1). `lemma_tri(n as nat);` outside a proof
  block is a compile error ("The Verus types 'nat' and 'int' can only be used in ghost code");
  wrap it: `proof { lemma_tri(n as nat); }`.
- **The lemma's argument is a `nat`.** `lemma_tri(n)` gives "mismatched types: expected `nat`,
  found `u32`"; pass `n as nat`.
- **Compute on `u64`, not `u32`** (R2). On `u32` both `n + 1` and `n * (n + 1)` can overflow;
  widen with `let m = n as u64;` first.
- **The nonlinear prover forgets the narrow range of a widened copy** (R2). An assert on `m`
  without `requires m <= u32::MAX` fails with "assertion failed".
- **Not forced by the checker:** the bound can also be stated on the `u32` argument itself,
  `assert(n * (n + 1) <= u64::MAX) by (nonlinear_arith);`, with no `requires` (the type of `n`
  bounds it). Either form verifies.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| call a lemma from exec code | `proof { lemma_dbl(n as nat); }` | R1 |
| a narrow value as a wide one | `let y = x as u32;` | R2 |
| bound a product of widened values | `assert(y * (y + 2) <= u32::MAX) by (nonlinear_arith) requires y <= u16::MAX;` | R2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
