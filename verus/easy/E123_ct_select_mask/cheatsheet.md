# E123 · Constant-time select: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `let`, `u32`/`u64`, and E029/E107's
`assert(F) by (bit_vector);` (the bit-vector solver proves facts about `&`, `|`, `^`, `!`, `<<`,
`>>`). **New here:** the constant-time discipline (a `BANNED:` line of branching keywords), the
mask-select idiom, `!` as bitwise NOT, one bit-vector implication per mask value, and stating a
bit-vector fact about the expression a `let` bound rather than about the variable.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E123` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the end does not imply that clause; here, usually a mask value with no bit-vector fact | one `by (bit_vector)` assert per mask value (R2) |
| assertion failed | a plain `assert` about `&`, `\|`, `!` went to the ordinary solver, which does not know what they compute | add `by (bit_vector)` (R1) |
| bitvector assertion not satisfied | the bit-vector solver could not prove the fact: it is false for some mask (no `m == K ==>` on the left), or it mentions a `let` variable the solver cannot see | put the case on the left of `==>` (R2), and write the expression instead of the variable (R1) |
| `./check`: `line N: banned for this problem: if` | the file uses a name from the `BANNED:` line outside the spec, in code or in a proof (comments are fine) | compute the result with `&`, `\|`, `!` only |

In the ✔/✘ tree `old(x)` is the parameter `x` as it was passed in.

---

## Part 1 · `ct_select`

Statement: `mask` is all zeros (`0`) or all ones (`u64::MAX`, 64 one bits). Return `a` when `mask`
is all ones and `b` when it is all zeros. In cryptographic code `mask` is computed from a secret (a
key bit, the result of a comparison), and the selection must take the same instructions and the
same time either way: a branch on the secret runs a different path, and an attacker who can time
it, or watch the branch predictor or the cache, learns the secret. So the result is computed
**without branching**. The `BANNED:` line enforces this syntactically, everywhere outside the spec,
proofs included: `if` and `match`, the loops `while`, `loop`, `for`, the short-circuiting `&&`
and `||`, and `usize`, which a lookup `[b, a][i]` indexed by the secret would need (the address it
loads depends on the secret, which leaks through the cache). The spec itself may use `if`: it says
*what* is returned, not how. This is the warm-up for the constant-time conditional swap (M179)
and the oblivious table lookup (M181).

### A mask identity

**R1 · `assert(F) by (bit_vector);` about an expression** changes the **context**. The ordinary
solver does not know what `&`, `|` or `!` compute, not even `x & u32::MAX == x`. The bit-vector
solver proves it, and afterwards the ordinary solver knows it. Write `F` about the expression
itself, not about the variable a `let` bound to it: the bit-vector solver does not see the `let`,
so for it `r` is any `u32`. The ordinary solver does see the `let`, so the fact about the
expression carries over to `r`, with no `requires r == …` needed. Placeholders: `x: u32`,
`r = x & u32::MAX`.

| Experiment | Verifier |
|---|---|
| probe `assert(r == x);` | ✗ unknown |
| probe `assert(r == x) by (bit_vector);` | ✗ unknown |
| off R1 `assert((x & u32::MAX) == x) by (bit_vector);` | ✗ postcondition `r == x` |

The second probe fails with "bitvector assertion not satisfied": `r` is unknown to that solver.

### One fact per mask value

**R2 · `assert(m == K ==> F) by (bit_vector);`** changes the **context**. A mask that is a
variable can be `0` or `u32::MAX`, and `x & m` is `x` in one case and `0` in the other, so no single
equation holds for both. Put each case on the left of an implication: the bit-vector solver proves
it for every `m`, and the ordinary solver applies it wherever `m == K` is known, including under a
`requires m == 0 || m == …` with one implication per side. Since `&&` is banned, each case is its
own assert. Placeholders: `m x: u32`, `r = x & m`.

| Experiment | Verifier |
|---|---|
| probe `assert((x & m) == x) by (bit_vector);` | ✗ unknown |
| off R2 `assert(m == u32::MAX ==> (x & m) == x) by (bit_vector);` | ✗ postcondition `m == u32::MAX ==> r == x` · ✘ `r == old(x)` |
| off R2 `assert(m == 0 ==> (x & m) == 0) by (bit_vector);` | ✗ postcondition `m == 0 ==> r == 0` · ✘ `r == 0` |

The probe claims `x & m == x` for every mask; it is false for `m == 0`, so the bit-vector solver
rejects it.

### The complement mask

**R3 · `!m`** is bitwise NOT in Rust (C writes `~m`): it flips every bit, so `!0` is all ones and
`!u32::MAX` is `0`. Then `x & !m` keeps `x` exactly where `x & m` drops it. The ordinary solver
does not know this either, even for the constant `!0u32`, so it changes the **context** only
through a bit-vector assert, one per mask value as in R2. Placeholders: `m x: u32`, `r = x & !m`.

| Experiment | Verifier |
|---|---|
| probe `assert(!0u32 == u32::MAX);` | ✗ unknown |
| off R3 `assert(m == 0 ==> (x & !m) == x) by (bit_vector);` | ✗ postcondition `m == 0 ==> r == x` · ✘ `r == old(x)` |
| off R3 `assert(m == u32::MAX ==> (x & !m) == 0) by (bit_vector);` | ✗ postcondition `m == u32::MAX ==> r == 0` · ✘ `r == 0` |

### Worked combinations

**W1 · R1 + R2 + R3:** another branch-free select on `u32`, `r = (a | !m) & (b | m)`. With `m` all
ones it is `(a | 0) & (b | all ones) == a`; with `m == 0` it is `(a | all ones) & (b | 0) == b`. One
bit-vector assert per mask value, each about the expression `r` was bound to.

| Experiment | Verifier |
|---|---|
| off W1 `assert(m == u32::MAX ==> ((a \| !m) & (b \| m)) == a) by (bit_vector);` | ✗ postcondition `m == u32::MAX ==> r == a` · ✘ `r == old(a)` |
| off W1 `assert(m == 0 ==> ((a \| !m) & (b \| m)) == b) by (bit_vector);` | ✗ postcondition `m == 0 ==> r == b` · ✘ `r == old(b)` |

The exercise has W1's shape on `u64`, with the other classic formula: keep `a` where the mask has
ones (R2) and `b` where its complement has ones (R3), and join the two halves with `|`. Its
`requires mask == 0 || mask == u64::MAX` lets the ordinary solver turn the two implications into
the `if` of the postcondition.

## Traps

- **No branches anywhere outside the spec**, proofs included: `if`, `match`, loops, `&&` and `||`
  are banned, so two cases need two separate asserts, not one joined with `&&`. `forall` is fine
  (the ban matches whole words only).
- **The bit-vector solver does not see `let`** (R1). `assert(… r == a) by (bit_vector)` fails;
  write the expression `r` was bound to.
- **A fact true for one mask only needs its case on the left** (R2): `mask == u64::MAX ==> …`.
  Without it the solver also tries the other mask and rejects the claim.
- **`!` on an integer is bitwise NOT**, not logical negation; Rust has no `~`.
- **Rust's `&` and `|` bind tighter than `==`** (unlike C), so `a & m == a` already means
  `(a & m) == a`. Parenthesise anyway: it reads the same in both languages.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a bit fact about a `let` value | state it about the expression: `assert((x & u32::MAX) == x) by (bit_vector);` | R1 |
| a fact that holds for one mask value | `assert(m == u64::MAX ==> (x & m) == x) by (bit_vector);` | R2 |
| the complement mask | `!m` (bitwise NOT; `x & !m` keeps `x` where `m` is 0) | R3 |
| branch-free select of `a` (mask all ones) or `b` (mask 0) | `(a & m) \| (b & !m)`, or `(a \| !m) & (b \| m)` | R2, R3, W1 |
| both mask values | two asserts, one per value (`&&` is banned) | R2, W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
