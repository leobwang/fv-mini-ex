# M025 · Multi-limb addition with carry (mpn_add_n): cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `for` loops with invariants, `u32`/`u64`,
`Vec` and its view `v@`, `spec fn`, `proof fn`; M014 (loop isolation: a `requires` the loop needs is
restated in the invariant); M015 (`Vec::push` with `r.len() == i`); M018 (`=~=` facts about
prefixes, for a spec fn that peels off `s.drop_last()`); M019 and M021
(`assert … by (nonlinear_arith) requires …`). R3, R6 and R7 recall those. **New here:** a carry
chain without a wider type: `wrapping_add` and the carry test `s < x` (R1); why a carry stays a bit
(R2); a little-endian value spec with a weight per limb, unfolded on a prefix and after a `push`
(R3, R4); multiplying a limb equation by the limb's weight (R5).

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree. For a postcondition, fix the clause under `failed this postcondition`, not every `✘` |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M025` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | at that return, what the verifier knows does not imply that clause | for `r.1 <= 1`: the invariant `c <= 1` (R2); for the value clause after the loop: the full-prefix step (R6) |
| invariant not satisfied at end of loop body | the value invariant is not re-proved for `i + 1` | one of the body's proof steps is missing: R4 (the push), R3 (each prefix) or R5 (the weight) |
| possible arithmetic underflow/overflow | an exec `+` may leave `u64` | add with `wrapping_add` and test for the carry (R1) |
| precondition not satisfied (pointing into `std_specs/vec.rs`) | an index `b[i]` is not known to be below `b.len()` | restate `a.len() == b.len()` in the invariant (R7). Plain `./check` prints the last 25 lines and only the message and location of each earlier error; `./check -v verus M025` shows every error in full |
| assertion failed (on a `by (nonlinear_arith)` assert) | its `requires` do not imply it: the block sees nothing else | list the limb equation in its `requires` (R5) |
| requires not satisfied (on the `requires` of a `by (nonlinear_arith)` assert) | the limb equation listed there is not known at that point | check that the second carry test is `s < s1`, not `s < x` (R1) |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts | for a postcondition, fix the clause under `failed this postcondition`; the tree can mark ✘ other clauses too |

In the trees Verus writes `v.len()` as `spec_vec_len(v)`, `v@` as `v.view()`, and every parameter
as `old(x)` (for a by-value or `&` parameter that is just `x` as passed in). Literals are decimal:
`4294967296` is 2^32 and `18446744073709551616` is 2^64. `✗ overflow` is this file's short name for
Verus's "possible arithmetic underflow/overflow".

---

## Part 1 · `add_n`

Statement: a number is a `Vec<u64>` of limbs, least significant first. With `B = 2^64`,
`base_pow(k) = B^k` is the weight of limb `k`, and `value(s) = s[0] + s[1]*B + … + s[n-1]*B^(n-1)`
is defined by peeling off the last limb: `value(s) = value(s.drop_last()) + s.last() * base_pow(n - 1)`.
`add_n` adds two numbers of the same length `n` and returns the `n` sum limbs `r.0` and the carry
out of the top limb `r.1`, so `value(r.0) + r.1 * B^n == value(a) + value(b)` and `r.1 <= 1`. This
is `mpn_add_n`, the `n`-limb add of GMP (the GNU Multiple Precision Arithmetic Library), with equal
lengths, a fresh output and no aliasing. `u128` and `i128` are
banned: each limb is computed in `u64`, with the carry detected.

### One limb with its carry

**R1 · `let s = x.wrapping_add(y);` and the carry test `s < x`** change the **context**. vstd's spec
of `wrapping_add` (for `u32`) is a linear case split: `if x + y > u32::MAX { x + y - 2^32 } else
{ x + y }`, and it adds no overflow goal. The true sum `x + y` is below `2^33`, so it wrapped at
most once, and it wrapped exactly when `s` came out below `x`. After `if s < x { c = 1; }` the
verifier knows `x + y == s + c * 2^32` by itself: both branches of the spec are linear, so no step
is needed for the arithmetic. Placeholders: `x y: u32`, the
result `(carry, low word)`, high first.

| Experiment | Verifier |
|---|---|
| probe `let bad: u32 = x + y;` | ✗ overflow `let bad: u32 = x + y;` · ✘ `x + y < 4294967296` |
| probe `assert(s == x + y);` | ✗ unknown |
| probe `assert(s < x <==> x + y >= 0x1_0000_0000);` | ✓ known |
| off R1 `if s < x { c = 1; }` | ✗ postcondition `r.0 * 0x1_0000_0000 + r.1 == x + y` · ✘ `r.0 * 4294967296 + r.1 == old(x) + old(y)` |

In the exercise a limb has three inputs, `x + y + c`. Do it in two wrapping adds, each followed by
its own test: `s1 = x.wrapping_add(y)` with carry `s1 < x`, then `s = s1.wrapping_add(c)` with carry
`s < s1`. Then `x + y + c == s + (c1 + c2) * 2^64` is known with no step.

**R2 · a bound on the incoming carry (here a borrow), `requires b <= 1`,** changes the **context**.
With it, the two borrows of one limb are never both 1, so the outgoing borrow `b1 + b2` is again a
bit. The limb equation holds without the bound, since `wrapping_sub`'s spec (`x - y`, plus `2^32`
when that is negative) is exact for any `b`; only the bound on the outgoing borrow is lost. The guide shows the subtraction (GMP's `mpn_sub_n`
limb); for addition the reason is the same: when `x + y` wraps, `s1 <= 2^64 - 2`, so `s1 + c` with
`c <= 1` cannot wrap again. Placeholders: `x y b: u32`, the result `(borrow, difference)`, high
first.

| Experiment | Verifier |
|---|---|
| off R2 `b <= 1,` | ✗ postcondition `r.0 <= 1` · ✘ `r.0 <= 1` |
| probe `assert(b1 + b2 <= 1);` | ✓ known |

In a carry chain the bound is a loop invariant, `c <= 1`, and it is kept by itself: the new carry
`c1 + c2` is `<= 1` whenever the old `c` was.

### The value of a prefix

**R3 · `assert(s.subrange(0, k + 1).drop_last() =~= s.subrange(0, k));`** changes the **context**.
`big` (the guide's `value`) peels off the last limb, so unfolding it on the prefix of length `k + 1`
needs "that prefix without its last limb is the prefix of length `k`". The verifier does not see that
by itself (M018). Afterwards `big(s.subrange(0, k + 1)) == big(s.subrange(0, k)) + s[k] * radix(k)`.
Placeholders: `s: Seq<u32>`, `0 <= k < s.len()`, `radix(k) = (2^32)^k` (the guide's `base_pow`).

| Experiment | Verifier |
|---|---|
| off R3 `assert(s.subrange(0, k + 1).drop_last() =~= s.subrange(0, k));` | ✗ postcondition `big(s.subrange(0, k + 1)) == big(s.subrange(0, k)) + s[k] * radix(k as nat)` |

**R4 · `assert(s.push(x).drop_last() =~= s);`** changes the **context**: the same unfolding for a
sequence that grew by a `push`. Afterwards `big(s.push(x)) == big(s) + x * radix(s.len())`: the new
limb sits at the top position, with that position's weight. The next weight unfolds by itself:
`radix(k + 1) == 2^32 * radix(k)` needs no step (the probe). In the exercise, write the step before
`r.push(s)` as `assert(r@.push(s).drop_last() =~= r@);`. Placeholders: `s: Seq<u32>`, `x: u32`.

| Experiment | Verifier |
|---|---|
| off R4 `assert(s.push(x).drop_last() =~= s);` | ✗ postcondition `big(s.push(x)) == big(s) + x * radix(s.len())` |
| probe `assert(radix(s.len() + 1) == 0x1_0000_0000 * radix(s.len()));` | ✓ known |

### Scaling a limb equation by its weight

**R5 · `assert(F) by (nonlinear_arith) requires A;`** changes the **goal**: `F` is proved from `A`
alone, with reasoning about products that Verus does not do otherwise. Here `A` is a limb equation
`x + c == s + c2 * 2^32` and `F` is that equation multiplied by the limb's weight `p`, written out
term by term. The unfolded values speak about `x * p` and `c * p` separately, and Verus does not
distribute `p` over a sum by itself. The block sees only its `requires`, so the limb equation must be
listed; it is known at that point (R1), so listing it costs nothing. Placeholders: `x c s c2 p: int`.

| Experiment | Verifier |
|---|---|
| probe `assert(x * p + c * p == s * p + c2 * (0x1_0000_0000 * p));` | ✗ unknown |
| probe `assert(x * p + c * p == s * p + c2 * (0x1_0000_0000 * p)) by (nonlinear_arith);` | ✗ unknown |
| off R5 `assert(x * p + c * p == s * p + c2 * (0x1_0000_0000 * p)) by (nonlinear_arith) requires x + c == s + c2 * 0x1_0000_0000;` | ✗ postcondition `x * p + c * p == s * p + c2 * (0x1_0000_0000 * p)` |

The first probe has no `nonlinear_arith`; the second has it but an empty `requires`, so the block
knows nothing about `x`, `c`, `s`, `c2`. In the exercise the limb has three inputs:
`x * p + y * p + c * p == s * p + (c1 + c2) * (0x1_0000_0000_0000_0000 * p)`, with
`requires x + y + c == s + (c1 + c2) * 0x1_0000_0000_0000_0000`.

### After the loop and inside it

**R6 · `assert(s.subrange(0, s.len() as int) =~= s);`** changes the **context**. After the loop the
invariant speaks about the prefix of length `a.len()`, and the ensures about `a@` itself. The
verifier does not identify the two by itself (M018). Placeholders: `s: Seq<u32>`.

| Experiment | Verifier |
|---|---|
| off R6 `assert(s.subrange(0, s.len() as int) =~= s);` | ✗ postcondition `big(s.subrange(0, s.len() as int)) == big(s)` |

**R7 · loop isolation** (M014) changes the **context** inside a loop: the function's `requires` are
not known there. A loop over `v` that also reads `w[i]` needs `v.len() == w.len()` restated in the
invariant, or `w[i]` is not known to be in bounds. Placeholders: `v w: &Vec<u32>` of equal length.

| Experiment | Verifier |
|---|---|
| off R7 `v.len() == w.len(),` | ✗ precondition `if v[i] == w[i] {` |

### Worked combination

**W1 · R1 + R3 + R4 + R5 + R6:** add one word `w` to a number with `u32` limbs (GMP's `mpn_add_1`).
The carry `c` starts as `w`, and after limb 0 it is a bit. Invariant: `r.len() == i` and
`big(r@) + c * radix(i) == big(v@.subrange(0, i)) + w`. Body: one wrapping add with its carry test
(R1), then a proof block with the push unfolding (R4), the prefix unfolding (R3) and the limb
equation times the weight `p = radix(i)` (R5), then the push and the new carry. After the loop: the
full prefix is `v@` (R6).

| Experiment | Verifier |
|---|---|
| off W1 `assert(r@.push(s).drop_last() =~= r@);` | ✗ invariant maintained `big(r@) + c * radix(i as nat) == big(v@.subrange(0, i as int)) + w` |
| off W1 `assert(v@.subrange(0, i + 1).drop_last() =~= v@.subrange(0, i as int));` | ✗ invariant maintained `big(r@) + c * radix(i as nat) == big(v@.subrange(0, i as int)) + w` |
| off W1 `assert(x * p + c * p == s * p + c2 * (0x1_0000_0000 * p)) by (nonlinear_arith) requires x + c == s + c2 * 0x1_0000_0000;` | ✗ invariant maintained `big(r@) + c * radix(i as nat) == big(v@.subrange(0, i as int)) + w` |
| off W1 `assert(v@.subrange(0, v.len() as int) =~= v@);` | ✗ postcondition `big(r.0@) + r.1 * radix(v.len() as nat) == big(v@) + w` · ✘ `big(r.0.view()) + r.1 * radix(spec_vec_len(old(v))) == big(old(v).view()) + old(w)` |

The exercise adds a second vector: two inputs per limb plus the carry, so two wrapping adds (R1),
the invariant `c <= 1` (R2), a restated `a.len() == b.len()` (R7), and R3 and R6 for both `a` and
`b`.

## Traps

- **`x + y + c` overflows.** The naive limb sum fails "possible arithmetic underflow/overflow" (tree
  ✘ `x + y < 18446744073709551616`). Use two `wrapping_add`s, each with its carry test (R1).
- **Each carry test compares with an operand of its own add.** `s1 < x` detects the wrap of
  `x + y`, and `s < s1` the wrap of `s1 + c`. Testing `s < x` for the second add misses a carry
  (`x = 0`, `y = 2^64 - 1`, `c = 1` gives `s = 0`): "requires not satisfied" on the R5 step's limb
  equation, and "invariant not satisfied at end of loop body" on `c <= 1`.
- **The carry stays a bit only if the invariant says so.** Without `c <= 1` in the invariant the
  loop still verifies, and `r.1 <= 1` fails at the return (R2). With it, `c1 + c2 <= 1` is known.
- **`value` does not unfold by itself** on `r@` after a push or on `a@.subrange(0, i + 1)` (R4, R3).
  Without these steps the value invariant is "not satisfied at end of loop body", though it is true.
- **`p` does not distribute by itself.** The unfolded values contain `x * p`, `y * p`, `c * p`; link
  them to the limb equation with one `nonlinear_arith` step that lists the equation in its
  `requires` (R5). Writing `(x + y + c) * p` on the left does not match those terms.
- **`requires` are forgotten inside loops** (R7). Without `a.len() == b.len()` in the invariant,
  `b[i]` fails "precondition not satisfied".
- **`u128` and `i128` are banned**, and so is the `nonlinear` attribute. `base_pow(i + 1)` needs no
  step: it unfolds to `2^64 * base_pow(i)` by itself (R4's probe).
- **When a postcondition fails,** the ✔/✘ tree can mark ✘ more than one clause. Fix the clause under
  `failed this postcondition`.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| add two words and get the carry | `let s1 = x.wrapping_add(y); let c1: u64 = if s1 < x { 1 } else { 0 };` | R1 |
| add the incoming carry too | `let s = s1.wrapping_add(c); let c2: u64 = if s < s1 { 1 } else { 0 };` | R1 |
| the carry stays a bit | `invariant c <= 1`; the new carry is `c1 + c2` | R2 |
| unfold `value` on a prefix | `assert(a@.subrange(0, i + 1).drop_last() =~= a@.subrange(0, i as int));` | R3 |
| unfold `value` after a push | `assert(r@.push(s).drop_last() =~= r@);` before `r.push(s)` | R4 |
| `base_pow(i + 1) == 2^64 * base_pow(i)` | nothing: it unfolds by itself | R4 |
| scale the limb equation by `p = base_pow(i)` | `assert(x * p + y * p + c * p == s * p + (c1 + c2) * (0x1_0000_0000_0000_0000 * p)) by (nonlinear_arith) requires x + y + c == s + (c1 + c2) * 0x1_0000_0000_0000_0000;` | R5 |
| the full prefix is the whole vector | `assert(a@.subrange(0, a.len() as int) =~= a@);` | R6 |
| a `requires` fact inside the loop | restate it in the invariant | R7 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
