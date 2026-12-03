# H008 · Multiply-accumulate a limb vector by a word (mpn_addmul_1): cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `for` loops with invariants, `u32`/`u64`,
`Vec` and its view `v@`, `spec fn`, `proof fn`; M014 (loop isolation: a `requires` the loop needs is
restated in the invariant); M018 (`=~=` facts about prefixes, for a spec fn that peels off
`s.drop_last()`); E083 (a multiply-accumulate in `u128`, split into two words by `/` and `%`);
M021 and M025 (`assert … by (nonlinear_arith) requires …`, a little-endian value spec with a weight
per limb). R4, R5 and R6 recall those. **New here:** writing a `&mut Vec` in place with `set`, and
`old`/`final` in its contract (R1); the two invariants every in-place loop needs (R2); a ghost
snapshot of the vector before a write, and why a spec fn of the unchanged prefix needs `=~=` (R3);
a full-word carry from limb to limb, with the algebra of one limb closed in a single nonlinear
step (W2).

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree. For a postcondition, fix the clause under `failed this postcondition`, not every `✘` |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), `✗ file rejected` (Verus refuses the file before verifying anything), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H008` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | at that return, what the verifier knows does not imply that clause | for `final(r).len() == a.len()`: the invariant `r.len() == n` (R2); for the value clause: the three full-prefix `=~=` steps after the loop (W1) |
| invariant not satisfied at end of loop body | the value invariant is not re-proved for `i + 1` | one of the body's proof steps is missing: the prefix unfolding (R4), the kept prefix (R3) or the algebra (R6, W2) |
| precondition not satisfied (pointing into `std_specs/vec.rs` or `pervasive.rs`) | an index `a[i]`, `r[i]` or `r.set(i, …)` is not known to be below the length | keep `n == a.len()` (from `let n`, forgotten by the loop) and `r.len() == n` in the invariant (R2) |
| precondition not satisfied (on a milestone call) | a `requires` of the milestone is not known there | for `lemma_mac_step`'s limb equation: the untouched-limbs invariant, so `r[i]` is `old(r)[i]` (R2) |
| possible arithmetic underflow/overflow | an exec `*` or `+` may leave its type | compute the limb in `u128`, after a tight bound on the product (R5) |
| assertion failed (on a `by (nonlinear_arith)` assert) | its `requires` do not imply it: the block sees nothing else | list both equations in its `requires` (R6, W2) |
| `` `old` is not supported in `nonlinear_arith` assert `` | Verus rejects the file before verifying anything | pass the values as plain `int`s to a proof fn (milestone `lemma_mac_step`), or name them with `let ghost` first |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts | for a postcondition, fix the clause under `failed this postcondition`; the tree can mark ✘ other clauses too |

In the trees Verus writes `v.len()` as `spec_vec_len(v)`, `v@` as `v.view()` and `v[k]` as
`v.view().index(k)`. For a `&mut` parameter, `old(v)` is `mut_ref_current(old(v))` and `final(v)` is
`mut_ref_future(old(v))`; every other parameter appears as `old(x)`, which is just `x` as passed in.
`clip(u64, e)` is `e as u64`. Literals are decimal: `4294967296` is 2^32 and
`18446744073709551616` is 2^64. `✗ overflow` is this file's short name for Verus's "possible
arithmetic underflow/overflow".

---

## Part 1 · `addmul_1` (milestones `mul_add_wide`, `lemma_value_prefix_step`, `lemma_value_ignores_tail`, `lemma_mac_step`)

Statement: a number is a `Vec<u64>` of limbs, least significant first. With `B = 2^64`,
`base_pow(k) = B^k` is the weight of limb `k`, and `value(s) = s[0] + s[1]*B + … + s[n-1]*B^(n-1)`
is defined by peeling off the last limb. `addmul_1(r, a, w)` adds `value(a) * w` to the number in
`r`, in place, and returns the carry-out word `c`: `value(final(r)) + c * B^n == value(old(r)) +
value(a) * w`, with `n = a.len() == old(r).len()`. This is GMP's `mpn_addmul_1` with equal lengths
and no aliasing (`&mut r` and `&a` cannot overlap). Unlike M025's carry, `c` is a full word: limb
`i` computes `a[i] * w + r[i] + c < 2^128`, keeps the low word and carries the high word.

### Writing a vector in place

**R1 · `v.set(i, x)` on a `&mut Vec`** changes the **context**: afterwards `v@` is the previous `v@`
with entry `i` replaced by `x` (`update`), so the length and every other entry are unchanged. In the
`ensures`, `old(v)` is `v` on entry and `final(v)` is `v` on return; in the body, `v` is `v` now.
Placeholders: `v: &mut Vec<u32>` of length 4, the value `x: u32`.

| Experiment | Verifier |
|---|---|
| off R1 `v.set(2, x);` | ✗ postcondition `final(v)[2] == x` · ✘ `(mut_ref_future(old(v))).view().index(2) == old(x)` |
| probe `assert(v@ =~= old(v)@.update(2, x));` | ✓ known |

**R2 · the two invariants of an in-place loop** change the **goal list**. `v.len() == n`: the loop
modifies `v`, so inside and after it nothing about `v` is known that the invariant does not say, not
even its length. `forall|j: int| i <= j < n ==> v[j] == old(v)[j]`: the entries not yet written
still hold their values on entry, so at pass `i` the verifier knows `v[i] == old(v)[i]`. In the
exercise that fact is how `r[i]`, read in the body, becomes `old(r)[i]` in the algebra.
Placeholders: `v: &mut Vec<u32>`, halved in place.

| Experiment | Verifier |
|---|---|
| off R2 `v.len() == n,` | ✗ precondition `let x = v[i];` · ✗ precondition `v.set(i, x / 2);` · ✗ postcondition `final(v).len() == old(v).len()` |
| off R2 `forall\|j: int\| i <= j < n ==> v[j] == old(v)[j],` | ✗ invariant maintained `forall\|j: int\| 0 <= j < i ==> v[j] == old(v)[j] / 2` |
| probe `assert(v[i as int] == old(v)[i as int]);` | ✓ known |

### The part already written stays put

**R3 · `let ghost prev = v@;` and `assert(v@.subrange(0, i) =~= prev.subrange(0, i));`** change the
**context**. The snapshot names `v` just before the write; `old(v)` is `v` at the start of the
function, not of this pass. A write at `i` leaves the prefix below `i` equal, and `==` between the
two prefixes is even proved on request (the first probe). But a spec fn applied to them (`big`
here, `value` in the exercise) is equal only once the verifier has compared the prefixes element by
element: the `=~=` assert. In the exercise this is milestone `lemma_value_ignores_tail`.
Placeholders: `v: &mut Vec<u32>`, a position `i` and a value `x`.

| Experiment | Verifier |
|---|---|
| probe `assert(v@.subrange(0, i as int) == prev.subrange(0, i as int));` | ✓ known |
| probe `assert(big(v@.subrange(0, i as int)) == big(prev.subrange(0, i as int)));` | ✗ unknown |
| off R3 `assert(v@.subrange(0, i as int) =~= prev.subrange(0, i as int));` | ✗ postcondition `big(final(v)@.subrange(0, i as int)) == big(old(v)@.subrange(0, i as int))` |

**R4 · `assert(s.subrange(0, k + 1).drop_last() =~= s.subrange(0, k));`** changes the **context**:
`big` peels off the last limb, so unfolding it on the prefix of length `k + 1` needs "that prefix
without its last limb is the prefix of length `k`" (M018, M025). The weight unfolds by itself
(the probe). In the exercise this is milestone `lemma_value_prefix_step`, used on `r@`, `old(r)@`
and `a@`. Placeholders: `s: Seq<u32>`, `k: int` with `0 <= k < s.len()`.

| Experiment | Verifier |
|---|---|
| probe `assert(radix((k + 1) as nat) == 0x1_0000_0000 * radix(k as nat));` | ✓ known |
| off R4 `assert(s.subrange(0, k + 1).drop_last() =~= s.subrange(0, k));` | ✗ postcondition `big(s.subrange(0, k + 1)) == big(s.subrange(0, k)) + s[k] * radix(k as nat)` |

### One limb: the multiply-accumulate and its algebra

**R5 · a tight product bound before a widened multiply-accumulate** changes the **goal list**
(E083): the `+ z` after the `*` is an overflow goal too. The type's maximum covers the `*` only; the
largest product of two `u32`, `u32::MAX * u32::MAX = 2^64 - 2^33 + 1`, leaves room for two more
`u32`. The split uses `/` and `%` by the literal `2^32`: `>> 32` and a truncating `as u32` have
unknown values. In the exercise this is milestone `mul_add_wide`, one width up (`u64` limbs, `u128`
sum, two added words). Placeholders: `x y z: u32`, the sum `t: u64`.

| Experiment | Verifier |
|---|---|
| probe `assert(x * y + z <= u64::MAX);` | ✗ unknown |
| off R5 `assert(x * y <= u32::MAX * u32::MAX) by (nonlinear_arith);` | ✗ overflow `let t = (x as u64) * (y as u64) + (z as u64);` · ✘ `clip(u64, clip(u64, x) * clip(u64, y)) + clip(u64, z) < 18446744073709551616` |
| probe `assert(((t >> 32) as u32) == t / 0x1_0000_0000);` | ✗ unknown |
| probe `assert((t as u32) == t % 0x1_0000_0000);` | ✗ unknown |

The first probe sits after the type's-maximum bound and before the R5 step: `x * y <= u64::MAX`
says nothing about `x * y + z`.

**R6 · `assert(F) by (nonlinear_arith) requires A;`** changes the **goal**: `F` is proved from `A`
alone, with reasoning about products (M021, M025). Here a word equation `x == hi * b + lo` is
weighed by a limb weight `p`. Without `by (nonlinear_arith)` the solver does not distribute `p`
over a sum; with it but without `requires`, the block does not see `x == hi * b + lo`.
Placeholders: `x b hi lo p: int`.

| Experiment | Verifier |
|---|---|
| probe `assert(lo * p + hi * (b * p) == x * p);` | ✗ unknown |
| probe `assert(lo * p + hi * (b * p) == x * p) by (nonlinear_arith);` | ✗ unknown |
| off R6 `assert(lo * p + hi * (b * p) == x * p) by (nonlinear_arith) requires x == hi * b + lo;` | ✗ postcondition `lo * p + hi * (b * p) == x * p` |

### Worked combinations

**W1 · R1 + R2 + R3 + R4 + R6:** add `a` into `v` in place, digit by digit, when no digit sum
overflows (so there is no carry). The value invariant compares three prefixes of length `i`: the
written part of `v`, the same part of `old(v)`, and `a`'s. Body: snapshot `v` (R3), write (R1),
keep the low prefix (R3), unfold the three prefixes (R4), weigh the digit equation (R6). After the
loop: each prefix of full length is the whole sequence. The exercise's invariant is this one with a
carry `c` at weight `base_pow(i)` and `value(a) * w` in place of `big(a)`.

| Experiment | Verifier |
|---|---|
| off W1 `big(v@.subrange(0, i as int)) == big(old(v)@.subrange(0, i as int)) + big(a@.subrange(0, i as int)),` | ✗ postcondition `big(final(v)@) == big(old(v)@) + big(a@)` · ✘ `big((mut_ref_future(old(v))).view()) == big((mut_ref_current(old(v))).view()) + big(old(a).view())` |
| off W1 `assert(v@.subrange(0, i as int) =~= prev.subrange(0, i as int));` | ✗ invariant maintained `big(v@.subrange(0, i as int)) == big(old(v)@.subrange(0, i as int)) + big(a@.subrange(0, i as int))` |
| off W1 `r4_unfold(v@, i as int);` | ✗ invariant maintained `big(v@.subrange(0, i as int)) == big(old(v)@.subrange(0, i as int)) + big(a@.subrange(0, i as int))` |
| off W1 `r4_unfold(old(v)@, i as int);` | ✗ invariant maintained `big(v@.subrange(0, i as int)) == big(old(v)@.subrange(0, i as int)) + big(a@.subrange(0, i as int))` |
| off W1 `r4_unfold(a@, i as int);` | ✗ invariant maintained `big(v@.subrange(0, i as int)) == big(old(v)@.subrange(0, i as int)) + big(a@.subrange(0, i as int))` |
| probe `assert(d * p == old(v)[i as int] * p + ai * p) by (nonlinear_arith) requires d == old(v)[i as int] + ai;` | ✗ file rejected (no proof is tried): "`old` is not supported in `nonlinear_arith` assert" |
| off W1 `assert(d * p == vi * p + ai * p) by (nonlinear_arith) requires d == vi + ai;` | ✗ invariant maintained `big(v@.subrange(0, i as int)) == big(old(v)@.subrange(0, i as int)) + big(a@.subrange(0, i as int))` |
| off W1 `assert(v@.subrange(0, n as int) =~= v@);` | ✗ postcondition `big(final(v)@) == big(old(v)@) + big(a@)` |
| off W1 `assert(old(v)@.subrange(0, n as int) =~= old(v)@);` | ✗ postcondition `big(final(v)@) == big(old(v)@) + big(a@)` |
| off W1 `assert(a@.subrange(0, n as int) =~= a@);` | ✗ postcondition `big(final(v)@) == big(old(v)@) + big(a@)` |

The `old(v)` probe is not a failed proof: Verus rejects the whole file before verifying anything,
with "`old` is not supported in `nonlinear_arith` assert". A nonlinear step may mention only plain
values: `vi` (read from `v[i]` before the write, and equal to `old(v)[i]` by R2) here, or the
`int` parameters of a proof fn in the exercise (milestone `lemma_mac_step`).

**W2 · R5 + R6:** a two-limb number `d0 + d1 * 2^32` times one word `y`, as three limbs. Each limb's
product goes through R5, and the high word `h0` of limb 0 rides into limb 1 as its `z`: a
full-word carry, as in the exercise. One nonlinear step with both limb equations as its `requires`
closes the algebra, the distribution of `y` over the limbs and the weighing of limb 1 by `2^32` at
once. The exercise's milestone `lemma_mac_step` is the same kind of step: the invariant's equation
and the limb equation in, the invariant at `i + 1` out.

| Experiment | Verifier |
|---|---|
| off W2 `assert(l0 + l1 * 0x1_0000_0000 + h1 * 0x1_0000_0000_0000_0000 == (d0 + d1 * 0x1_0000_0000) * y) by (nonlinear_arith) requires h0 * 0x1_0000_0000 + l0 == d0 * y + 0, h1 * 0x1_0000_0000 + l1 == d1 * y + h0;` | ✗ postcondition `r.0 + r.1 * 0x1_0000_0000 + r.2 * 0x1_0000_0000_0000_0000 == (d0 + d1 * 0x1_0000_0000) * y` |

## Traps

- **`a[i] * w + r[i] + c` overflows `u64`,** and in `u128` it still needs a bound first. Bound the
  product by `u64::MAX * u64::MAX`, not by `u128::MAX`, or the two additions after it fail "possible
  arithmetic underflow/overflow" (R5). Split with `/` and `%` by `0x1_0000_0000_0000_0000`, never
  `t >> 64` or `t as u64`: those give "postcondition not satisfied" in `mul_add_wide`.
- **A `&mut` Vec forgets its length in a loop** (R2). Without `r.len() == n`, `r[i]` and `r.set`
  fail "precondition not satisfied", `final(r).len() == a.len()` fails "postcondition not
  satisfied" at the return, and `assert(r@.subrange(0, n as int) =~= r@)` fails "assertion
  failed".
- **`r[i]` is `old(r)[i]` only through the untouched-limbs invariant** (R2). Without it,
  `lemma_mac_step`'s limb equation is "precondition not satisfied" at the call.
- **`old(r)` is r on entry, not r before this pass.** The prefix of `r` below `i` must be compared
  with a snapshot taken just before `r.set` (R3): `let ghost prev = r@;`.
- **`value` of an unchanged prefix is not equal by itself** (R3). The prefixes are equal, but
  `value` of them is not known equal until the `=~=` step (milestone `lemma_value_ignores_tail`).
- **`value` does not unfold by itself** on a prefix one limb longer (R4): without the step the value
  invariant is "not satisfied at end of loop body", though it is true. `base_pow(i + 1)` does unfold
  to `2^64 * base_pow(i)` by itself.
- **`old(…)` may not appear in a `nonlinear_arith` assert:** Verus rejects the file ("`old` is not
  supported in `nonlinear_arith` assert"). Pass plain `int`s to a proof fn, as `lemma_mac_step` does.
- **A `nonlinear_arith` step sees only its `requires`** (R6). Without them it is "assertion failed".
- **The `nonlinear` attribute is banned.** Every product fact is a `by (nonlinear_arith)` step.
- **When a postcondition fails,** the ✔/✘ tree can mark ✘ more than one clause. Fix the clause under
  `failed this postcondition`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| write entry `i` of a `&mut Vec` | `r.set(i, lo);` | R1 |
| the length of a Vec the loop writes | `invariant r.len() == n` | R2 |
| the limbs not yet written | `invariant forall\|j: int\| i <= j < n ==> r[j] == old(r)[j]` | R2 |
| `r` just before this pass's write | `let ghost prev = r@;` | R3 |
| a spec fn of the unchanged prefix | `assert(r@.subrange(0, i as int) =~= prev.subrange(0, i as int));` | R3 |
| unfold `value` on a prefix | `assert(s.subrange(0, i + 1).drop_last() =~= s.subrange(0, i));` | R4 |
| `base_pow(i + 1) == 2^64 * base_pow(i)` | nothing: it unfolds by itself | R4 |
| a 128-bit `x * y + z + c` | `assert(x * y <= u64::MAX * u64::MAX) by (nonlinear_arith);` then `(x as u128) * (y as u128) + (z as u128) + (c as u128)` | R5 |
| its high and low words | `((t / 0x1_0000_0000_0000_0000) as u64, (t % 0x1_0000_0000_0000_0000) as u64)` | R5 |
| algebra from given equations | `assert(F) by (nonlinear_arith) requires A, B;` | R6 |
| the invariant at `i + 1` | one nonlinear step: invariant equation and limb equation in `requires` | W2 |
| the full prefix is the whole vector | `assert(a@.subrange(0, n as int) =~= a@);` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
