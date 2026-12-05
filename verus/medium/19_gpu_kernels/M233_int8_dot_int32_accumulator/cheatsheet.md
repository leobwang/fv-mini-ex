# M233 · int8 dot product never overflows int32: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` and `proof fn` with `requires`/`ensures`, `for` loops with
invariants, `Vec` and its view `v@`, recursive `spec fn` with `decreases`; and M037 (prefix sums):
loop isolation (restate a `requires` in the invariant), overflow goals and widening with `as`, a
running bound `t <= i * K`, and unfolding a last-element spec fn on a prefix with `=~=`.
**New here:** bounding a product with `by (nonlinear_arith) requires …` before the exec multiply
(R1); both sides of a signed running bound (R2); unfolding a spec fn of two sequences (R3); an
induction lemma about a constant row built with `Seq::new` (R4); proving an `exists` over
sequences with a lemma call at the witness (R5). And the int8 GEMM model this problem uses:
operands are `i8`, the accumulator is `i32`, as in PTX `mma.sync … .s32.s8.s8.s32` and Triton
`tl.dot(a, b, out_dtype=tl.int32)`. Symmetric quantization keeps every operand in `[-127, 127]`:
`-128` is never produced, which is what `sym` says.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M233` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| possible arithmetic underflow/overflow (on `x * y`) | the product of two variables is not bounded in the context | assert its bound `by (nonlinear_arith) requires …` above the multiply (R1) |
| possible arithmetic underflow/overflow (on `acc + p`) | a side of the running bound is missing, or a `requires` it rests on is not restated | both sides of the bound in the invariant (R2), and the length bound restated |
| requires not satisfied (under `by (nonlinear_arith) requires …`) | a fact the nonlinear step asks for is not known at that point | supply it: inside a loop, restate the `requires` it comes from in the invariant |
| invariant not satisfied at end of loop body | the body does not carry the invariant from `i` to `i + 1` | unfold the spec fn one step, one `=~=` per sequence (R3) |
| postcondition not satisfied (on `r == …` after a loop) | the prefix `s@.subrange(0, s.len())` is not yet known to be `s@` | `assert(s@.subrange(0, s.len() as int) =~= s@);` per sequence |
| postcondition not satisfied (on an `exists`) | no witness was tried, or the body fails at the one tried | a lemma call (or assert) that mentions the trigger term at the witness (R5) |
| assertion failed | the fact is not known there | the step that supplies it |
| assert_by_compute exceeded maximum recursion depth | `by (compute)` tried to unfold a recursive spec fn too many levels | an induction lemma instead (R4) |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` marks a part not proved | look at the `✘` part only |

In the trees Verus writes `v.len()` as `spec_vec_len(v)`, `v[k]` as `v.view().index(k)`, a cast
`e as u32` as `clip(u32, e)`, and an already computed operand as `tmp%`. Every parameter shows as
`old(x)`, also a by-value one.

---

## Part 1 · `dot_i8`

Statement: given two `i8` rows `a` and `b` of the same length `n <= 133144`, both symmetric
(`sym`: every element `>= -127`), return `dot(a@, b@) = a[0] * b[0] + … + a[n-1] * b[n-1]`,
accumulated in `i32` with overflow checks on. Why it fits: one product lies in `[-127 * 127, 127 * 127]`, and
`133144 * 16129 = 2147479576 <= 2^31 - 1`.

### A product of two variables

**R1 · `assert(x * y <= P) by (nonlinear_arith) requires A, B;`** changes the **context**, and it
must come **before** the exec `x * y`. Verus does not bound a product of two variables by itself,
so the multiply's overflow goal fails even when both factors are small. `nonlinear_arith` proves
the bound from its own `requires` only, plus the type range of each machine-typed variable in it:
for `x: u16` that is `x < 65536`, not the `x <= 255` it had as a `u8`. Afterwards the bound is
known, and it discharges the multiply's overflow goal. Placeholders: a pixel `px: u8` blended by
`alpha: u8`, widened to `x y: u16`.

| Experiment | Verifier |
|---|---|
| probe `let early = x * y;` | ✗ overflow `let early = x * y;` · ✘ `x * y < 65536` |
| probe `assert(x * y <= 65025);` | ✗ unknown |
| probe `assert(x * y <= 65025) by (nonlinear_arith);` | ✗ unknown |
| off R1 `assert(x * y <= 65025) by (nonlinear_arith) requires x <= 255, y <= 255;` | ✗ overflow `x * y` · ✘ `x * y < 65536` |

The first probe is the multiply placed above the bound: the overflow is reported there. The third
shows that the type range of `x` alone does not give the bound.

### A signed running total

**R2 · `-(i * P) <= t` and `t <= i * P` in the invariant** change the **goal list**. Here `P` is
M037's `K`: the most one step can change the total (in the exercise, `P = 127 * 127 = 16129`, the
largest product). A signed total can leave its type at either end, so the overflow goal of `t + d[i]` has two parts, and each side
of the bound proves one of them. M037's one-sided bound is enough only for an unsigned total.
Placeholders: deltas `d: &Vec<i16>` in `[-100, 100]`, at most 300 of them, summed into `t: i16`
(`300 * 100 <= 32767`).

| Experiment | Verifier |
|---|---|
| off R2 `-(i * 100) <= t,` | ✗ overflow `t = t + d[i];` · ✗ postcondition `-(d.len() * 100) <= t <= d.len() * 100,` · ✘ `-32768 <= tmp% + tmp%` |
| off R2 `t <= i * 100,` | ✗ overflow `t = t + d[i];` · ✗ postcondition `-(d.len() * 100) <= t <= d.len() * 100,` · ✘ `tmp% + tmp% < 32768` |

### Two sequences, peeled together

**R3 · one `assert(p.subrange(0, k + 1).drop_last() =~= p.subrange(0, k));` per sequence**
changes the **context**. A spec fn that peels the last element of two sequences (`drift` in the
guide, `dot` in the exercise) unfolds on two prefixes only when both "longer prefix without its
last element is the shorter prefix" facts are known. Either one alone leaves it stuck.
Placeholders: rows `p q: Seq<u8>` of equal length, a position `0 <= k < p.len()`.

| Experiment | Verifier |
|---|---|
| off R3 `assert(p.subrange(0, k + 1).drop_last() =~= p.subrange(0, k));` | ✗ postcondition `drift(p.subrange(0, k + 1), q.subrange(0, k + 1)) == drift(p.subrange(0, k), q.subrange(0, k)) + p[k] - q[k]` |
| off R3 `assert(q.subrange(0, k + 1).drop_last() =~= q.subrange(0, k));` | ✗ postcondition `drift(p.subrange(0, k + 1), q.subrange(0, k + 1)) == drift(p.subrange(0, k), q.subrange(0, k)) + p[k] - q[k]` |

### Worked combinations

**W1 · R1 + M037:** the energy `glow(s)` (sum of squares) of a row of at most 1000 pixels,
accumulated in `u32`. Invariant: `t` is `glow` of the scanned prefix and `t <= i * 65025`, the
largest square. Body: unfold `glow` one pixel, bound the square before multiplying, add. After the
loop, the scanned prefix is `s@`.

| Experiment | Verifier |
|---|---|
| off W1 `t == glow(s@.subrange(0, i as int)),` | ✗ postcondition `t == glow(s@),` |
| off W1 `t <= i * 65025,` | ✗ overflow `t = t + x * x;` · ✘ `tmp% + clip(u32, x * x) < 4294967296` |
| off W1 `assert(s@.subrange(0, i + 1).drop_last() =~= s@.subrange(0, i as int));` | ✗ invariant maintained `t == glow(s@.subrange(0, i as int)),` |
| off W1 `assert(x * x <= 65025) by (nonlinear_arith) requires x <= 255;` | ✗ overflow `t = t + x * x;` · ✘ `x * x < 4294967296` |
| off W1 `assert(s@.subrange(0, s.len() as int) =~= s@);` | ✗ postcondition `t == glow(s@),` |

Without the square's bound, both the multiply and the add on that line are reported.

**W2 · R2 + R3:** the drift between two rows of at most 128 pixels, accumulated in `i16`
(`128 * 255 <= 32767`). Invariant: `t` is `drift` of the two scanned prefixes, bounded on both
sides. Body: unfold `drift` on both rows. After the loop: one `=~=` per row.

| Experiment | Verifier |
|---|---|
| off W2 `-(i * 255) <= t <= i * 255,` | ✗ overflow `t = t + (p[i] as i16 - q[i] as i16);` · ✘ `-32768 <= tmp% + clip(i16, tmp% - clip(i16, tmp%))` · ✘ `tmp% + clip(i16, tmp% - clip(i16, tmp%)) < 32768` |
| off W2 `assert(p@.subrange(0, i + 1).drop_last() =~= p@.subrange(0, i as int));` | ✗ invariant maintained `t == drift(p@.subrange(0, i as int), q@.subrange(0, i as int)),` |
| off W2 `assert(q@.subrange(0, i + 1).drop_last() =~= q@.subrange(0, i as int));` | ✗ invariant maintained `t == drift(p@.subrange(0, i as int), q@.subrange(0, i as int)),` |
| off W2 `assert(p@.subrange(0, p.len() as int) =~= p@);` | ✗ postcondition `t == drift(p@, q@),` |
| off W2 `assert(q@.subrange(0, q.len() as int) =~= q@);` | ✗ postcondition `t == drift(p@, q@),` |

The exercise merges the two: W2's loop over two rows with a signed total, and in each step W1's
product, bounded before the multiply. The operand bounds come from `sym` and the `i8` type, so the
bound's `requires` need the restated `sym` facts.

## Part 2 · `lemma_bound_is_tight`

Statement: some symmetric `i8` row `a` of length 133145 has `dot(a, a) > i32::MAX`. So the
frozen `n <= 133144` cannot be raised by one: `133145 * 16129 = 2147495705 > 2^31 - 1`.

### Induction on a constant row

**R4 · a proof fn by induction on `n`** changes the **context** at each call: afterwards the fact
for that `n` is known. In the step, the recursive call gives the fact for `n - 1`, and
`assert(row(n).drop_last() =~= row((n - 1) as nat));` says the row of length `n` without its last
element is the row of length `n - 1`. Name the row with a spec fn (`Seq::new(n, |k: int| v)`):
its length and elements are then known without help. The verifier unfolds a recursive spec fn
one level only, so it cannot evaluate `lum(gray(1000))` by itself. Placeholders: `gray(n)`, a row
of `n` pixels all `200`, and its brightness `lum`.

| Experiment | Verifier |
|---|---|
| probe `assert(gray(n)[0] == 200);` | ✓ known |
| off R4 `r4_lum_gray((n - 1) as nat);` | ✗ postcondition `lum(gray(n)) == 200 * n` |
| off R4 `assert(gray(n).drop_last() =~= gray((n - 1) as nat));` | ✗ postcondition `lum(gray(n)) == 200 * n` |

### An exists over sequences

**R5 · a lemma call at the witness** proves `exists|s: Seq<T>| … #[trigger] f(s) …`. It changes
the **context**: its `ensures` mentions `f(w)` at the witness row `w` together with its value, and
`f(w)` is the trigger term. The verifier never invents a witness; once the term appears and the
body holds at `w`, the `exists` is proved. No separate witness `assert` is needed. Placeholders:
the witness `gray(1000)`, the trigger `lum(s)`.

| Experiment | Verifier |
|---|---|
| probe `assert(lum(gray(1000)) == 200_000);` | ✗ unknown |
| off R5 `r4_lum_gray(1000);` | ✗ postcondition `exists\|s: Seq<u8>\| s.len() == 1000 && #[trigger] lum(s) > 199_000` |

The probe sits above the call: without R4's lemma, the value of `lum` at a 1000-pixel row is
unknown.

## Traps

- **Bound the product before the multiply** (R1). Exec `x * y` on two variables has an overflow
  goal that nothing in the context answers. An assert after the multiply is too late: the error
  is already reported on the multiply.
- **`nonlinear_arith` sees only its own `requires`** (plus type ranges). After `let x = a[i] as i32;`
  the `i8` range of `a[i]` and the `sym` fact are not visible to it: pass `-127 <= x <= 127` (and
  the same for `y`) as `requires`. Each is then a goal at that point, so inside the loop `sym(a@)`
  and `sym(b@)` must be restated in the invariant.
- **`-128` breaks the bound.** With `-128` allowed, one product can be `16384`, and
  `133144 * 16384` overflows `i32`. `sym` is what makes `127 * 127 = 16129` the largest product.
- **A signed total needs both sides** of its bound (R2). Without the lower side the add can
  underflow, and Verus reports it on `acc + p`.
- **Unfold `dot` on both rows** (R3): one `=~=` for `a`, one for `b`. Missing either gives
  "invariant not satisfied at end of loop body" on the running total.
- **`by (compute)` does not reach 133145 levels.** With the witness named by a spec fn `w(n)`,
  `assert(dot(w(133145), w(133145)) > i32::MAX) by (compute);` stops with "assert_by_compute
  exceeded maximum recursion depth". With an inline `Seq::new(133145, …)` it runs for about 3
  minutes and then stops with the same error. The value at the witness needs R4's induction.
- **Write the witness as a spec fn or a `Seq::new` expression**, not as a loop or a `Vec`: the
  `exists` ranges over spec sequences.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| exec `x * y` without an overflow error | `assert(x * y <= P) by (nonlinear_arith) requires x <= X, y <= Y;` above it | R1 |
| a signed product's bound | `assert(-P <= x * y <= P) by (nonlinear_arith) requires -X <= x <= X, -Y <= y <= Y;` | R1 |
| a signed running total cannot overflow | `invariant -(i * P) <= t <= i * P` | R2 |
| unfold a spec fn of two sequences on prefixes | one `assert(p.subrange(0, k + 1).drop_last() =~= p.subrange(0, k));` per sequence | R3 |
| products summed in a loop | W1's bound before the multiply inside W2's two-row loop | W1, W2 |
| a constant row of length `n` | `spec fn row(n: nat) -> Seq<T> { Seq::new(n, \|k: int\| v) }` | R4 |
| a fact about `f(row(n))` for every `n` | `proof fn` with `decreases n`: recursive call at `n - 1`, then `assert(row(n).drop_last() =~= row((n - 1) as nat));` | R4 |
| prove `exists\|s: Seq<T>\| … #[trigger] f(s) …` | call a lemma whose `ensures` mentions `f(w)` at the witness `w` | R5 |
| int8 operands, int32 accumulator | `x = a[i] as i32`; `\|x * y\| <= 127 * 127 = 16129`; `133144 * 16129 <= 2^31 - 1 < 133145 * 16129` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
