# M125 · Little-endian n-byte codec: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** (or **Wn**) here is function **rn_…** (or
**wn_…**) there. Toggle its step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `for` and `while` loops with invariants
and `decreases`, `u8`/`u16`/`u32`/`u64`, `Vec` and its view `v@`, slices and `s@`, `spec fn`,
`proof fn`, a lemma call in a `proof { }` block, `=~=` on sequences. **New here:** the value of a
recursive spec fn that is a factor of a product, `by (nonlinear_arith)` with `requires`, a lemma
about `push` called before the push, induction on a `nat` parameter, unfolding a front-recursive
spec fn on a suffix, and `by (compute)` for a power beyond `u64`.

**Symbols.** Little-endian: byte 0 is the least significant. `pow256(n)` is `256^n`.
`le_val(s)` is the number the bytes `s` encode, `s[0] + 256·s[1] + 256²·s[2] + …`; it is defined
by peeling off the **first** byte, `le_val(s) = s[0] + 256 * le_val(s[1..])`, and `le_val` of no
bytes is 0. `s[k..]` (in Verus `s@.subrange(k, s.len())`) is the suffix from index `k` on.
Horner's rule reads digits from the most significant one down: `r = digit + base * r`.
In the guide, `pow16(n)` is `16^n`, `hex_val(s)` is the value of hexadecimal digits `s`, least
significant first, and `total(s)` is `s[0] + s[1] + …`; all three are the guide's own objects.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M125` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the end does not imply that clause | the lemma call (R3, R4), the assert (R1, R6, R8) or the invariant that supplies the missing fact |
| invariant not satisfied before loop | the invariant is false, or not provable, at the start | here: a recursive spec fn inside a product at `i = 0`, so assert its value first (R1) |
| invariant not satisfied at end of loop body | invariant + guard, then one pass of the body, do not give the invariant again | a lemma call (R3), a `nonlinear_arith` step (R2) or an unfolding (R6) in the body |
| possible arithmetic underflow/overflow | an exec `+ - *` may leave its type's range | a bound from a lemma and a computed constant (R7), or a bound restated in the invariant (R5) |
| precondition not satisfied (`failed precondition` under the lemma's `requires`) | at a lemma call the verifier does not know the lemma's `requires` for these arguments | restate the bound in the invariant (R5) |
| assertion failed on an `assert(F) by (nonlinear_arith)` | the nonlinear solver could not prove `F` from the assert's own `requires` | add the missing fact to its `requires` (R2) |
| could not prove termination | a recursive call whose `decreases` measure is not smaller | call on `m - 1`, under `m > 0` (R4) |
| recursive function must have a decreases clause | a recursive lemma without `decreases`; Verus stops before verifying | add `decreases m,` after `END SPEC` (R4) |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the trees Verus writes `v.len()` as `spec_vec_len(v)`, `v@` as `v.view()`, `e as u32` as
`clip(u32, e)`, and `old(x)` for a parameter `x` as passed in; `tmp%` is an operand computed earlier.

---

## Part 1 · `encode_le`

Statement: for `1 <= n <= 8` and `x < 256^n`, return exactly `n` bytes `r` with `le_val(r@) == x`.
The loop writes the low byte of the rest `y`, then divides `y` by 256. The invariant
`le_val(r@) + pow256(i) * y == x` says "bytes written + the rest at its weight is x", and
`y < pow256(n - i)` makes the rest 0 at `i = n`. The given `lemma_le_val_push` says what one more
byte at the end adds: `le_val(s.push(b)) == le_val(s) + pow256(s.len()) * b`.

### The weight at the start

**R1 · `assert(pow16(0) == 1);`** changes the **context**. A recursive spec fn call is unfolded
where it appears, but not when its only use is as a factor of a product with a variable: in
`pow16(0) * y` the verifier never works out that `pow16(0)` is 1. Asserting the value on its own
makes the call appear, and afterwards `pow16(0) * y == y` is known. In the exercise this is the
weight invariant at `i = 0`: `le_val(r@) + pow256(0) * x == x`. Placeholders: `y: nat`.

| Experiment | Verifier |
|---|---|
| probe `assert(pow16(0) * y == y);` | ✗ unknown |
| off R1 `assert(pow16(0) == 1);` | ✗ postcondition `pow16(0) * y == y` |

### Splitting a product

**R2 · `assert(F) by (nonlinear_arith) requires A;`** changes the **goal**: `F` is proved with
multiplication facts, such as distributing `p * (u + 3 * v)`, that the verifier otherwise does not
use. The nonlinear solver sees only `A` and `F`: not the fn's `requires`, not earlier facts. So
every fact `F` needs goes into `A`, and `A` is first proved where the assert stands.
Placeholders: `p u v w: nat` with `w == u + 3 * v`.

| Experiment | Verifier |
|---|---|
| probe `assert(p * w == p * u + 3 * p * v);` | ✗ unknown |
| probe `assert(p * w == p * u + 3 * p * v) by (nonlinear_arith);` | ✗ unknown |
| off R2 `assert(p * w == p * u + 3 * p * v) by (nonlinear_arith) requires w == u + 3 * v;` | ✗ postcondition `p * w == p * u + 3 * p * v` |

The first probe is the plain solver, the second the nonlinear solver without the fact it needs: the
fn's `requires` `w == u + 3 * v` is not visible inside it.

### One more byte at the end

**R3 · a lemma call about `w@.push(d)`, made before `w.push(d)`,** changes the **context**. The
lemma's `ensures` speaks about the sequence it is given with `d` appended. Called on the old `w@`,
it describes exactly the `w@` that the push produces; called after the push, it would describe
`w@.push(d).push(d)`. The digit itself is `(y % 16) as u8`: a narrowing cast is exact when the value
is known to fit, and `y % 16 < 16` is known, so `d == y % 16`. A bare `y as u8` has no known
value. Placeholders: `v: Vec<u8>`, `y: u64`, the guide's `lemma_hex_push`.

| Experiment | Verifier |
|---|---|
| probe `assert(y as u8 == y % 16);` | ✗ unknown |
| off R3 `lemma_hex_push(w@, d);` | ✗ postcondition `hex_val(w@) == hex_val(v@) + pow16(v@.len()) * (y % 16)` · ✘ `hex_val(w.view()) == hex_val(old(v).view()) + pow16(old(v).view().len()) * (old(y) % 16)` |

### Worked combination

**W1 · R1 + R2 + R3:** split `x` into its `n` lowest hexadecimal digits `w` and the rest, so that
`x == hex_val(w) + 16^n * rest`. The loop keeps "digits written + the rest at its weight == x".
Before the loop: R1. In the body, before the push: R3 on the old `w@`, then R2 splits
`pow16(i) * y` into the digit's part and the rest's part. The rest's part is written
`16 * pow16(i) * (y / 16)`: `16 * pow16(i)` is `pow16(i + 1)` unfolded and `y / 16` is the next
`y`, so the product is the one the next pass's invariant mentions.

| Experiment | Verifier |
|---|---|
| off W1 `assert(pow16(0) == 1);` | ✗ invariant on entry `hex_val(w@) + pow16(i as nat) * y == x` |
| off W1 `hex_val(w@) + pow16(i as nat) * y == x,` | ✗ postcondition `hex_val(r.0@) + pow16(n as nat) * r.1 == x` · ✘ `hex_val(r.0.view()) + pow16(old(n)) * r.1 == old(x)` |
| off W1 `lemma_hex_push(w@, d);` | ✗ invariant maintained `hex_val(w@) + pow16(i as nat) * y == x` |
| off W1 `assert(pow16(i as nat) * y == pow16(i as nat) * d + 16 * pow16(i as nat) * (y / 16)) by (nonlinear_arith) requires y == 16 * (y / 16) + d;` | ✗ invariant maintained `hex_val(w@) + pow16(i as nat) * y == x` |

The exercise is W1 with base 256 and an exact length: add the bound `y < pow256(n - i)`, which at
`i = n` says `y < 1`, so the rest is 0 and `le_val(r@) == x`.

## Part 2 · `lemma_le_val_bound`

Statement: if `s` has at most `m` bytes, then `le_val(s) < 256^m`. `decode_le` uses it at `m = 8`.

**R4 · induction on a `nat` parameter** changes the **goal list**: `decreases m` (after the
`ensures`; in the exercise, after `END SPEC`), and a recursive call on `m - 1` under `m > 0`. The
call's `ensures` at `m - 1` is the induction hypothesis. Each recursive call adds the goal that its
measure is smaller, so a call on `m` itself fails. Placeholders: `m: nat`, the fact
`pow16(m) > m`.

| Experiment | Verifier |
|---|---|
| probe `r4_induction(m);` | ✗ termination `r4_induction(m);` |
| off R4 `r4_induction((m - 1) as nat);` | ✗ postcondition `pow16(m) > m` |

The exercise's lemma recurses on `m` too, not on `s` alone: when `s` is empty, `le_val(s) == 0`, but
`0 < pow256(m)` still needs `pow256(m - 1) > 0`, so that case also calls the lemma, on `s` itself
at `m - 1`. When `s` is not empty, the call is on the tail at `m - 1`.

## Part 3 · `decode_le`

Statement: read at most 8 bytes back into a `u64` with `r == le_val(s@)`. The loop reads from the
last byte down, `r = s[k] + 256 * r` (Horner's rule), because `le_val` peels off the first byte:
the suffix `s[k..]` unfolds into exactly that update. The bound lemma at `m = 8` and the value
`pow256(8) == 2^64` show that the update does not overflow.

### The loop

**R5 · loop isolation** changes the **context** inside a loop: the function's `requires` are
**not** known there. The body and the invariant see only the invariant and the loop's own facts. A
bound the body needs is restated in the invariant, where it holds trivially at the start, and
nothing in the loop changes it. Placeholders: `n: u32` with `requires n <= 1000`, the counter
`c: u32`, `k` counting down from `n`.

| Experiment | Verifier |
|---|---|
| off R5 `n <= 1000,` | ✗ overflow `c = c + 1000;` · ✘ `c + 1000 < 4294967296` |

In the exercise the restated `s.len() <= 8` gives the suffix's length `<= 8`, which the call of
`lemma_le_val_bound(…, 8)` requires.

### Unfolding on a suffix

**R6 · `assert(s.subrange(k, n).subrange(1, n - k) =~= s.subrange(k + 1, n));`** changes the
**context**. `hex_val` of the suffix `s[k..n]` unfolds into its first digit `s[k]` and `hex_val` of
its tail, and that tail is written `s.subrange(k, n).subrange(1, n - k)`. The verifier does not see
by itself that this is the suffix `s[k+1..n]`: `=~=` compares the two element by element.
Placeholders: `s: Seq<u8>`, `k: int` with `0 <= k < s.len()`.

| Experiment | Verifier |
|---|---|
| probe `assert(hex_val(s.subrange(k, s.len() as int)) == s[k] + 16 * hex_val(s.subrange(k + 1, s.len() as int)));` | ✗ unknown |
| off R6 `assert(s.subrange(k, s.len() as int).subrange(1, s.len() - k) =~= s.subrange(k + 1, s.len() as int));` | ✗ postcondition `hex_val(s.subrange(k, s.len() as int)) == s[k] + 16 * hex_val(s.subrange(k + 1, s.len() as int))` |

The probe sits before the step: the unfolding is not known yet.

### The update fits

**R7 · `assert(e == v) by (compute);`** changes the **goal**: Verus evaluates the closed term `e`
(no variables), unfolding the recursive spec fn as often as needed, and checks that it equals `v`.
Without it the verifier unfolds `pow16(8)` only one level and never learns its value, so a bound
`< pow16(8)` says nothing about overflow. In spec code a literal is an `int`, so it may be larger
than any machine type: `0x1_0000_0000` is `2^32`, one more than `u32::MAX`; in the exercise
`pow256(8)` is `0x1_0000_0000_0000_0000`, `2^64`. Placeholders: `y d: u32` with
`d + 16 * y < pow16(8)`.

| Experiment | Verifier |
|---|---|
| probe `assert(pow16(8) == 0x1_0000_0000);` | ✗ unknown |
| off R7 `assert(pow16(8) == 0x1_0000_0000) by (compute);` | ✗ overflow `d + 16 * y` · ✘ `tmp% + clip(u32, 16 * y) < 4294967296` |

Verus reports the overflow twice on the same line, once for `16 * y` and once for the `+`.

### Finishing the loop

**R8 · `assert(s.subrange(0, s.len() as int) =~= s);`** changes the **context**. After a loop that
ends at `k = 0`, the invariant speaks about the suffix `s.subrange(0, s.len())`, and the
postcondition about `s`. They are the same sequence, but the verifier sees that only by
extensionality. Placeholders: `s: Seq<u8>`, `c: nat` with `c == total(s.subrange(0, s.len()))`.

| Experiment | Verifier |
|---|---|
| probe `assert(c == total(s));` | ✗ unknown |
| off R8 `assert(s.subrange(0, s.len() as int) =~= s);` | ✗ postcondition `c == total(s)` |

### Worked combination

**W2 · R5 + R6 + R8:** the digit sum of a slice `s` (`s.len() <= 200`), read from the last element
down, in a `u16`. Invariant: the length bound restated (R5), `t` is the total of the suffix read so
far, and `t <= 255 * (s.len() - k)` bounds it for the `+`. Body: `k = k - 1`, then unfold the suffix
one element (R6). After the loop the suffix is all of `s` (R8).

| Experiment | Verifier |
|---|---|
| off W2 `s.len() <= 200,` | ✗ overflow `t = t + s[k] as u16;` · ✘ `tmp% + clip(u16, index(s, tmp%)) < 65536` |
| off W2 `assert(s@.subrange(k as int, s.len() as int).subrange(1, s.len() - k) =~= s@.subrange(k + 1, s.len() as int));` | ✗ invariant maintained `t == total(s@.subrange(k as int, s.len() as int))` |
| off W2 `assert(s@.subrange(0, s.len() as int) =~= s@);` | ✗ postcondition `t == total(s@)` |

The exercise has W2's shape, with Horner's update `r = s[k] as u64 + 256 * r` in place of the sum.
The sum's bound `t <= 255 * (len - k)` is replaced by the bound lemma at `m = 8` and the computed
value of `pow256(8)` (R7), given after the R6 assert, so that the suffix's value, which the update
computes, is known to be below `2^64`.

## Traps

- **A recursive spec fn as a factor of a product is not evaluated** (R1). The weight invariant at
  `i = 0` is `le_val(r@) + pow256(0) * x == x`, and without `assert(pow256(0) == 1);` before the
  loop it is "not satisfied before loop".
- **The product's shape matters.** In the `nonlinear_arith` split, write the rest's part as
  `256 * pow256(i) * (y / 256)`. Measured on the exercise: `pow256(i) * (256 * (y / 256))` and
  `256 * (pow256(i) * (y / 256))` both verify as asserts, but the weight invariant is then "not
  satisfied at end of loop body": they are not the product `pow256(i + 1) * y` of the next pass.
- **`nonlinear_arith` sees only its own `requires`** (R2). `y == 256 * (y / 256) + b` is known in
  the body, but the assert needs it in its `requires`.
- **Call the push lemma before the push** (R3). After `r.push(b)` the call `lemma_le_val_push(r@, b)`
  is about `r@.push(b)` with two `b`s: "invariant not satisfied at end of loop body".
- **`(y % 256) as u8`, not `y as u8`.** The truncating cast has no known value; the cast of
  `y % 256` equals `y % 256` (R3's probe).
- **Induct on `m`, not on `s` alone** (R4), and give the empty case a call too: on `s` itself at
  `m - 1`. `decreases s.len(),` alone gives "could not prove termination" (the empty case keeps
  `s`); `decreases s.len(), m,` verifies, but `m` alone is enough. Without any `decreases` Verus
  stops: "recursive function must have a decreases clause".
- **`requires` are forgotten inside loops** (R5). Without `s.len() <= 8` in the invariant the lemma
  call's `requires` cannot be shown.
- **`by (compute)` works on closed terms only.** `pow256(8)` has no variables; `pow256(k)` cannot be
  computed. `2^64` does not fit in a `u64`, but in spec code a literal is an `int`.
- **Usize in spec code.** `n - i` and `k` are `usize`: write `pow256((n - i) as nat)`,
  `pow256(i as nat)`, `s@.subrange(k as int, s.len() as int)`. `s.len() - k` and `k + 1` are already
  `int`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a recursive spec fn's value inside a product | `assert(pow256(0) == 1);` before the line that needs it | R1 |
| distribute a product | `assert(p * w == p * u + 3 * p * v) by (nonlinear_arith) requires w == u + 3 * v;` | R2 |
| the low byte of `y` | `let b: u8 = (y % 256) as u8;` | R3 |
| `le_val` after a push | `proof { lemma_le_val_push(r@, b); }` then `r.push(b);` | R3 |
| encode invariant | `le_val(r@) + pow256(i as nat) * y == x`, `y < pow256((n - i) as nat)` | W1 |
| induction on a `nat` | `decreases m,` and, under `m > 0`, a call on `(m - 1) as nat` | R4 |
| a `requires` fact inside the loop | restate it in the invariant | R5 |
| count down | `while k > 0 invariant k <= s.len(), … decreases k, { k = k - 1; … }` | W2 |
| unfold a first-element spec fn on a suffix | `assert(s@.subrange(k as int, n).subrange(1, n - k) =~= s@.subrange(k + 1, n));` | R6 |
| the value of a closed spec term | `assert(pow256(8) == 0x1_0000_0000_0000_0000) by (compute);` | R7 |
| turn a whole-length suffix into the sequence | `assert(s@.subrange(0, s.len() as int) =~= s@);` | R8 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
