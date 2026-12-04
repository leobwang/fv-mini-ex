# H070 · Adler-32 with deferred modulo: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** (or **Wn**) here is function **rn_…** (or
**wn_…**) there. Toggle its step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `for` and `while` loops with invariants
and `decreases`, `u8`/`u16`/`u32`, slices and their view `s@`, `spec fn`, `proof fn`; unfolding a
last-element spec fn with `drop_last` and `=~=` (M037); invariants on values reduced by a literal
modulus, and the Adler-32 spec (M130). **New here:** induction over a concatenation `s + t`,
`by (nonlinear_arith)` for identities and for product bounds, the vstd lemma
`lemma_mul_mod_noop_right`, bounding an exec `+` on an exact (unbounded) running value with a lemma
call, and gluing a prefix and the next chunk with one `=~=`.

**Symbols.** For a byte string `s` with `n = s.len()`: `sum_bytes(s) = s[0] + … + s[n-1]`,
`sum_a(s) = 1 + sum_bytes(s)` (Adler-32's A), `sum_b(s)` is the sum of `sum_a(p)` over the non-empty
prefixes `p` of `s` (B), and `wsum(s)` is the sum of `sum_bytes(p)` over the same prefixes, which
is `n * s[0] + (n-1) * s[1] + … + 1 * s[n-1]`. `adler32(s) = (B % 65521) * 65536 + A % 65521`
(RFC 1950 §9). `x % m` is the remainder in `0 .. m-1`. `s + t` is concatenation, and `data[lo..hi)`
means `data@.subrange(lo, hi)`: the bytes at positions `lo` to `hi - 1`. NMAX = 5552 is zlib's
chunk length: the largest `n` with `65520 + n * 65520 + 255 * n * (n + 1) / 2 < 2^32`.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H070` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the end does not imply that clause | in an induction: the `=~=` unfolding (R2) or the recursive call (R1); in a product: `nonlinear_arith` (R3) or the mod lemma (R4) |
| invariant not satisfied at end of loop body | invariant + guard, then one pass of the body, do not give the invariant again | the regrouping of a product (R3), or the lemma that glues the prefix and the chunk (R7) |
| possible arithmetic underflow/overflow | an exec `+` may leave its type's range | call the bound lemma on the value after the update, in a `proof { }` block before it (R6) |
| assertion failed (on an `assert(..) by (nonlinear_arith)`) | `nonlinear_arith` could not prove it from the assert's own `requires` | restate every bound it needs in its `requires`, one per line (R5) |
| precondition not satisfied | a lemma or exec fn was called without its `requires` known (`lemma_nmax`'s bounds, `adler_chunk`'s `a < 65521`) | restate the fact in the loop invariant, or clip the chunk end (W3) |
| precondition not met: index in bounds for this access | `data[i]` with `i < data.len()` not known | restate `hi <= data.len()` in the invariant |
| type annotations needed (on `requires`) | a `by (nonlinear_arith) requires` was left with no clause, so Verus stops before verifying | keep at least one clause, or delete the `requires` |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the trees Verus writes a parameter `x` as `old(x)`, `s + t` as `s.add(t)`, and `e as nat` as
`clip(nat, e)`.

---

## Part 1 · `lemma_chunk_combine`

Statement: for a prefix `s` and the next chunk `t`, reducing A and B of `s` mod 65521, then adding
the chunk's exact contribution (`sum_bytes(t)` to A; `t.len()` times the reduced A, plus `wsum(t)`,
to B), then reducing again, gives A and B of `s + t` mod 65521. That is why one `%` per chunk is
sound.

### Induction over a concatenation

**R1 · a proof fn that calls itself** changes the **context**: the recursive call's `ensures`, at
the smaller argument, is the induction hypothesis. `decreases s.len()` makes the call legal, since
the argument is shorter. The verifier unfolds `odd(s)` one level by itself, but knows nothing about
`odd(s.drop_last())` until the call. Placeholders: `s: Seq<u8>`, the count of odd bytes `odd`.

| Experiment | Verifier |
|---|---|
| probe `assert(odd(s.drop_last()) <= s.len() - 1);` | ✗ unknown |
| off R1 `r1_odd_le(s.drop_last());` | ✗ postcondition `0 <= odd(s) <= s.len(),` |

**R2 · `assert((p + q).drop_last() =~= p + q.drop_last());`** changes the **context**. A spec fn
that peels off the last element, applied to `p + q`, unfolds only once the verifier sees that
"`p + q` without its last byte" is `p + q.drop_last()`. So the induction runs on `q`, and `p` stays
fixed. No base case is needed: for an empty `q` the verifier sees `p + q == p` by itself.
Placeholders: `p q: Seq<u8>`.

| Experiment | Verifier |
|---|---|
| probe `assert(odd(p + q) == odd(p + q.drop_last()) + (q.last() % 2) as int);` | ✗ unknown |
| off R2 `assert((p + q).drop_last() =~= p + q.drop_last());` | ✗ postcondition `odd(p + q) == odd(p) + odd(q)` |

### Products of two variables

**R3 · `assert(E) by (nonlinear_arith);`** changes the **goal**: the ordinary solver treats a
product of two *variables* as an unknown, so it cannot regroup `n * x - x` as `(n - 1) * x`, or
halve a product. `nonlinear_arith` proves such identities. A variable times a literal (`2 * x`) is
linear and needs nothing. Placeholders: `n x: int`.

| Experiment | Verifier |
|---|---|
| probe `assert(3 * x - x == 2 * x);` | ✓ known |
| off R3 `assert(n * x - x == (n - 1) * x) by (nonlinear_arith);` | ✗ postcondition `n * x - x == (n - 1) * x` · ✘ `old(n) * old(x) - old(x) == (old(n) - 1) * old(x)` |
| off R3 `assert(n * (n + 1) / 2 + (n + 1) == (n + 1) * (n + 2) / 2) by (nonlinear_arith);` | ✗ postcondition `n * (n + 1) / 2 + (n + 1) == (n + 1) * (n + 2) / 2` |

### Reducing inside a product

**R4 · `lemma_mul_mod_noop_right(n, x, m)`** (`use vstd::arithmetic::div_mod::lemma_mul_mod_noop_right;`,
requires `0 < m`) changes the **context**: `n * (x % m) % m == (n * x) % m`, the reduced factor on
the right. With a literal modulus the verifier reduces *sums* by itself,
`(z % 7 + x) % 7 == (z + x) % 7`, but not a reduced value inside a product with a variable.
Placeholders: `n x z: int`, the modulus 7.

| Experiment | Verifier |
|---|---|
| probe `assert((z % 7 + x) % 7 == (z + x) % 7);` | ✓ known |
| off R4 `lemma_mul_mod_noop_right(n, x, 7);` | ✗ postcondition `(z + n * (x % 7)) % 7 == (z + n * x) % 7` |

### Worked combination

**W1 · R1 + R2 + R3:** how `acc` (the sum of `odd` over the non-empty prefixes) splits over
`p + q`: `acc(p + q) == acc(p) + q.len() * odd(p) + acc(q)`. Every prefix of `p + q` that reaches
into `q` contains all of `p`, so each of those `q.len()` prefixes adds `odd(p)` once more. Induction
on `q`: peel its last byte (R2), the hypothesis on `q.drop_last()` (R1), `odd` of the longer
sequence `p + q` (R2's lemma), and one product regrouped (R3). Every line is needed:

| Experiment | Verifier |
|---|---|
| off W1 `assert((p + q).drop_last() =~= p + q.drop_last());` | ✗ postcondition `acc(p + q) == acc(p) + q.len() * odd(p) + acc(q)` |
| off W1 `w1_acc_concat(p, q.drop_last());` | ✗ postcondition `acc(p + q) == acc(p) + q.len() * odd(p) + acc(q)` |
| off W1 `r2_odd_concat(p, q);` | ✗ postcondition `acc(p + q) == acc(p) + q.len() * odd(p) + acc(q)` |
| off W1 `assert(n * odd(p) - odd(p) == (n - 1) * odd(p)) by (nonlinear_arith);` | ✗ postcondition `acc(p + q) == acc(p) + q.len() * odd(p) + acc(q)` |

The exercise's two concatenation milestones have W1's shape: `sum_bytes` alone (like `odd`), and
`sum_b`, which adds `sum_a` of the longer sequence (like `acc` adding `odd`). Then R4 reduces the
factor `sum_a(s) % 65521` in `t.len() * (sum_a(s) % 65521)`.

## Part 2 · `adler_chunk`

Statement: from `a, b < 65521`, add the chunk `data[lo..hi)` of at most 5552 bytes in `u32` with
**no** `%`, returning `a + sum_bytes(chunk)` and `b + (hi - lo) * a + wsum(chunk)` exactly. The
work is the overflow argument: `y` grows like the square of the chunk length, and 5552 is the
largest length for which it still fits.

### Bounding a product

**R5 · `assert(P) by (nonlinear_arith) requires A;`** changes the **goal list**: each `A` is a goal
at that point, and then `P` is proved from the `A`'s **alone**, not from the function's `requires`.
This is how to bound a product: the ordinary solver does not multiply `k <= 300` by `c <= 100`.
Write one hypothesis per line, each with a trailing comma, and the `;` on its own line.
Placeholders: `k c: int` with `0 <= k <= 300`, `0 <= c <= 100`.

| Experiment | Verifier |
|---|---|
| probe `assert(k * c <= 30000);` | ✗ unknown |
| off R5 `0 <= k <= 300,` | ✗ assertion `assert(k * c <= 300 * 100) by (nonlinear_arith)` |
| off R5 `0 <= c <= 100,` | ✗ assertion `assert(k * c <= 300 * 100) by (nonlinear_arith)` |

### A bound from a lemma

**R6 · a lemma call in a `proof { }` block before an exec `+`** changes the **context** of that
`+`'s overflow goal. In the guide `c` is the *exact* value `odd(v@)`, with no bound of its own. The
lemma's `ensures` (`odd(s) <= s.len()`) turns `v.len() < 255` into `c < 255`, so `c + 1` fits a
`u8`. Placeholders: `v: &[u8]`, `c: u8`.

| Experiment | Verifier |
|---|---|
| off R6 `r1_odd_le(v@);` | ✗ overflow `c + 1` · ✘ `c + 1 < 256` |

### Worked combination

**W2 · R1 + R3 + R5 + R6:** `odd` and `acc` of a window `v[lo..hi)` of at most 300 bytes, exact, in
`u16`. `acc` grows quadratically, so no linear bound `t <= i * K` keeps `t + c` in range. The
invariants keep the exact values (plus the restated `requires` the body needs). Each pass unfolds
one byte, then calls a bound lemma on the **longer** window `v[lo..i+1)` (R6), proved by induction
(R1) with one identity (R3), and bounds `k * (k + 1)` for the window length `k` (R5):
`300 * 301 / 2 = 45150` fits in a `u16`.

| Experiment | Verifier |
|---|---|
| off W2 `w2_bound(s.drop_last());` | ✗ postcondition `odd(s) <= s.len()` · ✗ postcondition `acc(s) <= s.len() * (s.len() + 1) / 2` |
| off W2 `assert(n * (n + 1) / 2 == (n - 1) * n / 2 + n) by (nonlinear_arith);` | ✗ postcondition `acc(s) <= s.len() * (s.len() + 1) / 2` |
| off W2 `w2_bound(v@.subrange(lo as int, i + 1));` | ✗ overflow `c = c + (v[i] % 2) as u16;` · ✗ overflow `t = t + c;` |
| off W2 `0 <= k,` | ✗ assertion `assert(k * (k + 1) <= 300 * 301) by (nonlinear_arith)` |
| off W2 `k <= 300,` | ✗ assertion `assert(k * (k + 1) <= 300 * 301) by (nonlinear_arith)` |

`adler_chunk` is W2 with Adler's sums and two starting values: the bound lemma there is split into
two milestones, `lemma_sums_bound` (W2's `w2_bound`) and `lemma_nmax` (two R5 bounds), and the
exact `y` invariant `b + (i - lo) * a + wsum(…)` needs one more R3 regrouping,
`(i - lo) * a + a == (i + 1 - lo) * a`.

## Part 3 · `adler32_fast`

Statement: `adler32(data@)` for data of any length. The exec code is given and frozen: it keeps
`a` and `b` reduced between chunks, calls `adler_chunk` on chunks of at most 5552 bytes, and
reduces once per chunk. You write its three holes: the loop invariants (M130's), a proof block
before the `adler_chunk` call, and a proof block after the loop.

### Gluing a prefix and the next chunk

**R7 · `assert(s.subrange(0, j) + s.subrange(j, k) =~= s.subrange(0, k));`** changes the
**context**: a fact about a concatenation `p + w` (from a concatenation lemma) now speaks about the
longer prefix. Without it the verifier does not see that the two sequences are equal, because the
equality is needed inside a spec fn's argument. Placeholders: `s: Seq<u8>`, `0 <= j <= k <= s.len()`.

| Experiment | Verifier |
|---|---|
| off R7 `assert(s.subrange(0, j) + s.subrange(j, k) =~= s.subrange(0, k));` | ✗ postcondition `odd(s.subrange(0, k)) == odd(s.subrange(0, j)) + odd(s.subrange(j, k))` |

### Worked combination

**W3 · R6 + R7 + an exec call:** `odd(v@) % 7`, reduced once per window of at most 300 bytes.
Each window end is clipped to `v.len()`, so that `w2_window`'s `requires` hold (the probe shows the
unclipped end). The window's exact count is glued onto the prefix (R7) and only then reduced. A
bound lemma (R6) keeps `c + w.0` in range: `w2_window`'s `ensures` give `w.0`'s exact value and no
bound.

| Experiment | Verifier |
|---|---|
| probe `let hi = j + 300;` | ✗ overflow `let hi = j + 300;` · ✗ precondition `w2_window(v, j, hi)` · ✘ `j + 300 < 18446744073709551616` |
| off W3 `r7_glue(v@, j as int, hi as int);` | ✗ invariant maintained `c == odd(v@.subrange(0, j as int)) % 7` |
| off W3 `r1_odd_le(v@.subrange(j as int, hi as int));` | ✗ overflow `c = (c + w.0) % 7;` · ✘ `c + w.0 < 65536` |
| off W3 `assert(v@.subrange(0, v.len() as int) =~= v@);` | ✗ postcondition `r == odd(v@) % 7` |

`adler32_fast`'s frozen exec code is W3's loop with two reduced values; its holes are W3's
invariants and proof. Its first proof block calls `lemma_chunk_combine` at the prefix and the
chunk, in place of `r7_glue`, and then glues them (R7). That block sits *before* the
`adler_chunk` call, unlike W3's: its facts do not mention the call's result `r`, so they hold
after the call too. In `adler32_fast` no bound lemma is needed for the `%`: `r.0 % 65521` and
`r.1 % 65521` cannot overflow.

## Traps

- **No `%` inside `adler_chunk`.** Its `ensures` asks for the exact sums, so reducing per byte (as
  in M130) fails the postcondition. And `adler32_fast`'s exec code is frozen around the
  `adler_chunk` call, so M130's per-byte loop cannot replace it. The overflow proof cannot be
  dodged.
- **`y` has no linear bound.** M037's `acc <= i * K` does not work for a sum that grows
  quadratically. Keep `y` exact in the invariant, and bound `y + x` with the two milestones.
- **Bound the value after the update.** Call `lemma_sums_bound` on `data[lo..i+1)` (the longer
  chunk) and `lemma_nmax` at `i + 1 - lo`, not at `i - lo`.
- **`(i - lo) * a + a` is not `(i + 1 - lo) * a` to the solver.** A product of two variables needs
  `nonlinear_arith` (R3). Without it the `y` invariant is "not satisfied at end of loop body".
- **`nonlinear_arith` sees only its own `requires`** (R5), not the lemma's. Restate every bound,
  one per line. A `requires` with no clause stops Verus with "type annotations needed".
- **Loop isolation:** inside the chunk loop the `requires` are forgotten. `lemma_nmax` needs
  `a < 65521`, `b < 65521` and `hi - lo <= 5552` again, and `data[i]` needs `hi <= data.len()`.
- **`sum_b` adds `sum_a` of the longer sequence.** `lemma_sum_b_concat` calls
  `lemma_sum_bytes_concat(s, t)` on the whole `t`, besides its own recursive call on `t.drop_last()`.
- **`lemma_mul_mod_noop_right(x, y, m)` reduces the right factor:** `x * (y % m) % m == (x * y) % m`.
  In `lemma_chunk_combine` the reduced factor is `sum_a(s) % 65521`, so `y` is `sum_a(s)`.
- **The chunk end `j + 5552` can overflow `usize`.** That is why the frozen driver tests
  `data.len() - j > 5552` (safe because `j <= data.len()`, which your invariant must say) and
  clips to `data.len()` (W3's probe).
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| induction hypothesis | `lemma(s.drop_last());` in a proof fn with `decreases s.len()` | R1 |
| unfold a last-element spec fn on `s + t` | `assert((s + t).drop_last() =~= s + t.drop_last());` | R2 |
| regroup a product of two variables | `assert((n - 1) * x + x == n * x) by (nonlinear_arith);` | R3 |
| halve a product | `assert((n - 1) * n / 2 + n == n * (n + 1) / 2) by (nonlinear_arith);` | R3 |
| reduce a factor inside a product | `lemma_mul_mod_noop_right(n, x, m);` gives `n * (x % m) % m == (n * x) % m` | R4 |
| reduce a sum mod a literal | nothing: `(z % 7 + x) % 7 == (z + x) % 7` is known | R4 |
| bound a product | `assert(k * c <= K * C) by (nonlinear_arith) requires 0 <= k <= K, 0 <= c <= C;` (one per line) | R5 |
| an exec `+` on an exact running value | `proof { bound_lemma(longer_prefix); }` just before it | R6 |
| prefix + chunk = longer prefix | `assert(s.subrange(0, j) + s.subrange(j, k) =~= s.subrange(0, k));` | R7 |
| a chunk end that cannot overflow | `let hi = if n - j > N { j + N } else { n };` | W3 |
| zlib's NMAX | `65520 + n * 65520 + 255 * n * (n + 1) / 2 < 2^32` exactly for `n <= 5552` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
