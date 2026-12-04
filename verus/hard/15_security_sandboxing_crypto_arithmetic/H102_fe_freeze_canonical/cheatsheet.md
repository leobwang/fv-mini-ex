# H102 · Canonical field representative: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `u32`/`u64`, `spec fn`, `proof fn` and
`proof { }` blocks, fixed-size arrays `[T; N]` and `a[i]` in specs, `assert … by (bit_vector)` on
`&` and `>>` (E125), and M182: the radix-2^51 value `val` with inline literal weights, the split
lemma on one word, and a carry chain. **New here:** a carry chain whose top carry is a
**quotient**, stated as a two-sided bound instead of `/`; an **offset** that turns that quotient
into the comparison `val(h) >= p`; an exec helper whose `ensures` is a **summary** that keeps the
caller's proof small; and a branch-free **conditional subtraction** by add-and-mask.

**Words.** *p* is `2^255 - 19`, the prime of Curve25519. A *field element* is a number mod p,
stored as five `u64` *limbs* `h[0..5]` of radix `2^51`: `val(h) = h[0] + h[1]·2^51 + h[2]·2^102 +
h[3]·2^153 + h[4]·2^204` over unbounded integers. Limbs may hold a few bits more than 51, so one
number has several limb arrays, and `val(h)` may be `p` or more. The *canonical representative*
is the one with every limb `< 2^51` and value in `[0, p)`; it is what `to_bytes` serializes, so
equal field elements give equal bytes. The *quotient* `q` here is the number of `p`s to remove:
`q·p <= val(h) < q·p + p`, which is `q = ⌊val(h) / p⌋` written without division. With this
problem's input bounds `val(h) < 2p`, so `q` is 0 or 1. Since `2^255 = p + 19`, `val(h) >= p`
exactly when `val(h) + 19 >= 2^255`, that is, when carrying `val(h) + 19` through the limbs leaves
a carry of 1 out of the top. *Branch-free* (constant-time) code runs the same instructions for
every secret input: no `if` on `q`, so the subtraction of `q·p` is done arithmetically.
`x % m` in specs is the non-negative remainder.

**Why these words are banned.** `if`, `match` and the loop keywords would let control flow
depend on the secret `q` (a timing leak). `&&` and `||` short-circuit, which is also a branch.
Exec `/` and `%` by a literal are linear arithmetic for the default solver, which would replace
the `>>`/`&` split lemma (M182). The ban covers proof code too, so a proof states each fact on
its own line or with `==>`. The ban is a word check, not a constant-time check: an array lookup
indexed by `q` (`tbl[q as usize]` with `tbl = [0, 19]`, a cache-timing leak) or a library
call that branches inside (`19u64.checked_mul(q).unwrap_or(0)`) passes `./check` and still
leaks. Use only `+`, `*`, `&` and `>>` on the secret words.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H102` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| "Resource limit (rlimit) exceeded" on `fe_freeze` (`function body check`) | the solver ran out of steps: with both carry chains in one function it has about twenty split facts and two value relations to combine | move the q chain into its own fn, `quotient`, and use only its `ensures` (R4); asserting those three facts right after an inlined chain also works |
| possible arithmetic underflow/overflow, on `h[i] + (x >> 51)` (tree: `tmp% + (x >> 51) < 18446744073709551616 ✘`) | the carry `x >> 51` is not known to be small | call the split lemma on that word `x` before the addition (R2); the carry's bound comes from its equation |
| postcondition not satisfied, on `q * p() <= val(*h)` or `q <= 1` | the q chain's value relation is unknown: a word was not split | split every word of the chain, including the last (R2) |
| postcondition not satisfied, on `val(*h) < q * p() + p()` | the chain did not start from `h[0] + 19`, so `q` is the quotient by `2^255`, not by `p` | the offset 19 (R3) |
| postcondition not satisfied, on a limb bound `r[i] < pow2_51()` | a returned limb is not masked, or its word was not split | mask every word with `0x7_FFFF_FFFF_FFFF` and split it (R1, R5) |
| postcondition not satisfied, on `val(r) == val(*h) % p()` | the value relation is wrong or unknown: `q` instead of `19 * q`, the top carry not dropped, a word not split, or `quotient`'s ensures missing a bound | compare the code with the GOAL; keep both bounds by `p` in `quotient`'s ensures (R5) |
| assertion failed, on a bit fact such as `x & 0xFFF < pow2_12()` | the default solver does not know what `&` and `>>` compute | `by (bit_vector)` (R1) |
| `! line N: banned for this problem: if` (from `./check`) | a banned word outside the spec regions, proof code and helpers included | do the case split arithmetically (R5), or state the fact with `==>` |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the trees `tmp%` is an intermediate value Verus named (a limb read `h[i]`), `index(x, …)` is
`x[…]`, `old(x)` is the parameter `x` as passed in, and the inline constants appear as decimal
literals (`p()` is `57896…819949`, `pow2_51()` is `2251799813685248`).

---

## Part 1 · `fe_freeze`

Statement: for `h` with `h[0] < 2^51 + 19·2^13` and `h[1..5] < 2^51 + 2^13` (the output bounds
of M182's `fe_sub`), return `r` with every limb `< 2^51` and `val(r) == val(h) % p()`, the way
dalek's `to_bytes` does before it packs bytes: compute `q` by a carry chain on `h + 19`, then add
`19q`, carry, and drop the top carry. The two milestones are the helpers: `split_limb` (M182's
lemma) and `quotient`.

### The split lemma

**R1 · a split lemma on one plain word** changes the **goal**: the default solver knows nothing
about `&` and `>>`, so `x & 0xFFF < 2^12` and `x == (x & 0xFFF) + (x >> 12)·2^12` fail as plain
asserts. A `proof fn` on one word proves each by `by (bit_vector)`. This is M182's lemma; here it
is the `split_limb` milestone, at bit 51 with the mask `0x7_FFFF_FFFF_FFFF`. The `int` constant
`pow2_12()` may stand inside the `by (bit_vector)` formula, and so may `pow2_51()`: Verus turns it
into its literal, and the comparison and `+`/`*` around it are over unbounded integers (measured:
`x & 0x7_FFFF_FFFF_FFFF < pow2_51()` verifies, `… < pow2_51() - 1` gives "bitvector assertion not
satisfied"). A `u64` literal such as `0x8_0000_0000_0000u64` works too. Placeholders:
`x: u32`, split at bit 12 with the mask `0xFFF = 2^12 - 1`.

| Experiment | Verifier |
|---|---|
| probe `assert(x & 0xFFF < pow2_12());` | ✗ assertion `assert(x & 0xFFF < pow2_12());` |
| off R1 `assert(x & 0xFFF < pow2_12()) by (bit_vector);` | ✗ postcondition `x & 0xFFF < pow2_12(),` · ✘ `old(x) & 4095 < 4096` |
| off R1 `assert(x == (x & 0xFFF) + (x >> 12) * pow2_12()) by (bit_vector);` | ✗ postcondition `x == (x & 0xFFF) + (x >> 12) * pow2_12(),` · ✘ `old(x) == (old(x) & 4095) + (old(x) >> 12) * 4096` |

### The quotient

**R2 · a carry chain computes a quotient** changes the **context**: carry limb 0 into limb 1 and
keep only the carry `k` out of the top. With one split per carried word, the value is
`val2(x) = (kept part of x[0]) + (kept part of t)·2^12 + k·2^24`, and the two kept parts together
lie in `[0, 2^24)`. So `k·2^24 <= val2(x) < k·2^24 + 2^24`: `k` is `val2(x)` divided by `2^24`,
rounded down, as a two-sided bound. Everything is linear (the weights are literals), so the
splits are the only proof. Without the first split the carry into limb 1 is unbounded (an
overflow); without the last, nothing is known about `k`. Placeholders: the toy field's two `u32`
limbs, `val2(l) = l[0] + l[1]·2^12`, the word `t = x[1] + (x[0] >> 12)`.

| Experiment | Verifier |
|---|---|
| off R2 `proof { r1_split12(x[0]); }` | ✗ overflow `let t = x[1] + (x[0] >> 12);` · ✗ postcondition `k * pow2_24() <= val2(x),` · ✘ `tmp% + (index(x, tmp%) >> 12) < 4294967296` |
| off R2 `proof { r1_split12(t); }` | ✗ postcondition `k * pow2_24() <= val2(x),` · ✗ postcondition `val2(x) < k * pow2_24() + pow2_24(),` · ✘ `k * 16777216 <= val2(old(x))` · ✘ `val2(old(x)) < k * 16777216 + 16777216` |
| probe `assert(val2(x) == (x[0] & 0xFFF) + (t & 0xFFF) * pow2_12() + (t >> 12) * pow2_24());` | ✓ known |

In the exercise the chain has five words `x_0 … x_4`, starts from `h[0] + 19` (R3), and its top
carry is the quotient by `2^255`.

**R3 · an offset turns the quotient into a comparison** changes the **context**: carrying `v + 3`
instead of `v` (`3 = 2^24 - m`) gives the quotient `k` of `v + 3` by `2^24`, and `v + 3 >= 2^24`
exactly when `v >= m`. With `v < 2m`, `k` is 0 or 1, and the bound by `2^24` becomes the bound by
`m`: `k·m <= v < k·m + m`. The verifier derives this by itself, but it needs all three facts:
the bound `v < 2m` and both sides of the bound on `k`. Placeholders: `v, k: int`, the toy modulus
`m = 2^24 - 3`.

| Experiment | Verifier |
|---|---|
| off R3 `v < 2 * m(),` | ✗ postcondition `k <= 1,` · ✗ postcondition `v < k * m() + m(),` · ✘ `old(k) <= 1` · ✘ `old(v) < old(k) * 16777213 + 16777213` |
| off R3 `k * pow2_24() <= v + 3,` | ✗ postcondition `k <= 1,` · ✗ postcondition `k * m() <= v,` · ✘ `old(k) <= 1` · ✘ `old(k) * 16777213 <= old(v)` |
| off R3 `v + 3 < k * pow2_24() + pow2_24(),` | ✗ postcondition `v < k * m() + m(),` · ✘ `old(v) < old(k) * 16777213 + 16777213` |
| probe `assert(k == 1 ==> v >= m());` | ✓ known |

In the exercise the offset is 19 (`2^255 = p + 19`). `quotient`'s `requires` give
`val(h) < 2p` (the limb bounds are linear), so no lemma is called: the R3 step happens inside the
verifier once every word of the chain is split. Start the chain from `h[0]` without the 19 and
the upper bound `val(*h) < q * p() + p()` fails.

### A helper's ensures as a summary

**R4 · a call of an exec helper** changes the **context** by the helper's `ensures` only: the
caller learns nothing from the body, not even the exact value returned. That is a limitation and
a tool. A fact the caller needs must be in the `ensures`. In exchange, the facts the body needed
(its splits, its intermediate words) stay inside the helper and do not crowd the caller's proof.
`fe_freeze` with the q chain written inline has both chains' facts in one context and exceeds
the resource limit; with `quotient` it sees three facts about `q` and verifies at once: the two
bounds by `p`, and `q <= 1`. The last follows from the other two (`q·p <= val(h) < 2p`), so it is
only a shortcut, but without it `fe_freeze` passes `./check` (rlimit 10) and exceeds the strict
limit 5 used for the solutions. A summary may state a consequence that is cheap for the helper
and expensive for the caller.
Placeholders: a helper `r4_low_part(x: u32)` that returns `x & 0xFFF`, and a caller that doubles
the result.

| Experiment | Verifier |
|---|---|
| off R4 `lo < pow2_12(),` | ✗ postcondition `s < 2 * pow2_12(),` · ✗ overflow `a + a` |
| probe `assert(a == x & 0xFFF);` | ✗ assertion `assert(a == x & 0xFFF);` |

### The conditional subtraction

**R5 · subtract `k·m` by add-and-mask** changes the **context**: add `3k` to limb 0, carry, and
mask the top limb to 12 bits. The mask drops the top carry `c`, so
`val2(r) = val2(x) + 3k - c·2^24`. When `k` is the right quotient, `val2(x) - k·m` lies in
`[0, m)`, and `val2(r)` lies in `[0, 2^24)` (its limbs are masked). The two differ by
`(c - k)·2^24`, so `c == k` and `val2(r) == val2(x) - k·m`. The verifier does this by itself
after the splits, but only with **both** bounds on `k`: each one is a `requires` here. The same
instructions run for `k = 0` and `k = 1`: no branch. Placeholders: `x: [u32; 2]` with limbs
`< 2^13`, the quotient `k: u32` with `k <= 1`.

| Experiment | Verifier |
|---|---|
| off R5 `k * m() <= val2(x),` | ✗ postcondition `val2(r) == val2(x) - k * m(),` · ✘ `val2(r) == val2(old(x)) - old(k) * 16777213` |
| off R5 `val2(x) < k * m() + m(),` | ✗ postcondition `val2(r) == val2(x) - k * m(),` · ✘ `val2(r) == val2(old(x)) - old(k) * 16777213` |
| off R5 `proof { r1_split12(t0); }` | ✗ overflow `let t1 = x[1] + (t0 >> 12);` · ✗ postcondition `r[0] < pow2_12(),` · ✘ `tmp% + (t0 >> 12) < 4294967296` |
| off R5 `proof { r1_split12(t1); }` | ✗ postcondition `r[1] < pow2_12(),` · ✗ postcondition `val2(r) == val2(x) - k * m(),` · ✘ `r.view().index(1) < 4096` · ✘ `val2(r) == val2(old(x)) - old(k) * 16777213` |
| probe `let r = [t0 & 0xFFF, t1];` | ✗ postcondition `r[1] < pow2_12(),` · ✗ postcondition `val2(r) == val2(x) - k * m(),` · ✘ `r.view().index(1) < 4096` |

In the exercise the factor is 19, the chain has five words, and the `% p()` ensures needs no
lemma: once `val(r) == val(h) - q·p` with `0 <= val(r) < p` is known (linear), `%` by the
literal `p()` follows by itself (measured on the solution: no `vstd::arithmetic` lemma is
called).

### Worked combination

**W1 · R2 + R3 + R4 + R5:** the canonical **sum** of two canonical toy elements. The limb-wise
sum `s` has value `< 2m`. The helper `w1_quotient` runs R2's chain on `s + 3` (R3's offset) and
promises the two-sided bound by `m` (R4). R5's add-and-mask then gives a value below `m`. Each
bound in the helper's `ensures` is needed by R5's `requires`.

| Experiment | Verifier |
|---|---|
| off W1 `k * m() <= val2(s),` | ✗ precondition `(r5_cond_sub(s, k), k)` · ✘ `k * 16777213 <= val2(s)` |
| off W1 `val2(s) < k * m() + m(),` | ✗ precondition `(r5_cond_sub(s, k), k)` · ✗ postcondition `val2(r.0) < m(),` · ✘ `val2(s) < k * 16777213 + 16777213` |

The exercise is W1 with these changes: the input is one weakly reduced element, not a sum (its
bound `val(h) < 2p` comes from the limb bounds); five `u64` limbs split at bit 51; the offset and
the factor are 19; and the chain of R2 lives inside the helper `quotient`, while the chain of R5
is written in `fe_freeze` itself.

## Traps

- **Keep the q chain out of `fe_freeze`.** Inlined, the twenty split facts of both chains and the
  two value relations exceed the resource limit. Asserting only the two bounds by `p` right after
  an inlined chain verifies at the learner's limit (`./check`, rlimit 10) but not at the
  solutions' strict limit 5; asserting all three of `quotient`'s facts (with `q <= 1`) verifies at
  both, because the asserts then play the helper's `ensures`. The helper is the intended route.
- **Split every word, including the last one of each chain.** The last split is what tells the
  verifier anything about `x_4 >> 51` (the quotient) or `t_4 & mask` (the top limb).
- **Split the word whose bits you take**, `x_i` or `t_i`, right after computing it, not `h[i]`.
- **The offset 19 goes into the q chain, the factor 19 into the second chain.** Without the
  offset, `q` is the quotient by `2^255`; with `q` instead of `19 * q`, the value is off by `18q`.
- **Mask the top limb too.** That mask is the subtraction of `q·2^255`; without it the top limb
  is not `< 2^51` and the value is not reduced.
- **`quotient` needs both bounds by `p` in its `ensures`.** The caller learns only the `ensures`
  (R4), and R5's argument that the dropped carry equals `q` uses both. `q <= 1` alone is not
  enough; next to them it is redundant but keeps `fe_freeze` under the strict limit.
- **No `if`, `&&` or `||` anywhere outside the spec**, proof code included: write separate
  `requires`/`ensures` clauses instead of `&&`, and `A ==> B` instead of a case split.
- **`%` and `/` are banned too.** The proof needs neither: two-sided bounds say what `/` would.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| facts about `x & mask` and `x >> 51` | `proof fn split_limb(x: u64)`, each ensures `by (bit_vector)` | R1 |
| a power of two inside `by (bit_vector)` | `pow2_51()` as is (an `int` constant is fine there) | R1 |
| a quotient without `/` | `ensures k * m() <= v, v < k * m() + m()` | R2, R3 |
| the carry out of the top limb | one split per word of the chain, then `x_4 >> 51` | R2 |
| `q = 1` exactly when `val(h) >= p` | carry `val(h) + 19`: start the chain from `h[0] + 19` | R3 |
| keep a proof under the resource limit | move a sub-computation into an exec helper; the caller uses only its `ensures` | R4 |
| subtract `q·p` without a branch | `t_0 = h[0] + 19 * q`, carry, mask all five words with `0x7_FFFF_FFFF_FFFF` | R5 |
| the `% p()` ensures | nothing: `0 <= val(r) < p()` and `val(r) == val(h) - q * p()` close it | R5 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
