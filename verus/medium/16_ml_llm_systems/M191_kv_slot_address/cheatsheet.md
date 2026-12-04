# M191 · Paged KV slot address: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there, and
entries **W1**, **W2** are `w1_cell` and `w2_cells_distinct`. Toggle its step, save, and watch
the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` and `proof fn` with `requires`/`ensures`, `u32`/`u64`, `Vec` and its
view `v@`, `spec fn`, `if`/`else`, `let` in proof code. That for a divisor `d >= 1` the verifier
knows `0 <= x % d < d` by itself. **New here:** `assert … by (nonlinear_arith) requires …` for
`/` and `*` by a variable, bounding an exec product by a literal, `lemma_fundamental_div_mod`,
`Seq::no_duplicates` as injectivity.

**Domain words.** A *KV cache* holds the attention keys and values of every token a sequence has
seen. *Paged attention* (vLLM) cuts it into physical *blocks* of `bs` token *slots*; cache slot
`s` is offset `s % bs` of physical block `s / bs`. A sequence's *block table* maps its logical
block `i` to a physical block `table[i]`, so token position `p` sits at slot
`table[p / bs] * bs + p % bs`. vLLM computes exactly this per token (`slot_mapping`) before every
attention kernel launch.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M191` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the end does not imply that clause | the nonlinear assert (R1, W2) or lemma call (R3) that supplies the missing fact |
| possible arithmetic underflow/overflow | an exec `+ - *` may leave its type's range | bound the product by a literal with a nonlinear assert (R2) |
| precondition not satisfied, pointing at `table[i]` / `grid[i]` | the index is not known to be `< len()` | prove the index bound first (R1) |
| requires not satisfied, on an `assert … by (nonlinear_arith) requires A` | one of the assert's own `requires` `A` is not known at that point | prove it before the assert, or (for a branch condition) move the assert into that branch |
| assertion failed | the asserted fact is not known there | the step that would supply it |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only. `clip(u64, x)` is `x as u64` |
| note: function body check: not all errors may have been reported | Verus stopped listing failures in that function | fix the listed one and save again |

---

## Part 1 · `slot_of`

Statement: given one sequence's block table `table`, the block size `bs` (`1..=1024`), the number of
physical blocks `num_blocks` (at most 65536, every table entry below it) and a position
`pos < table.len() * bs`, return `slot(table, bs, pos) = table[pos / bs] * bs + pos % bs` as a
`u64`, and show it is `< num_blocks * bs`, so it lies inside the cache.

### Nonlinear facts on demand

**R1 · `assert(F) by (nonlinear_arith) requires A;`** changes the **goal**: `F` is proved with
nonlinear reasoning (products of variables, and `/` or `%` by a variable) from `A` alone, and
afterwards `F` is known. The function's `requires` and the facts known before the line are **not**
visible inside: restate in `A` what `F` needs. Each `A` is first a goal at that point. `F` and `A`
may mix `int` terms with exec variables (`blk: u32`) and sequence entries (`table[b1]`): inside, each
counts as a plain number, known to lie in its type's range (`u32`: `0 <= x < 2^32`). Placeholders:
a grid of `h` rows and width `w >= 1`, a flat index `0 <= k < h * w`; its row is `k / w`.

| Experiment | Verifier |
|---|---|
| probe `assert(k / w < h);` | ✗ unknown |
| probe `assert(k / w < h) by (nonlinear_arith);` | ✗ unknown |
| off R1 `assert(k / w < h) by (nonlinear_arith) requires w >= 1, 0 <= k < h * w;` | ✗ postcondition `k / w < h,` |

The second probe fails because `nonlinear_arith` does not see the function's `requires`.

### A product that cannot overflow

**R2 · bounding an exec product by a literal** changes the **goal list**: exec `x * y` of two
variables adds an overflow goal, and the verifier does not multiply bounds, so `w <= 1024` and
`h <= 65536` do not prove `w * h < 2^64`. A nonlinear assert `x * y <= LITERAL` closes it. The bound
must be a literal: a bound by another product (`x * y < n * m`) leaves `n * m` itself unbounded.
Widen to `u64` first, and parenthesise casts: `w64 * (h as u64)`. Placeholders: `w h: u32`,
`w64 = w as u64`.

| Experiment | Verifier |
|---|---|
| probe `assert(w64 * h <= 0x400_0000);` | ✗ unknown |
| off R2 `assert(w64 * h <= 0x400_0000) by (nonlinear_arith) requires w64 == w, w <= 1024, h <= 65536;` | ✗ overflow `w64 * (h as u64)` · ✘ `w64 * clip(u64, h) < 18446744073709551616` |

### Worked combination

**W1 · R1 + R2:** read cell `(r, c)` of a flat row-major grid, `grid[r * w + c]`. One nonlinear assert
`r * w + c < h * w <= 0x10_0000` gives both facts the read needs: the index is in range (R1) and the
`usize` arithmetic cannot overflow (R2, a literal bound).

| Experiment | Verifier |
|---|---|
| off W1 `assert(r * w + c < h * w <= 0x10_0000) by (nonlinear_arith) requires r < h, c < w, h <= 1024, w <= 1024;` | ✗ overflow `grid[(r as usize) * (w as usize) + (c as usize)]` · ✗ precondition `grid[(r as usize) * (w as usize) + (c as usize)]` · ✘ `clip(usize, clip(usize, r) * clip(usize, w)) + clip(usize, c) < 4294967296` |

`slot_of` runs W1 backwards: from the flat position to (block, offset), then through the table.
It needs one R1 assert for the index `pos / bs < table.len()`, and one assert on the chain
`phys * bs + off < num_blocks * bs <= 0x400_0000`: the first link is the postcondition, and the
literal at the end bounds the product (the overflow).

## Part 2 · `slots_distinct`

Statement: if `table` has no repeated physical block, two different positions `p1 != p2` below
`table.len() * bs` have different slots. This is why two tokens of one sequence never overwrite
each other's keys and values.

### Quotient and remainder determine the number

**R3 · `lemma_fundamental_div_mod(x, d)`** (from `vstd::arithmetic::div_mod`) changes the
**context**: afterwards `x == d * (x / d) + x % d` is known. With a variable `d` the verifier knows
bounds on `x / d` and `x % d`, but not this link, so two numbers with the same quotient and the same
remainder are not known to be equal. Placeholders: `x y d: int`, `d >= 1`.

| Experiment | Verifier |
|---|---|
| probe `assert(x == d * (x / d) + x % d);` | ✗ unknown |
| probe `assert(0 <= x % d < d);` | ✓ known |
| off R3 `lemma_fundamental_div_mod(x, d);` | ✗ postcondition `x == y,` |
| off R3 `lemma_fundamental_div_mod(y, d);` | ✗ postcondition `x == y,` |

### No repeated block

**R4 · `s.no_duplicates()`** changes the **context**. It is an open spec fn,
`forall|i, j| 0 <= i < s.len() && 0 <= j < s.len() && i != j ==> s[i] != s[j]`, so as a `requires`
it gives `s[i] != s[j]` with no call, but only for indices **known to be in range**. Placeholders:
`s: Seq<u32>`, indices `i != j`.

| Experiment | Verifier |
|---|---|
| off R4 `s.no_duplicates(),` | ✗ postcondition `s[i] != s[j],` |
| off R4 `0 <= i < s.len(),` | ✗ postcondition `s[i] != s[j],` |

### Worked combination

**W2 · `if`/`else` + R1:** two different cells `(r1, c1) != (r2, c2)` of a width-`w` grid have
different flat indices `r * w + c`. Split on the rows. In the same row the columns differ, and the
verifier sees it (`r1 * w` and `r2 * w` are then the same term). In different rows the two rows'
index ranges `[r * w, r * w + w)` are disjoint: nonlinear, and it needs `r1 != r2`, which is known
only in that branch, so it goes in the assert's `requires`.

| Experiment | Verifier |
|---|---|
| probe `assert(r1 * w + c1 != r2 * w + c2) by (nonlinear_arith) requires 0 <= c1 < w, 0 <= c2 < w;` | ✗ unknown |
| off W2 `assert(r1 * w + c1 != r2 * w + c2) by (nonlinear_arith) requires r1 != r2, 0 <= c1 < w, 0 <= c2 < w;` | ✗ postcondition `r1 * w + c1 != r2 * w + c2,` |

`slots_distinct` is W2 on (logical block, offset) pairs, with the table in between: split on
`p1 / bs == p2 / bs`. Same block: R3 on both positions shows the offsets differ. Different blocks:
R4 (after R1 puts both block indices in range) gives different physical blocks, and a W2-style
assert gives disjoint slot ranges.

## Traps

- **`nonlinear_arith` sees only its own `requires`** (R1). The function's `requires`, earlier asserts
  and the branch condition are invisible inside it: restate each fact it needs.
- **Bound the product by a literal** (R2). `phys * bs + off < num_blocks * bs` proves the second
  postcondition, but leaves the overflow of `phys * (bs as u64)` open, since `num_blocks * bs` has
  no known bound. Add `<= 0x400_0000` (65536 * 1024) to the same assert.
- **`no_duplicates` needs the indices in range** (R4). Prove `p1 / bs < table.len()` and
  `p2 / bs < table.len()` first, or the different-blocks assert reports "requires not satisfied"
  on `table[b1] != table[b2]`.
- **`x % d < d` is free, `x == d * (x / d) + x % d` is not** (R3). The same-block case needs the
  lemma on both positions.
- **Exec `/` and `%` on unsigned integers equal the spec ones**, and `u32 as u64`/`u32 as usize`
  are exact, so `pos / bs`, `pos % bs` and `table[blk as usize]` need no proof of meaning. Only
  their bounds need proof.
- **Parenthesise casts in arithmetic:** `phys * (bs as u64) + (off as u64)`.
- **With a literal block size (16) both parts verify with no proof text.** The variable `bs` is the
  reason this problem exists; the topic's other problems fix `bs = 16`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a fact about `x * y` or `x / d` with variables | `assert(F) by (nonlinear_arith) requires A1, A2;` | R1 |
| a row/block index in range | `assert(k / w < h) by (nonlinear_arith) requires w >= 1, 0 <= k < h * w;` | R1 |
| an exec product cannot overflow | `assert(x64 * y <= LIT) by (nonlinear_arith) requires x64 == x, x <= A, y <= B;` | R2 |
| link `/` and `%` by a variable | `lemma_fundamental_div_mod(x, d);` gives `x == d * (x / d) + x % d` | R3 |
| distinct entries of a duplicate-free Seq | `requires s.no_duplicates()` + `0 <= i < s.len()`, `0 <= j < s.len()`, `i != j` | R4 |
| index a flat grid safely | one assert `r * w + c < h * w <= LIT` | W1 |
| disjoint ranges `[t * d, t * d + d)` | `if t1 != t2 { assert(t1 * d + a != t2 * d + b) by (nonlinear_arith) requires t1 != t2, 0 <= a < d, 0 <= b < d; }` | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
