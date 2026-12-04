# M072 · Mark-to-market with zip: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `u16`/`u64`, `Vec` and its view `v@`,
`spec fn`; M037's running total with an overflow bound, `subrange` and the `drop_last` `=~=`
unfolding; E093's loop `for x in it: v.iter()` with the ghost position `it.index@`; the
`by (nonlinear_arith)` bound on a product (E017, E046, M066; recapped in R4). **New here:** the std
adapter `zip` in a `for` loop and its pair `p.0`/`p.1`, and a spec fn that peels two sequences at
once.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M072` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at that return does not imply the clause | an invariant through `it.index@` that carries the fact out of the loop (R2), or the closing `=~=` (W1) |
| invariant not satisfied at end of loop body | invariant + body facts at the start of the pass, then the body, do not give the invariant at `it.index@ + 1` | the unfolding step for each sequence (R3) |
| possible arithmetic underflow/overflow | an exec `+ - *` may leave its type's range | a `by (nonlinear_arith)` bound for a product (R4); a bound on the total in the invariant, with the `requires` restated (W1) |
| assertion failed (on a `by (nonlinear_arith)` line) | the nonlinear check could not prove the fact from the block's own `requires` and the type ranges of the variables in it | give the block the bounds it needs in its `requires`, or state the fact over the narrow variables (R4) |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |
| note: while loop: not all errors may have been reported | information, not an error: Verus stopped after the first failures in that loop | fix those first |
| note: automatically chose triggers for this expression … low confidence | information about a `forall`, not an error; only the `verification results:: N verified, M errors` line counts | nothing; `#![auto]` on the `forall` silences it |

In the trees Verus writes `v.len()` as `spec_vec_len(v)` and `v[k]` as `v.view().index(k)`;
`old(v)` is `v` at the start of the function. `tmp%` stands for a subexpression (in `t + a * b`,
the old `t`), and `clip(u64, e)` is `e` cut to the `u64` range.

---

## Part 1 · `portfolio_value`

Statement: `qty[i]` is the size of position `i` in lots and `px[i]` its price in integer ticks per
lot, both `u16`; `value(qty, px)` is the sum of `qty[i] * px[i]` (it peels off the last position of
both sequences). Return that sum as a `u64`. The `requires` gives equal lengths, at most 1000, so the
total is at most `1000 · (2^16 − 1)^2 < 2^42`. The postcondition pins the result exactly; the zip
loop is asked for by the GOAL, since an index loop also verifies. Sizes are unsigned, so the
portfolio is long-only (no short positions). M066 already sums quantity times unit price under a
product bound; what this problem adds is walking two vectors in step with `zip`.

### The zip loop

**R1 · `for p in it: xs.iter().zip(ys.iter())`** changes the **context** in the loop body. `p` is a
pair of references: `p.0` points into `xs` and `p.1` into `ys`; read them as `*p.0` and `*p.1`.
`it.index@` (an `int`, spec code only) is the position of the pair. In the body Verus knows by
itself `*p.0 == xs@[it.index@]`, `*p.1 == ys@[it.index@]`, and that `it.index@` is below both
lengths. Placeholders: `xs ys: &Vec<u64>`, looking for a position where they agree.

| Experiment | Verifier |
|---|---|
| probe `assert(*p.0 == xs@[it.index@]);` | ✓ known |
| probe `assert(*p.1 == ys@[it.index@]);` | ✓ known |
| probe `assert(it.index@ < xs.len() && it.index@ < ys.len());` | ✓ known |
| probe `assert(*p.1 == xs@[it.index@]);` | ✗ unknown |

`p.1` is the element of `ys`, not of `xs`: the last probe mixes them up. The `return true` needs no
step: the known facts give `it.index@` as the witness for the `exists`.

**R2 · the invariant through `it.index@`, and equal lengths** change the **goal list**. As in E093,
`forall|j: int| 0 <= j < it.index@ ==> P(xs[j], ys[j])` holds at the start, one pass extends it,
and after the loop it holds at the final position. A zip loop stops at the **shorter** sequence, so
that final position is all of `xs` only when `xs.len() == ys.len()`: without the `requires` the
invariant covers only the shorter one. Placeholders: `xs ys: &Vec<u64>`, "every `xs[j] <= ys[j]`".

| Experiment | Verifier |
|---|---|
| off R2 `xs.len() == ys.len(),` | ✗ postcondition `r <==> forall\|j: int\| 0 <= j < xs.len() ==> xs[j] <= ys[j],` · ✘ `old(xs).view().index(j) <= old(ys).view().index(j)` |
| off R2 `forall\|j: int\| 0 <= j < it.index@ ==> xs[j] <= ys[j],` | ✗ postcondition `r <==> forall\|j: int\| 0 <= j < xs.len() ==> xs[j] <= ys[j],` · ✘ `old(xs).view().index(j) <= old(ys).view().index(j)` |

In the exercise the equal lengths are in the frozen `requires`; the invariant you write is about
the running total (W1 shows the shape).

### Unfolding a spec fn on two sequences

**R3 · one `assert(s.subrange(0, k + 1).drop_last() =~= s.subrange(0, k));` per sequence** changes
the **context**. A spec fn that peels the last element of two sequences at once (`agree` in the
guide, `value` in the exercise) unfolds on two prefixes only when the verifier knows, for **each**
of them, that the longer prefix without its last element is the shorter one. M037's step is
needed once per sequence: either one alone is not enough. Placeholders: `xs ys: Seq<u64>`, `k: int`.

| Experiment | Verifier |
|---|---|
| off R3 `assert(xs.subrange(0, k + 1).drop_last() =~= xs.subrange(0, k));` | ✗ postcondition `agree(xs.subrange(0, k + 1), ys.subrange(0, k + 1)) == agree(xs.subrange(0, k), ys.subrange(0, k))` |
| off R3 `assert(ys.subrange(0, k + 1).drop_last() =~= ys.subrange(0, k));` | ✗ postcondition `agree(xs.subrange(0, k + 1), ys.subrange(0, k + 1)) == agree(xs.subrange(0, k), ys.subrange(0, k))` |

### A product that cannot overflow

**R4 · `assert(x * y <= K) by (nonlinear_arith) requires A, B;`** changes the **context**. Verus's
automatic arithmetic is linear: it does not bound a product of two variables, even when each is
small, so every exec `x * y` leaves an overflow goal it cannot prove (measured even for two widened
`u8`s). The `by (nonlinear_arith)` block is proved by a separate nonlinear check from **its own
`requires` plus the type range of each machine-integer variable it mentions**, and from none of
the facts around it. `x` and `y` are `u32`, so their ranges give only `x < 2^32`: their bounds go
in the `requires`. Stated over the `u8`s `w` and `h`, the type ranges suffice and no `requires` is
needed. After the line, `x * y <= K` is known and the overflow goal follows. Placeholders: `w h: u8`
widened to `x y: u32`, `K = 0xFE01 = 255^2`.

| Experiment | Verifier |
|---|---|
| probe `let bad = x * y;` | ✗ overflow `let bad = x * y;` · ✘ `x * y < 4294967296` |
| probe `assert(x * y <= 0xFE01) by (nonlinear_arith);` | ✗ assertion `assert(x * y <= 0xFE01) by (nonlinear_arith);` |
| probe `assert(w * h <= 0xFE01) by (nonlinear_arith);` | ✓ known |
| off R4 `assert(x * y <= 0xFE01) by (nonlinear_arith) requires x <= 0xFF, y <= 0xFF;` | ✗ overflow `x * y` · ✘ `x * y < 4294967296` |

The first probe sits before the step, so the product is not bounded yet. The second has no
`requires`: `x <= 0xFF` is true outside the block but not visible inside it, and the `u32` range of
`x` is too wide. The third names the `u8`s themselves, whose range is enough. In the exercise your
widened `u64` values play the role of `x` and `y`.

### Worked combination

**W1 · R1 + R2 + R3:** count the positions where `xs` and `ys` agree with a counter `c: usize` in
one zip loop, with a `u32` counter `c` and `requires xs.len() == ys.len() <= 100_000`. Invariants:
the length bound, restated (inside the loop body the `requires` are forgotten, and the `+ 1` needs
it); `c` is `agree` of the two prefixes cut at `it.index@`; `c <= it.index@` bounds it for the
`+ 1`. Body: unfold `agree` one position, one `=~=` per sequence (R3). After the loop the `requires`
are known again; the prefixes are cut at the full length, and one more `=~=` per sequence makes each
the whole sequence.

| Experiment | Verifier |
|---|---|
| off W1 `xs.len() <= 100_000,` | ✗ overflow `c = c + 1;` · ✘ `c + 1 < 4294967296` |
| off W1 `c == agree(xs@.subrange(0, it.index@), ys@.subrange(0, it.index@)),` | ✗ postcondition `c == agree(xs@, ys@),` |
| off W1 `c <= it.index@,` | ✗ overflow `c = c + 1;` · ✘ `c + 1 < 4294967296` |
| probe `assert(xs.len() == ys.len());` | ✗ unknown |
| off W1 `assert(xs@.subrange(0, it.index@ + 1).drop_last() =~= xs@.subrange(0, it.index@));` | ✗ invariant maintained `c == agree(xs@.subrange(0, it.index@), ys@.subrange(0, it.index@)),` |
| off W1 `assert(ys@.subrange(0, it.index@ + 1).drop_last() =~= ys@.subrange(0, it.index@));` | ✗ invariant maintained `c == agree(xs@.subrange(0, it.index@), ys@.subrange(0, it.index@)),` |
| probe `assert(c == agree(xs@, ys@));` | ✗ unknown |
| off W1 `assert(xs@.subrange(0, xs.len() as int) =~= xs@);` | ✗ postcondition `c == agree(xs@, ys@),` |
| off W1 `assert(ys@.subrange(0, ys.len() as int) =~= ys@);` | ✗ postcondition `c == agree(xs@, ys@),` |

Only the bound is restated. The probe in the body shows that the equal lengths are forgotten there
too, and nothing in the body needs them: R1 already gives `it.index@` below both lengths. The
closing `=~=` on `ys` does need them, and after the loop they are known again. The probe after the
loop fails until the two closing `=~=` have run.

The exercise is W1 with a product in place of the `+ 1`: the total grows by `qty[i] * px[i]`, so
its bound is `it.index@` times the largest product, and the product itself needs R4.

## Traps

- **Read the pair through its references.** `*p.0` and `*p.1` are the elements; widen them
  (`*p.0 as u64`) before multiplying.
- **The product is nonlinear** (R4). No invariant bound helps until `a * b <= K` is known. The
  `by (nonlinear_arith)` block sees only its own `requires` and the type ranges of the variables
  it names: over the widened `a, b: u64`, put `a <= 0xFFFF, b <= 0xFFFF` in its `requires`.
- **The total needs its own bound,** linear in `it.index@`, with the length bound of the `requires`
  restated (loop isolation): `t + a * b` overflows otherwise. Pick the constant as the largest
  product. The equal lengths need no restating (W1).
- **Two sequences, two `=~=` per unfolding** (R3), and two closing `=~=` after the loop (W1).
- **zip stops at the shorter sequence.** The frozen `requires` makes the lengths equal; without it
  the loop would cover only the shorter vector (R2).
- **`subrange` takes `int`:** `it.index@` already is one; write `qty.len() as int`.
- **`it.index@` is ghost and `it` is gone after the loop** (E093): use them only in the invariant
  and in `assert`s.
- **An index loop also verifies,** and the spec cannot forbid it. The exercise asks for zip; use it.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a loop over the pairs of two vectors | `for p in it: xs.iter().zip(ys.iter()) invariant … { … }` | R1 |
| the two current elements | `*p.0`, `*p.1` (in spec code `xs@[it.index@]`, `ys@[it.index@]`) | R1 |
| the zip covers all of `xs` | `requires xs.len() == ys.len()` (known again after the loop) | R2, W1 |
| a `requires` fact the loop body needs (a length bound) | restate it in the invariant: `invariant xs.len() <= N,` | W1 |
| "every pair scanned so far is fine" | `invariant forall\|j: int\| 0 <= j < it.index@ ==> P(xs[j], ys[j]),` | R2 |
| unfold a spec fn on two prefixes | one `assert(s.subrange(0, k + 1).drop_last() =~= s.subrange(0, k));` per sequence | R3 |
| bound a product of two variables | `assert(x * y <= K) by (nonlinear_arith) requires x <= A, y <= B;` (no `requires` when the variables' own types bound them) | R4 |
| a running total over two prefixes | `invariant c == f(xs@.subrange(0, it.index@), ys@.subrange(0, it.index@)), c <= it.index@ * K,` | W1 |
| the prefix at full length is the whole | `assert(xs@.subrange(0, xs.len() as int) =~= xs@);` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
