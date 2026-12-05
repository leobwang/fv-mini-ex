# H128 · Grouped program ordering is a bijection: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `spec fn`, `proof fn` with `requires`/`ensures`, `int`; spec `/` and `%`
on `int`; M229's vstd division lemmas (`lemma_fundamental_div_mod`, its converse,
`lemma_mul_is_commutative`) and its exists witnesses; M233's `by (nonlinear_arith) requires`.
**New here:** a divisor that is a product (R4); `let` names inside a nonlinear assert (R2);
regrouping three factors (R3); a `min`, written as an `if`, inside a product, and product order
there (R5);
an exists witness supplied by a lemma's `ensures` (R7); and the plan of the exercise, an explicit
inverse function that gives injectivity from a left inverse (W3) and surjectivity from a right
inverse. The domain: Triton tutorial 03's "grouped ordering" of programs onto output tiles, which
makes consecutive programs share rows of A and columns of B in L2.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H128` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the end does not imply that clause | the missing lemma call or nonlinear step |
| postcondition not satisfied on an `exists` | no term matching the trigger appeared at a witness, or the body fails there | call a lemma whose `ensures` mentions the trigger term at the witness (R7), or assert it |
| assertion failed (on `assert(F) by (nonlinear_arith) requires …`) | `F` does not follow from the assert's own `requires` | add the missing fact to its `requires`, a `let`'s definition included (R2) |
| requires not satisfied (on such an assert) | one of its `requires` is not known at that point | the step that proves it, placed above (often the division identity, R4) |
| precondition not satisfied (on a lemma call) | the callee's `requires` are not known at the call: `d != 0` for a product divisor (R4), `x == q * d + r` in that order for the converse (R6) | prove it first; the ✔/✘ tree lists the `requires` with the arguments filled in |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` marks a part not proved | look at the `✘` part only |
| `assert_nonlinear_by: Resource limit (rlimit) exceeded` | a nonlinear assert asked too much in one step | split it into smaller steps, each with only the `requires` it needs |

In the trees Verus writes every parameter as `old(x)`, also for a by-value parameter: `old(pm)` is
just `pm`.

---

## Part 1 · `lemma_tile_in_range`

Statement: every program `0 <= pid < num_m * num_n` gets a tile inside the grid:
`0 <= pid_m < num_m` and `0 <= pid_n < num_n`. Write `np = num_pid_in_group = gm * num_n`, `q = pid % np`
(pid's place in its group), `f = first_pid_m` and `gs = group_size_m`. Then `pid_m = f + q % gs`
and `pid_n = q / gs`, so the lemma needs `f < num_m` (the group starts in the grid, so `gs >= 1`)
and `q < gs * num_n`. The second is the real content: in the ragged last group `gs < gm`, and only
the bound `pid < num_m * num_n` keeps `q` below `gs * num_n` there. The MILESTONE
`lemma_group_split` collects these facts.

### Nonlinear steps

**R1 · `assert(F) by (nonlinear_arith) requires A, B;`** adds `A` and `B` to the **goal list** (each
must be known at that point), then proves `F` from `A` and `B` alone, with products of unknowns
allowed; afterwards `F` is in the **context**. The function's `requires` and earlier facts are not
visible inside, so a bare `by (nonlinear_arith)` does not see `w >= 1`. Placeholders: `w h: int`
with `w >= 1`, `h >= 1`.

| Experiment | Verifier |
|---|---|
| probe `assert(h * w >= 1);` | ✗ unknown |
| probe `assert(h * w >= 1) by (nonlinear_arith);` | ✗ unknown |
| off R1 `assert(h * w >= 1) by (nonlinear_arith) requires w >= 1, h >= 1;` | ✗ postcondition `h * w >= 1,` |

**R2 · a `let` name inside a nonlinear assert** is opaque: after `let n = h * w;` the nonlinear
solver still sees only its own `requires`, and `n == h * w` is not among them until you write it.
Restating the definition changes the **context** inside the assert. In the exercise this is every
`let np = num_pid_in_group(num_n, gm);` that a nonlinear step relies on. Placeholders: `w h: int`,
`n = h * w`.

| Experiment | Verifier |
|---|---|
| probe `assert(n >= 1) by (nonlinear_arith) requires w >= 1, h >= 1;` | ✗ unknown |
| off R2 `assert(n >= 1) by (nonlinear_arith) requires w >= 1, h >= 1, n == h * w;` | ✗ postcondition `h * w >= 1,` |

**R3 · three factors regrouped:** the verifier does not reassociate products, so
`f * (h * w) == (f * h) * w` is unknown to it; a nonlinear assert proves it and puts it in the
**context**. In the exercise the division identity at `np` writes `(gm * num_n) * group_id` (that is
`np * (pid / np)`), which must become `(group_id * gm) * num_n`, that is `first_pid_m * num_n`. Placeholders: frame `f` of a stack of
frames, `h` rows of `w` pixels each.

| Experiment | Verifier |
|---|---|
| probe `assert(f * (h * w) == (f * h) * w);` | ✗ unknown |
| off R3 `assert(f * (h * w) == (f * h) * w) by (nonlinear_arith);` | ✗ postcondition `f * (h * w) == (f * h) * w,` |

### Dividing by a product; a min inside a product

**R4 · `lemma_fundamental_div_mod(k, d);` at a product `d`** (vstd::arithmetic::div_mod) has the
**goal** `d != 0` at the call. When `d` is a product (`h * w`, or `num_pid_in_group`), that is a
product fact the verifier does not see, so prove the product positive first (R1). Afterwards the
**context** has `k == d * (k / d) + k % d`. Placeholders: `k h w: int` with `h, w >= 1`.

| Experiment | Verifier |
|---|---|
| off R4 `assert(h * w >= 1) by (nonlinear_arith) requires w >= 1, h >= 1;` | ✗ precondition `lemma_fundamental_div_mod(k, h * w);` |
| off R4 `lemma_fundamental_div_mod(k, h * w);` | ✗ postcondition `k == (h * w) * (k / (h * w)) + k % (h * w),` |

**R5 · `lemma_mul_is_commutative(x, y);` and an `if` inside a product** (vstd::arithmetic::mul):
afterwards `x * y == y * x` is in the **context**. The verifier splits the `if` of a spec fn such as
`mn(a, b)` (or `group_size_m`, a min written as an `if`) by itself, but it matches products only in
the order written: from `x < a * n` and `x < b * n` it knows `x < mn(a, b) * n` (probe) and not
`x < n * mn(a, b)`. Keep one order, or turn the product round. Placeholders: `x a b n: int`.

| Experiment | Verifier |
|---|---|
| probe `assert(x < mn(a, b) * n);` | ✓ known |
| off R5 `lemma_mul_is_commutative(n, mn(a, b));` | ✗ postcondition `x < n * mn(a, b),` |

### Worked combination

**W1 · R2 + R4 + R1:** a stack of `nf` frames of `n = h * w` pixels; offset `k < nf * n` is in frame
`k / n < nf`. First `n >= 1` (R1, with `n == h * w` in the `requires`, R2), then the division
identity at `n` (R4), then one nonlinear step whose `requires` carry `n >= 1`, the identity,
`0 <= k % n` and `k < nf * n`. Only that last line is a step here: without either earlier line, the
last assert's own `requires` fail (a "requires not satisfied" error, as in Traps).

| Experiment | Verifier |
|---|---|
| probe `assert(k / n < nf);` | ✗ unknown |
| off W1 `assert(k / n < nf) by (nonlinear_arith) requires n >= 1, k == n * (k / n) + k % n, 0 <= k % n, k < nf * n;` | ✗ postcondition `k / (h * w) < nf,` |

The exercise does W1 twice: once at `np` for `f < num_m` and the ragged bound (in
`lemma_group_split`, where R3 regroups the identity first), and once at `gs` for `q / gs < num_n`.

## Part 2 · `lemma_injective`

Statement: two programs in `[0, num_m * num_n)` with the same tile are the same program. The plan is
an explicit inverse: the MILESTONE `tile_to_pid(pm, pn, …)` names the program of tile `(pm, pn)`,
and the MILESTONE `lemma_left_inverse` proves `tile_to_pid(pid_m(pid), pid_n(pid)) == pid`. Then
equal tiles give equal programs, as in W3. Writing `tile_to_pid` is the creative step: undo the
ordering one level at a time (which group, then which column of the group, then which row).

### Reading a quotient and a remainder off a sum

**R6 · `lemma_fundamental_div_mod_converse(x, d, q, r);`** (vstd::arithmetic::div_mod) adds its
`requires` to the **goal list** (`d != 0`, `0 <= r < d`, `x == q * d + r`), then changes the
**context**: `q == x / d` and `r == x % d`. The product in its `requires` is `q * d`, the quotient
first; a sum written `d * q + r` does not match (probe). In the exercise `pid_m == group_id * gm +
q % gs` and, in Part 3, `tile_to_pid == group * np + (pn * gs + r)` are already in that order.
Placeholders: `pix(r, c, w) = r * w + c` with `0 <= c < w`.

| Experiment | Verifier |
|---|---|
| probe `lemma_fundamental_div_mod_converse(w * r + c, w, r, c);` | ✗ precondition `lemma_fundamental_div_mod_converse(w * r + c, w, r, c);` |
| off R6 `lemma_fundamental_div_mod_converse(pix(r, c, w), w, r, c);` | ✗ postcondition `row_of(pix(r, c, w), w) == r,` · ✗ postcondition `col_of(pix(r, c, w), w) == c,` · ✘ `row_of(pix(old(r), old(c), old(w)), old(w)) == old(r)` |

### Worked combinations

**W2 · R4 + R5:** the left inverse of a row-major framebuffer: `pix(row_of(k, w), col_of(k, w), w)
== k`. The identity gives `w * (k / w)`; `pix` writes `(k / w) * w`, so turn it round.

| Experiment | Verifier |
|---|---|
| off W2 `lemma_fundamental_div_mod(k, w);` | ✗ postcondition `pix(row_of(k, w), col_of(k, w), w) == k,` |
| off W2 `lemma_mul_is_commutative(w, k / w);` | ✗ postcondition `pix(row_of(k, w), col_of(k, w), w) == k,` |

**W3 · W2 twice: injectivity from a left inverse.** Two offsets with the same row and column are
each `pix` of that row and column (W2 at each), so they are equal; the verifier does the last step
itself, since equal arguments give equal results.

| Experiment | Verifier |
|---|---|
| off W3 `w2_left_inverse(k1, w);` | ✗ postcondition `k1 == k2,` |
| off W3 `w2_left_inverse(k2, w);` | ✗ postcondition `k1 == k2,` |

The exercise's left inverse has two levels where W2 has one: the converse lemma (R6) reads
`group_id` and `q % gs` off `pid_m`, and W2's pattern (R4, R5) rebuilds `q` from `q / gs` and
`q % gs`.

## Part 3 · `lemma_surjective`

Statement: every tile `(pm, pn)` with `0 <= pm < num_m` and `0 <= pn < num_n` is the tile of some
program in range. The witness is `tile_to_pid(pm, pn, …)`: the MILESTONE `lemma_pid_in_range`
shows it is in range, and the MILESTONE `lemma_right_inverse` shows its tile is `(pm, pn)`.
The right inverse is where the ragged last group matters again: for `r = pm % gm`, `r < gs` holds
because `pm < num_m`, and `pn * gs + r < gs * num_n <= num_pid_in_group` keeps the program inside
its group.

### An exists from a lemma's ensures

**R7 · a lemma call whose `ensures` mentions the trigger term at a witness** proves an `exists`.
The goal `exists|k| … #[trigger] row_of(k, w) …` needs a term `row_of(…, w)` in the **context**
(M229's rule: the verifier never invents a witness). R6's `ensures` writes
`row_of(pix(r, c, w), w)`, so calling it supplies the witness `pix(r, c, w)` and the facts about it,
with no separate assert. In the exercise the trigger is `pid_m(pid, …)`, and
`lemma_right_inverse`'s `ensures` writes `pid_m(tile_to_pid(pm, pn, …), …)`. Placeholders: `r c w: int`
with `w >= 1`, `0 <= c < w`.

| Experiment | Verifier |
|---|---|
| probe `assert(exists\|k: int\| row_of(k, w) == r && col_of(k, w) == c);` | ✗ unknown |
| off R7 `r6_converse(r, c, w);` | ✗ postcondition `exists\|k: int\| #[trigger] row_of(k, w) == r && col_of(k, w) == c,` |

## Traps

- **A nonlinear assert sees only its own `requires`** (R1). The function's `requires`, earlier
  asserts and lemma results are invisible inside it: pass each fact it needs, and keep the list
  short, or it runs out of resources.
- **`let` names are opaque to it** (R2). `let np = num_pid_in_group(num_n, gm);` is just a number
  inside `by (nonlinear_arith)` until `np == gm * num_n` is among the `requires`. Spec fn calls
  written out (`num_pid_in_group(num_n, gm)`) are unfolded there; `let` names are not.
- **"requires not satisfied" on a nonlinear assert** means a fact in its `requires` is not known
  yet, often the division identity (R4) that should come first. Fix the order, not the assert.
- **The divisor `num_pid_in_group` is a product** (R4): `lemma_fundamental_div_mod(pid, np)` needs
  `np != 0`, which only a nonlinear step gives.
- **The divisor `group_size_m` is a min.** `lemma_fundamental_div_mod(q, gs)` needs `gs != 0`. No
  nonlinear step is needed: once `first_pid_m < num_m` is known (from `lemma_group_split`) and
  `gm >= 1`, the verifier splits the `if` by itself and both branches are linear.
- **Product order** (R5, R6). `lemma_fundamental_div_mod` writes `d * (x / d)`, the converse wants
  `q * d + r`, `first_pid_m` is `group_id * gm`, and `num_pid_in_group` is `gm * num_n`. A product in
  the other order is a different term to the verifier: turn it round with
  `lemma_mul_is_commutative`, or keep every bound in one order (the `if` in `group_size_m` is split
  by itself only then).
- **The ragged last group.** `group_size_m` is `gm` except in the last group, when `gm` does not
  divide `num_m`. A proof that uses only `q < num_pid_in_group` gets `pid_n < num_n` for full groups
  and fails for the last one: the bound there comes from `pid < num_m * num_n`.
- **The inverse must use the group of the tile, not of a program.** `group_size_m` takes a pid, so
  `tile_to_pid` computes the height of row `pm`'s group itself, from `pm / gm`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a product fact from facts you list | `assert(F) by (nonlinear_arith) requires A, B;` | R1 |
| a nonlinear step about a `let n = …` | add `n == …` to its `requires` | R2 |
| regroup `f * (h * w)` as `(f * h) * w` | `assert(f * (h * w) == (f * h) * w) by (nonlinear_arith);` | R3 |
| `k == d * (k / d) + k % d` for a product `d` | prove `d >= 1` (R1), then `lemma_fundamental_div_mod(k, d);` | R4 |
| turn a product round, also around an `if` | `lemma_mul_is_commutative(x, y);` | R5 |
| read `x / d == q`, `x % d == r` off `x == q * d + r` | `lemma_fundamental_div_mod_converse(x, d, q, r);` (needs `0 <= r < d`) | R6 |
| prove `exists\|k\| … #[trigger] f(k) …` | call a lemma whose `ensures` mentions `f(t)` at a witness `t`, or `assert(f(t) == …);` | R7 |
| `k < nf * n` gives `k / n < nf` | identity at `n`, then `by (nonlinear_arith) requires n >= 1, k == n * (k / n) + k % n, 0 <= k % n, k < nf * n` | W1 |
| left inverse of `r * w + c` | `lemma_fundamental_div_mod(k, w); lemma_mul_is_commutative(w, k / w);` | W2 |
| injective from a left inverse `g(f(x)) == x` | call the left-inverse lemma at both points | W3 |
| Triton's ordering | `np = gm * num_n`, group `pid / np` from row `group * gm`, height `min(num_m - first, gm)`; `pid_m = first + q % height`, `pid_n = q / height`, `q = pid % np` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
