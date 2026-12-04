# M139 · Arithmetic shift right is floor division: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `proof fn` with `requires`/`ensures`, `spec fn`, `u16`/`u32`, `int`,
`if`/`else` in proofs. From E112: `assert(A ==> F) by (bit_vector);` for a fact that holds in one
case only, writing such a fact as a sum (`+`, which is `int` arithmetic even inside bit_vector) so
the ordinary solver can use it, and the fact that a cast that fits (`x as i32` with `x < 2^31`)
needs no proof. From E051: vstd's `pow2(n)` (2^n on `nat`) and the vstd::bits lemmas that read a
right shift as a division by `pow2`. From E030, M026 and M138: the division identity
(`lemma_fundamental_div_mod`) and its converse (`lemma_fundamental_div_mod_converse`). From E111:
`requires` and `let` names never reach a `by (bit_vector)` assert. R1, R2, R4 and R5 review these
on the guide's own objects. **New here:** bitwise NOT (`!`) in a bit-vector
fact, turned into a number with a sum (R3); the floor quotient of a **negative** `int`, where the
quotient and remainder you hand the converse are not the ones truncation would give (R5, W1);
splitting a product of two unknowns with vstd's distributive lemma in place of `nonlinear_arith`,
which this problem bans (R6).

**The model (this topic's convention).** A register is a `u32`. Its signed meaning comes only from
`signed(x)`: `x` if `x < 2^31`, else `x - 2^32` (two's complement: bit 31 is the sign). RV32I's
SRA/SRAI (RISC-V Unprivileged ISA 20191213) shifts a register right by `k < 32` places
**arithmetically**: the k bits shifted in at the top are copies of bit 31. The spec writes it the
way Rust computes it: read `x` as an `i32` (same bits), `>>` on an `i32` (arithmetic), read back as
a `u32`. The theorem says that the shift divides the signed value by 2^k and rounds toward minus
infinity (floor). Spec `/` on `int` is Euclidean division (the remainder is never negative:
`7 / -2 == -3`); for a positive divisor, the only kind here, that is floor division:
`-7 / 2 == -4`. Rust's `i32` `/` rounds
toward zero (`-7 / 2 == -3`), which is why compilers do not turn `x / 2` on a signed `x` into a
plain `x >> 1`.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M139` checks that.
To try a step of the exercise, copy `problem.rs` and run `tools/check-file <copy>` on the copy.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under the `ensures` clause) | what the ordinary solver knows at the end does not give the clause | the missing link: a shift lemma (R2), a sum for a bit operation (R3), a div_mod lemma (R4, R5) |
| precondition not satisfied, with a second `-->` into `arithmetic/div_mod.rs` | a div_mod lemma's `requires` is not known at the call. The second `-->` points at that clause: `d != 0` or `0 <= r < d` (the divisor is not known positive), or `x == q * d + r` (the converse's equation; the tree shows `tmp% == tmp% * p + tmp% ✘`) | `lemma_pow2_pos` for the divisor (R1); for the equation, the identity (R4) and a distributive lemma call (R6) |
| bitvector assertion not satisfied | the bit-vector solver found an input where the fact is false: often a fact about one case, stated with no guard | guard it with its case, `A ==> F` (E112) |
| assertion failed | a plain `assert` the ordinary solver cannot prove: `>>`, `!` or a product of two unknowns in it | the entry that gives that construct's meaning |

In the ✔/✘ tree `old(x)` is the parameter `x` as it was passed in, a `pow2(k as nat)` prints as
`pow2(k)`, and the arguments of a library lemma's `requires` print as `tmp%`.

---

## Part 1 · `sra_floor`

Statement: for every register `x: u32` and shift amount `k < 32`,
`signed(sra(x, k)) == signed(x) / (pow2(k as nat) as int)`: the arithmetic shift is floor division
by 2^k of the signed value.

### Powers of two and shifts

**R1 · `lemma_pow2_pos(k);`** changes the **context**: afterwards `pow2(k) > 0` is known. vstd's
`pow2` is defined through a general power function, and the verifier does not see that it is
positive. Every fact about `/` or `%` by `pow2(k)` needs it: for a positive divisor `d` the
verifier knows `0 <= a % d < d` by itself, and the div_mod lemmas (R4, R5) require `d != 0`.
Placeholders: `a: int`, `k: nat`.

| Experiment | Verifier |
|---|---|
| probe `assert(pow2(k) > 0);` | ✗ unknown |
| off R1 `lemma_pow2_pos(k);` | ✗ postcondition `0 <= a % (pow2(k) as int) < pow2(k)` |

**R2 · `lemma_u32_shr_is_div(a, k);`** (with `k < 32` known) changes the **context**: afterwards
`(a >> k) == a as nat / pow2(k as nat)` is known. Outside bit_vector, `>>` has no arithmetic
meaning; vstd proves the link once, and the call puts it in the context for these `a` and `k`.
`a >> k <= a` then follows from R1. Placeholders: `a k: u32` with `k < 32`.

| Experiment | Verifier |
|---|---|
| probe `assert((a >> k) <= a);` | ✗ unknown |
| off R2 `lemma_u32_shr_is_div(a, k);` | ✗ postcondition `(a >> k) <= a` |

### Bitwise NOT as a number

**R3 · `assert(h + !h == 0xFFFFu16) by (bit_vector);`** changes the **context**. `!h` flips every
bit of `h`. Like `|` and `^`, it means nothing to the ordinary solver. Adding `h` and `!h` sets
every bit with no carry, so the sum is all ones, and stated with `+` (an `int` sum) the ordinary
solver can compute `!h` from it. The same value written as `0xFFFF ^ h` is just as true and
useless to it. Once `!h` is a number, facts like "the complement of a halfword with bit 15 set has
bit 15 clear" are plain arithmetic. Placeholders: `h: u16`; in a `u32` all ones is `0xFFFF_FFFF`.

| Experiment | Verifier |
|---|---|
| probe `assert((!h) as int == 0xFFFF - h);` | ✗ unknown |
| off R3 `assert(h + !h == 0xFFFFu16) by (bit_vector);` | ✗ postcondition `(!h) as int == 0xFFFF - h` |
| probe `assert(h >= 0x8000 ==> !h < 0x8000);` | ✓ known |

The first probe sits after the `^` fact: that fact is known there, and it does not help.

### Floor division

**R4 · `lemma_fundamental_div_mod(a, d);`** (with `d != 0` known) changes the **context**:
afterwards `a == d * (a / d) + a % d` is known. For a divisor that is a variable the verifier knows
only bounds on `a / d` and `a % d`, not this link between them. Note the order in the product: the
divisor comes first. Placeholders: `a d: int` with `d > 0`.

| Experiment | Verifier |
|---|---|
| probe `assert(d * (a / d) <= a);` | ✗ unknown |
| off R4 `lemma_fundamental_div_mod(a, d);` | ✗ postcondition `d * (a / d) <= a` |
| probe `assert(a - d < d * (a / d));` (after the step) | ✓ known |

**R5 · `lemma_fundamental_div_mod_converse(a, d, q, r);`** first adds its `requires` to the
**goal list**: `d != 0`, `0 <= r < d` and `a == q * d + r` (here the quotient comes first). Then
it changes the **context**: `q == a / d` and `r == a % d`. Use it to compute a floor quotient that
you can already name. With `d > 0`, spec `/` on `int` floors also for a negative `a`: `-1 / d` is `-1` for every
`d > 0`, with remainder `d - 1`. The verifier evaluates a division of two literals by itself, but
not one by a variable. Placeholders: `d: int` with `d > 0`.

| Experiment | Verifier |
|---|---|
| probe `assert(-7int / 2 == -4);` | ✓ known |
| probe `assert((-1int) / d == -1);` | ✗ unknown |
| off R5 `lemma_fundamental_div_mod_converse(-1, d, -1, d - 1);` | ✗ postcondition `(-1int) / d == -1` |

**R6 · `lemma_mul_is_distributive_sub(d, q, 2);`** changes the **context**: afterwards
`d * (q - 2) == d * q - d * 2` is known. The ordinary solver does not distribute a product of two
unknowns over a sum or difference, so it cannot turn R4's `d * q` into the `(q - 2) * d` that R5's
`requires` mentions. vstd proves the distributive law once, and the call puts it in the context at
these arguments. `nonlinear_arith` would do the same, and it is banned in this problem: given the
right facts it proves the exercise's whole floor-division step in one call. Pick the call whose
right side has R4's product `d * q` (W1 shows why). Placeholders: `a d q r: int` with
`a == d * q + r`.

| Experiment | Verifier |
|---|---|
| probe `assert((q - 2) * d == d * q - 2 * d);` | ✗ unknown |
| off R6 `lemma_mul_is_distributive_sub(d, q, 2);` | ✗ postcondition `a - 2 * d == (q - 2) * d + r` |

### Worked combinations

**W1 · R4 + R6 + R5:** one period less gives one quotient less, `(a - d) / d == a / d - 1`. With
`q = a / d`, the identity (R4) gives `a == d * q + a % d`. The converse at `a - d` with quotient
`q - 1` and the same remainder (R5) needs `a - d == (q - 1) * d + a % d`. That needs the product
`(q - 1) * d` split (R6), and the split must have R4's `d * q` on its right side:
`lemma_mul_is_distributive_sub(d, q, 1)` gives `d * (q - 1) == d * q - d * 1` and works. vstd's
other form, `lemma_mul_is_distributive_sub_other_way(d, q, 1)`, gives
`(q - 1) * d == q * d - 1 * d`, which is just as true, and in this proof the converse's equation
stays unknown after it (tested on a copy: "precondition not satisfied" on the converse call).

| Experiment | Verifier |
|---|---|
| off W1 `lemma_fundamental_div_mod(a, d);` | ✗ precondition `lemma_fundamental_div_mod_converse(a - d, d, q - 1, a % d);` · ✘ `tmp% == tmp% * d + tmp%` |
| probe `assert(a - d == (q - 1) * d + a % d);` | ✗ unknown |
| off W1 `lemma_mul_is_distributive_sub(d, q, 1);` | ✗ precondition `lemma_fundamental_div_mod_converse(a - d, d, q - 1, a % d);` · ✘ `tmp% == tmp% * d + tmp%` |
| off W1 `lemma_fundamental_div_mod_converse(a - d, d, q - 1, a % d);` | ✗ postcondition `(a - d) / d == a / d - 1` |

**W2 · R1 + R2 + R4:** round an address `a: u32` down to the start of its 2^k-byte page,
`pow2(k) * (a >> k)`. It is at most `a`, and `a` is less than one page past it. The shift lemma
makes `a >> k` a quotient (R2), the identity gives the quotient and remainder link (R4), and both
need the divisor positive (R1).

| Experiment | Verifier |
|---|---|
| off W2 `lemma_pow2_pos(k as nat);` | ✗ precondition `lemma_fundamental_div_mod(a as int, pow2(k as nat) as int);` · ✗ postcondition `a - pow2(k as nat) * (a >> k) < pow2(k as nat)` |
| off W2 `lemma_u32_shr_is_div(a, k);` | ✗ postcondition `pow2(k as nat) * (a >> k) <= a` · ✗ postcondition `a - pow2(k as nat) * (a >> k) < pow2(k as nat)` · ✘ `pow2(old(k)) * (old(a) >> old(k)) <= old(a)` |
| off W2 `lemma_fundamental_div_mod(a as int, pow2(k as nat) as int);` | ✗ postcondition `pow2(k as nat) * (a >> k) <= a` · ✗ postcondition `a - pow2(k as nat) * (a >> k) < pow2(k as nat)` · ✘ `old(a) - pow2(old(k)) * (old(a) >> old(k)) < pow2(old(k))` |

The exercise uses W2's two lemmas in the non-negative case and W1's shape in the negative case,
on a different identity: there the number being divided is negative and the quotient is
`-1 - (y / p)` for some `y >= 0`. In between, R3 turns the bits of the negative case into numbers.

## Traps

- **The non-negative case needs no bit-vector fact.** For `x < 2^31` the cast `x as i32` fits, and
  the ordinary solver already knows that `sra(x, k)` is `x >> k` (E112). Only the shift lemma
  (R2) is missing there.
- **The negative case's bit fact is false without its guard:** "bitvector assertion not
  satisfied". Guard it with `x >= 0x8000_0000u32 ==>`.
- **`!` is opaque to the ordinary solver** (R3). A fact like `sra(x, k) == !(…)` is true, and the
  postcondition still fails. Write complements as sums with all ones, and give the value of `!x`
  itself the same way.
- **Two lemmas, two orders of the product.** `lemma_fundamental_div_mod` gives `d * (a / d)`;
  the converse asks for `q * d`. Split the product with a distributive lemma whose right side has
  the identity's `d * q` (R6, W1). Whether the other form also works depends on the proof: in W1
  it does not; in the exercise both do.
- **`nonlinear_arith` and the `nonlinear` attribute are banned.** `./check` reports
  "banned for this problem" for either name anywhere outside the spec region. The floor division
  of the negative case is the lesson; use the div_mod lemmas and a distributive lemma.
- **The divisor must be known positive** (R1). Without `lemma_pow2_pos` both div_mod lemma calls
  fail with "precondition not satisfied".
- **Spec `/` is not Rust's `/`.** In spec code `-7 / 2 == -4` (floor). Rust's `i32` `/` would give
  -3. The theorem is about floor division, and that is what an arithmetic shift computes.
- **Spec `/` floors only for a positive divisor.** It is Euclidean division: `7 / -2 == -3`, not
  -4. Here the divisor is always `pow2(k) > 0`, so the two agree.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| `pow2(k)` is positive | `lemma_pow2_pos(k);` | R1 |
| `>>` on a `u32` as a division | `lemma_u32_shr_is_div(a, k);` gives `a >> k == a / pow2(k)` | R2 |
| the value of `!h` | `assert(h + !h == 0xFFFFu16) by (bit_vector);` | R3 |
| `a == d * (a / d) + a % d` | `lemma_fundamental_div_mod(a, d);` | R4 |
| the floor quotient of `a` is `q` | `lemma_fundamental_div_mod_converse(a, d, q, r);` with `0 <= r < d`, `a == q * d + r` | R5 |
| split a product for the converse | `lemma_mul_is_distributive_sub(d, q, 2);` gives `d * (q - 2) == d * q - d * 2` | R6 |
| a fact for one case only | `assert(A ==> F) by (bit_vector);` | E112 |
| signed value of a `u32` (this topic) | `signed(x)`: `x` if `x < 2^31`, else `x - 2^32` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
