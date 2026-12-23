# H073 · Digit-by-digit square-root unit: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there (R5 and R6
share `r5_r6_tri`). Toggle its step, save, and watch the same errors appear. Generic annotations
are in [`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn`, `while` loops with `invariant` and `decreases`, `spec fn`,
`proof fn` with `requires`/`ensures`, structs, `u16`/`u32`/`u64` and `as` casts.
`assert(F) by (bit_vector) requires A;` with `let` names opaque inside it (E110). M138's proof of a
clocked unit: an invariant of one state, a one-cycle lemma, induction over `run` that carries the
cycle count, shift amounts from a `nat` named as machine integers, and a product multiplied out
with `by (nonlinear_arith)`. H072's exec loop (`fn divide`) that follows `run` register by
register. **New here:** a two-bit field read across two widths in one bit_vector fact, a shift-or
append that is a sum only under a range bound, an invariant that is a square, a register's bound
taken from its square with `nonlinear_arith`, a loop-invariant clause for a register that the
`ensures` never mentions, and a narrowing cast whose bound comes from a lemma about the spec state.

**The model (this topic's convention).** A datapath unit is a frozen spec-level state machine:
`cycle(s)` is one clock cycle, `run(s, k)` is `k` cycles from `s` (the last cycle applied to the
first `k - 1`), and `init(n)` is the state at reset. The unit's state `Sqrt` holds the input `n`
(never changed), the partial root `root: u32`, the partial remainder `rem: u32` and the cycle
count `i: nat`. Read `n` as 16 base-4 digits of two bits each, most significant first; the cycle
that starts with count `i` (the `(i + 1)`-th cycle, `i` from 0 to 15) reads digit
`dg = (n >> (30 - 2 * i)) & 3`. `top(n, i)`, given in the exercise, is the number
formed by the digits read after `i` cycles, the top `2 * i` bits of `n`. One cycle appends the
digit to the remainder, `r1 = (rem << 2) | dg`, which is `4 * rem + dg`, and forms the trial value
`trial = (root << 2) | 1`, which is `4 * root + 1`. Since `(2 * root + 1)^2 = 4 * root^2 + 4 * root + 1`,
the test `r1 >= trial` asks whether the next root bit can be 1. If so the unit stores
`r1 - trial` and shifts a 1 into the root, else it keeps `r1` and shifts a 0 in. After 16 cycles
`root` is the integer square root of `n`: `root^2 <= n < (root + 1)^2`. This is the recurrence of
hardware square-root units. An 8-bit run (4 cycles, `i` from 0 to 3, digit
`(n >> (6 - 2 * i)) & 3`) with `n = 10 01 11 01` (157):

| `i` before the cycle | digit | r1 | trial | r1 >= trial? | rem | root |
|---|---|---|---|---|---|---|
| 0 | 10 (2) | 2 | 1 | yes | 1 | 1 |
| 1 | 01 (1) | 5 | 5 | yes | 0 | 11 (3) |
| 2 | 11 (3) | 3 | 13 | no | 3 | 110 (6) |
| 3 | 01 (1) | 13 | 25 | no | 13 | 1100 (12) |

157 = 12² + 13, and 13 <= 2 · 12, so 157 < 13².

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H073` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the end does not imply that clause | the missing fact: a bit_vector fact (R1, R2), a square multiplied out (R3), a bound from a square (R4), the shift by 32 as a bit_vector fact (Traps) |
| postcondition not satisfied on the one-cycle lemma, one conjunct of the invariant ✘ | that conjunct of the next state does not follow | the fact for that conjunct: the equation needs R1, R2 and R3; the bound needs R4 |
| requires not satisfied | a `requires` of a `by (nonlinear_arith)` or `by (bit_vector)` assert is not known at that point | the fact it needs first: for the bound from a square, the square multiplied out (R3) and the digits' bound (R1) |
| bitvector assertion not satisfied | the bit-vector solver could not prove the fact from the assert's own `requires` | the missing relation: the cast between the shift names (R1), the range bound (R2) |
| possible arithmetic underflow/overflow | an exec `+` or `*` may leave `u32` | the bound from the invariant, by the run lemma called in a `proof { }` block (R6) |
| invariant not satisfied at end of loop body | the clause is not kept by one pass | a clause for every register the cycle reads (R5) |
| note: recommendation not met: value may be out of range of the target type | a narrowing cast (`as u16`) whose value may not fit, printed beside the failure it causes | a bound on the value before the cast (R6) |
| precondition not satisfied | a lemma's `requires` is not known at its call | the fact it needs first: the square multiplied out (W1), or the shift by 0 as a bit_vector fact (Traps) |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the trees Verus writes `e as nat` as `clip(nat, e)`, `e as u32` as `clip(u32, e)`, `old(x)` for
the parameter `x` (a proof fn's parameters never change), `tmp%` for an argument already computed,
and `x << 2u16` as `x << 2`. A `|` inside an expression is the bitwise or of a shift-or; a `|` at
the start of a line only draws the tree.

---

## Part 1 · `isqrt_correct`

Statement: for every `n: u32`, 16 cycles of the frozen square-root unit from `init(n)` leave a root
whose square is at most `n` and the square of one more exceeds `n`.

### A two-bit digit across two widths

**R1 · a bit_vector fact that reads a two-bit field across two widths** changes the **goal**: it is
proved about machine-integer names for the shift amounts, and is then known about the shifts in
the `ensures`. The field is a `u16` shift of `w`; the prefix is a `u32` shift of `w` widened; the
index `j` is a `nat`, which bit_vector rejects. So there are four names, `x: u32` for `w` widened,
`a: u16` for the field and `b c: u32` for the prefix, and their relations go in the assert's
`requires`, both casts (`x == w as u32`, `c == a as u32`) included: bit_vector sees nothing else,
not even a `let` value (E110).
Placeholders: the move log `w: u16`, 8 moves of 2 bits, the first move on top; `moves(w, j)`, the
first `j` moves as one base-4 number, `(w as u32) >> (16 - 2 * j) as u32`; `j: nat` with `j < 8`.

| Experiment | Verifier |
|---|---|
| probe `assert(x >> c == 4 * (x >> b) + ((w >> a) & 3u16) as u32) by (bit_vector) requires x == w as u32, b == c + 2, a <= 14;` | ✗ unknown |
| off R1 `assert(x >> c == 4 * (x >> b) + ((w >> a) & 3u16) as u32) by (bit_vector) requires x == w as u32, b == c + 2, c == a as u32, a <= 14;` | ✗ postcondition `moves(w, j + 1) == 4 * moves(w, j) + ((w >> (14 - 2 * j) as u16) & 3u16)` |

The probe drops `c == a as u32`: the message is "bitvector assertion not satisfied". The `let`
values are the same number, but bit_vector does not see them, and without the relation the field
and the prefix are read at unrelated places.

### A shift-or append

**R2 · a shift-or that appends a two-bit field is a sum only under a range bound.**
`(p << 2u16) | m` is `4 * p + m` while no bit of `p` falls off the top (`p < 0x4000` for a `u16`)
and `m <= 3`. The bit_vector fact changes the **goal**; the bound and the definition of `m` go in
its `requires`, since bit_vector sees nothing else. The same fact says the field `y & 3u16` is at
most 3, which only bit_vector knows. Placeholders: a recorder register `p: u16` with `p < 0x4000`,
a word `y: u16` and its low field `m = y & 3u16`.

| Experiment | Verifier |
|---|---|
| probe `assert((p << 2u16) \| m == 4 * p + m);` | ✗ unknown |
| probe `assert((p << 2u16) \| m == 4 * p + m && m <= 3) by (bit_vector) requires m == y & 3u16;` | ✗ unknown |
| off R2 `assert((p << 2u16) \| m == 4 * p + m && m <= 3) by (bit_vector) requires p < 0x4000, m == y & 3u16;` | ✗ postcondition `y & 3u16 <= 3` · ✗ postcondition `(p << 2u16) \| (y & 3u16) == 4 * p + (y & 3u16)` · ✘ `old(y) & 3 <= 3` |

Without the bound the fact is false at 16 bits (take `p = 0x4000`: the shift loses its only bit),
and bit_vector says "bitvector assertion not satisfied". Without bit_vector at all, `<<`, `|` and
`&` have no arithmetic meaning.

### A square multiplied out

**R3 · `assert(F) by (nonlinear_arith);`** changes the **goal**: `F` is proved by a solver that
multiplies out products. The ordinary arithmetic does not multiply out a product of two unknowns,
not even a square. This identity holds for all `w`, so it needs no `requires`. Placeholders: a
board of `w x w` tiles, `w: nat`, that grows a border one tile wide.

| Experiment | Verifier |
|---|---|
| probe `assert((w + 2) * (w + 2) == w * w + 4 * w + 4);` | ✗ unknown |
| off R3 `assert((w + 2) * (w + 2) == w * w + 4 * w + 4) by (nonlinear_arith);` | ✗ postcondition `(w + 2) * (w + 2) == w * w + 4 * w + 4` |

### A bound from a square

**R4 · `assert(v < B) by (nonlinear_arith) requires v * v <= K;`** changes the **goal**. If `v` were
at least `B`, its square would be at least `B * B`, and only nonlinear_arith knows that. It sees
only its own `requires` (and the type ranges of machine-typed variables), not the function's
`requires`, so the square's bound goes there. Placeholders: `side tiles: nat` with
`side * side == tiles` and `tiles <= 0xFFFF`.

| Experiment | Verifier |
|---|---|
| probe `assert(side < 0x100);` | ✗ unknown |
| probe `assert(side < 0x100) by (nonlinear_arith);` | ✗ unknown |
| off R4 `assert(side < 0x100) by (nonlinear_arith) requires side * side <= 0xFFFF;` | ✗ postcondition `side < 0x100` |

The second probe fails although the function's `requires` say `tiles <= 0xFFFF`: nonlinear_arith
does not see them.

### Worked combinations

**W1 · R3 + R4:** a board that grows a border stays small. The bound on the new side `w + 2` comes
from its square, so first multiply that square out into the old side's terms (`r3_border`), which
the `requires` bounds; then take the bound from the square (`r4_side` at the new side). This is
the order in the exercise's one-cycle lemma: the new register's square first, its bound after.

| Experiment | Verifier |
|---|---|
| off W1 `r3_border(w);` | ✗ precondition `tiles <= 0xFFFF` · ✘ `tmp% <= 65535` |
| off W1 `r4_side(w + 2, (w + 2) * (w + 2));` | ✗ postcondition `w + 2 < 0x100` |

**W2 · R1 + R2:** a recorder register `p` that holds the first `j` moves takes in the next one with
a shift-or, and then holds the first `j + 1`. R2 turns the shift-or into `4 * p` plus the field,
and R1 says the first `j + 1` moves are 4 times the first `j` plus the same field.

| Experiment | Verifier |
|---|---|
| off W2 `r1_next_move(w, j);` | ✗ postcondition `((p << 2u16) \| ((w >> (14 - 2 * j) as u16) & 3u16)) as u32 == moves(w, j + 1)` |
| off W2 `r2_append(p, w >> (14 - 2 * j) as u16);` | ✗ postcondition `((p << 2u16) \| ((w >> (14 - 2 * j) as u16) & 3u16)) as u32 == moves(w, j + 1)` |

The exercise uses all of these: R1 in the digit lemma, R2, R3 and R4 (in W1's order) in the
one-cycle lemma, and R3 again at the end.

## Part 2 · `isqrt`

Statement: the exec fn returns, as a `u16`, the root register of the frozen unit after 16 cycles.

### Registers that refine a spec state

**R5 · exec registers that refine a spec state, one invariant clause per register**, such as
`c == trun(tinit(), t as nat).c`, change the **goal list**. The exec loop keeps the registers in
separate machine integers, while the spec state's cycle count is a `nat`. Each clause says one
register equals that field of the spec state after `t` cycles (`t as nat`). A clause is needed for
every register that the cycle reads, not only the one returned: here `s`'s next value reads `c`.
Placeholders: the guide's triangle counter `Tri { c: u32, s: u32, t: nat }`, where one cycle adds
1 to `c` and `c + 1` to `s`, so after `t` cycles `s == 1 + 2 + … + t`; `trun(x, k)` is `k` cycles,
`tinit()` the reset state, `k: u32` with `k <= 200`.

| Experiment | Verifier |
|---|---|
| off R5 `c == trun(tinit(), t as nat).c,` | ✗ overflow `s = s + c + 1;` · ✗ overflow `s = s + c + 1;` · ✘ `s + c < 4294967296` |
| off R5 `s == trun(tinit(), t as nat).s,` | ✗ overflow `s = s + c + 1;` · ✗ overflow `s = s + c + 1;` · ✗ postcondition `r as u32 == trun(tinit(), k as nat).s` · ✘ `s + c < 4294967296` |

Without `c`'s clause nothing is known about `c` inside the loop, so the first thing to fail is the
addition `s + c`. Where no exec arithmetic depends on the missing register's bound, the same
mistake shows up instead as "invariant not satisfied at end of loop body" on the clause of the
register that reads it.

### Bounds and the result's cast

**R6 · a lemma called in a `proof { }` block** changes the **context**. The invariant only says
the registers equal some spec state; the bounds that the exec arithmetic needs come from a lemma
about that state. In the loop, `tri_run(t as nat)` gives `c == t` and `s <= 200 * t`, so
`s + c + 1` fits. After the loop, `tri_run(k as nat)` gives `s <= 40000`, so the narrowing cast
`s as u16` keeps its value. Without it the cast's value is unknown and the `ensures` fails, with
the note "recommendation not met: value may be out of range of the target type". Placeholders: as
R5.

| Experiment | Verifier |
|---|---|
| off R6 `tri_run(t as nat);` | ✗ overflow `s = s + c + 1;` · ✗ overflow `s = s + c + 1;` · ✘ `clip(u32, s + c) + 1 < 4294967296` |
| probe `assert(s < 0x10000);` | ✗ unknown |
| off R6 `tri_run(k as nat);` | ✗ postcondition `r as u32 == trun(tinit(), k as nat).s` |

The probe sits after the loop, before the call: there the invariant gives `s` as a field of the
spec state, and nothing bounds it yet.

## Traps

- **The square is not enough without a bound on the root.** cycle's `(rem << 2u32) | dg` and
  `(root << 2u32) | 1u32` are sums only while no bit falls off (R2), and `(2 * root + 1) as u32`
  is exact only while it fits. Put a bound on the root in the invariant; the bound on `rem` follows
  from `rem <= 2 * root`.
- **The bound comes from the square** (R4, W1). The new root's square is at most the digits read
  so far, which fit in a `u32`. nonlinear_arith turns that into a bound on the root, but only after
  the square is multiplied out (R3) and the digits' bound is known (R1).
- **Two widths in one bit_vector fact** (R1). The digit is a `u32` shift of `n`; `top` is a `u64`
  shift of `n as u64`, so that `i = 0` (a shift by 32) is legal. Relate the shift names across the
  widths in `requires` (`c == a as u64`): `let` values are invisible to bit_vector.
- **A shift has no arithmetic meaning outside bit_vector,** not even a shift by 0 or by 32. The ends
  of the induction need `(x >> 32u64) == 0` and `(x >> 0u64) == x` as bit_vector facts.
- **`>>` binds more loosely than `+` and `-`.** In `(n as u64) >> (32 - 2 * i) as u64 + x` the shift
  amount includes `+ x`. Put the whole shift in parentheses.
- **Carry `n` and the cycle count** through the induction (`run(init(n), k).n == n`,
  `.i == k`), as in M138: the one-cycle lemma's `s.i < 16` and the final shift by 0 need them.
- **One clause per register the cycle reads** (R5). `isqrt` returns only the root, but each cycle
  reads `rem`, so the loop invariant needs a clause for `rem` too.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a field and a prefix read at shifts from a `nat`, in two widths | `let x = w as u32; let a = (14 - 2 * j) as u16; let b = (16 - 2 * j) as u32; let c = (14 - 2 * j) as u32;` then `assert(F) by (bit_vector) requires x == w as u32, b == c + 2, c == a as u32, a <= 14;` | R1 |
| a shift-or append as a sum | `assert((p << 2u16) \| m == 4 * p + m && m <= 3) by (bit_vector) requires p < 0x4000, m == y & 3u16;` | R2 |
| a square multiplied out | `assert((w + 2) * (w + 2) == w * w + 4 * w + 4) by (nonlinear_arith);` | R3 |
| a bound from a square | `assert(side < 0x100) by (nonlinear_arith) requires side * side <= 0xFFFF;` | R4 |
| the new register's bound | its square multiplied out first, then the bound from the square | W1 |
| exec registers equal to a spec state | `invariant c == trun(tinit(), t as nat).c, s == trun(tinit(), t as nat).s,` (one per register read) | R5 |
| bounds for exec arithmetic and a narrowing cast | `proof { tri_run(t as nat); }` in the loop, and once more after it | R6 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
