# M127 · LEB128 encode: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** (or **Wn**) here is function **rn_…** (or
**wn_…**) there. Toggle its step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `while` loops with `invariant` and
`decreases`, `assert`, `spec fn`, `proof fn`, `u32`/`u64`, `Vec::push` and `v@`, spec arithmetic on
`int`, and `assert(F) by (bit_vector);` without `requires` (E029).
**New here:** a "written + rest == whole" invariant over `Seq` concatenation, a `bit_vector`
identity between `&`/`|`/`>>` and `%`/`/`, a proof by induction as a recursive `proof fn`,
unfolding a recursive spec fn one level deeper by mentioning a term, and `by (compute)` on a
closed value.

**Symbols.** Unsigned LEB128 cuts `x` into 7-bit groups (`x % 128`, then `(x / 128) % 128`, …),
least significant group first. Every byte except the last is its group plus `0x80`: bit 7, the
continuation bit, where bit 0 is the least significant bit. The last byte is the top group, below
128. Canonical (shortest form) means no extra high groups of zero: `leb(0) == [0x00]`. `leb(x)` is
that byte sequence and `pow128(k)` is 128^k. The guide works in base 10 instead: `dec(x)` is the
decimal digits of `x`, least significant first, one digit value per byte (`dec(305) == [5, 0, 3]`),
and `pow10(k)` is 10^k. `&`, `|` are bitwise and, or; `x >> 7` drops the low 7 bits. `0x7F` has
ones in bits 0–6, `0x80` only in bit 7.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M127` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied on `r@ == leb(x as nat)` (tree: `r.view() =~= leb(old(x)) ✘`, then `datatype is opaque here`) | after the loop nothing ties `out` to `leb(x)` | the "written + rest == whole" invariant (R1) |
| invariant not satisfied at end of loop body, with decreases not satisfied at end of loop | `&`, `\|`, `>>` mean nothing to the ordinary solver, so it cannot relate the pushed byte and the new `rest` to `leb`'s `%` and `/`, nor see `rest >> 7 < rest` | one `bit_vector` assert of the identity before the push (R2) |
| note: recommendation not met: value may be out of range of the target type (on `((rest & 0x7F) \| 0x80) as u8`) | printed beside the failure above: the cast's value is not known to fit in `u8`. Not an error by itself | the same R2 assert: afterwards both casts are of equal values |
| postcondition not satisfied on `r.len() <= 10` (tree: `spec_vec_len(r) <= 10 ✘`) | nothing bounds the length of `leb(x)` | call your length lemma (W2) |
| precondition not satisfied on `x < pow128(k)` at the lemma call (tree: `x < pow128(10) ✘`) | `pow128(10)` is unfolded one level only, so its value is unknown | `assert(pow128(10) > …) by (compute);` before the call (R5) |
| postcondition not satisfied on the lemma's `leb(x).len() <= k` | the induction hypothesis for `x / 128` is missing | the recursive call (R3) |
| precondition not satisfied on `1 <= k` at the recursive call (tree: `1 <= tmp% ✘`) | `k == 1` is not ruled out: that needs `pow128(1) == 128`, one level deeper than the verifier unfolds | `assert(pow128(0) == 1);` before the call (R4) |
| assertion failed | the asserted fact is not known at that point | the step that would supply it |

In the trees Verus writes `r.len()` as `spec_vec_len(r)`, `r@` as `r.view()`, a parameter `x` as
`old(x)`, and an argument it already computed (`k - 1`) as `tmp%`.

---

## Part 1 · `leb128_encode`

Statement: return a new `Vec<u8>` `r` whose bytes are exactly the canonical unsigned LEB128
encoding of the `u64` `x`, `r@ == leb(x as nat)`, and show that it has at most 10 bytes. The check
values `leb(300) == [0xAC, 0x02]` and `leb(2^64 - 1).len() == 10` are given, already proved
`by (compute)`: 300 = 2·128 + 44, so the bytes are 44 + 128 = 0xAC and 2.

### The loop

**R1 · the invariant `out@ + dec(rest) == dec(x)`** changes the **goal list**: it must hold before
the loop (`out` is empty and `rest == x`) and be kept by one pass, and after the loop it is the only
thing known about `out`. One pass pushes the low digit and divides `rest`. Verus unfolds
`dec(rest)` one level by itself, and its `Seq` laws regroup `(out@.push(d)) + t` as
`out@ + (seq![d] + t)` without help, so no `=~=` step is needed. After the loop `rest < 10`, so
`dec(rest)` is the single byte `rest` and the last push finishes the encoding. Placeholders:
`dec(x)`, the decimal digits of `x`, least significant first; `x`, `rest`: `u32`; `out`: `Vec<u8>`.

| Experiment | Verifier |
|---|---|
| off R1 `out@ + dec(rest as nat) == dec(x as nat),` | ✗ postcondition `r@ == dec(x as nat)` |
| probe `assert(dec(rest as nat) == seq![(rest % 10) as u8] + dec((rest / 10) as nat));` | ✓ known |
| probe `assert(dec(rest as nat) == seq![rest as u8]);` | ✓ known |

### Bit operations against `%` and `/`

**R2 · `assert(A == B && C == D) by (bit_vector);`** changes the **context**: it ties exec bit
operations to the `/` and `%` the spec is written with. The ordinary solver knows nothing about
`&`, `|` or `>>`, so even `v >> 4 == v / 16` is unknown until a `bit_vector` assert proves it. An
identity that holds for every `u32` (or `u64`) and mentions only the variable itself needs **no
`requires`**: nothing has to be restated. Afterwards casting either side `as u8` gives the same
byte, because two casts of equal values are equal. Placeholders: `v: u32`, groups of 4 bits with
continuation bit `0x10`.

| Experiment | Verifier |
|---|---|
| probe `assert(v >> 4 == v / 16);` | ✗ unknown |
| off R2 `assert(((v & 0xF) \| 0x10) == v % 16 + 16 && v >> 4 == v / 16) by (bit_vector);` | ✗ postcondition `r.1 == v / 16` · ✗ postcondition `r.0 == v % 16 + 16` · ✘ `r.0 == old(v) % 16 + 16` · ✘ `r.1 == old(v) / 16` |
| probe `assert((((v & 0xF) \| 0x10) as u8) == ((v % 16 + 16) as u8));` | ✓ known |

In the exercise the same assert also gives `decreases rest` what it needs: `rest >> 7 == rest / 128`
and `rest >= 128` make `rest >> 7 < rest`.

### The length bound

**R3 · a recursive `proof fn`** is a proof by **induction**. The recursive call changes the
**context**: its `ensures` at the smaller argument (the induction hypothesis) becomes known.
`decreases x` makes the verifier check that the argument really shrinks on that branch. Unfolding
`dec(x)` one level says only `dec(x).len() == 1 + dec(x / 10).len()`; the call is what bounds the
second term. Placeholders: `x: nat`, the claim `dec(x).len() <= x + 1`.

| Experiment | Verifier |
|---|---|
| off R3 `r3_len_le(x / 10);` | ✗ postcondition `dec(x).len() <= x + 1` |

**R4 · mentioning `pow10(0)`** changes the **context**. A recursive spec fn unfolds one level at
each call that appears in the function. `pow10(1)` appears in the `requires`, so `10 * pow10(0)` is
known, but `pow10(0)` does not appear and stays an unknown name. `assert(pow10(0) == 1);` makes it
appear, it unfolds to 1, and now `pow10(1) == 10` is known. Placeholders: `x: nat` with
`x < pow10(1)`.

| Experiment | Verifier |
|---|---|
| probe `assert(pow10(1) == 10);` | ✗ unknown |
| off R4 `assert(pow10(0) == 1);` | ✗ postcondition `x < 10` |

**R5 · `assert(F) by (compute);`** changes the **goal**: Verus's interpreter evaluates `F` first,
unfolding `pow10` to any depth and doing the arithmetic, and the solver proves what is left (here
nothing). Without it the solver unfolds `pow10(10)` one level and knows nothing about `pow10(9)`.
It works on closed terms only (no variables). Placeholders: the bound `0xFFFF_FFFF`, the largest
`u32`.

| Experiment | Verifier |
|---|---|
| probe `assert(pow10(10) > 0xFFFF_FFFF);` | ✗ unknown |
| off R5 `assert(pow10(10) > 0xFFFF_FFFF) by (compute);` | ✗ postcondition `pow10(10) > 0xFFFF_FFFF` |

### Worked combinations

**W1 · R3 + R4:** below `10^k` a number has at most `k` decimal digits: `requires 1 <= k,
x < pow10(k)`, `ensures dec(x).len() <= k`, `decreases k`. For `x >= 10`, `x / 10 < pow10(k - 1)`
is linear (division by a literal), and the call on `(x / 10, k - 1)` needs `1 <= k - 1`. That holds
because `x >= 10 == pow10(1)`, which is one level below what the verifier unfolds: mention
`pow10(0)`.

| Experiment | Verifier |
|---|---|
| off W1 `assert(pow10(0) == 1);` | ✗ precondition `1 <= k` · ✘ `1 <= tmp%` |
| off W1 `w1_dec_len(x / 10, (k - 1) as nat);` | ✗ postcondition `dec(x).len() <= k` |

**W2 · R1 + R5 + W1:** the decimal digits of a `u32` with `r.len() <= 10`. The loop gives
`r@ == dec(x)` (R1). A closed fact `by (compute)` (R5) makes the lemma's `x < pow10(10)` hold, and
the lemma call inside `proof { }` adds `dec(x).len() <= 10`.

| Experiment | Verifier |
|---|---|
| off W2 `out@ + dec(rest as nat) == dec(x as nat),` | ✗ postcondition `r@ == dec(x as nat)` · ✗ postcondition `r.len() <= 10` · ✘ `r.view() =~= dec(old(x))` |
| off W2 `assert(pow10(10) > 0xFFFF_FFFF) by (compute);` | ✗ precondition `x < pow10(k)` · ✘ `x < pow10(10)` |
| off W2 `w1_dec_len(x as nat, 10);` | ✗ postcondition `r.len() <= 10` · ✘ `spec_vec_len(r) <= 10` |

The exercise is W2 with 7-bit groups: base 128 instead of 10, bytes written with `&`, `|` and `>>`
(so R2's assert in the loop body), and the bound `pow128(10) > 2^64 - 1`.

## Traps

- **Exec `&`, `|`, `>>` have no arithmetic meaning** outside `bit_vector` (R2). Without the assert
  the invariant is "not satisfied at end of loop body" and `decreases rest` fails too. Writing the
  loop with `% 128 + 128` and `/ 128` instead also verifies, with no assert: the terms are then
  `leb`'s own.
- **The bit-vector solver sees only its own `requires`.** Here the identity holds for every `u64`, so
  it needs none; it does not use the loop condition `rest >= 128`, and does not need it.
- **`r.len() <= 10` does not come for free.** The R1 invariant says nothing about `out.len()`.
  One way is a lemma by induction on `k`, `x < pow128(k) ==> leb(x).len() <= k` (W1), called on
  10. Another is ghost-free: an exec counter `n == out.len()` with the invariants `n <= 9` and
  `rest <= (0xFFFF_FFFF_FFFF_FFFFu64 >> (7 * n))`, kept by one `bit_vector` assert per pass with
  `requires n <= 9, rest >= 128, rest <= (0xFFFF_FFFF_FFFF_FFFFu64 >> (7 * n))`, plus one before
  the loop for `n == 0`. Both verify.
- **`k == 1` in the lemma** needs `pow128(1) == 128`, one unfolding deeper than the verifier goes
  by itself (R4). The error is a precondition failure on the recursive call, `1 <= k`.
- **`pow128(10)` is not evaluated by the solver.** It needs `by (compute)` (R5), and `by (compute)`
  only works on a closed term, not on `pow128(k)`.
- **The lemma's facts are about `nat`.** Call it on `x as nat`, and write `(k - 1) as nat` for the
  smaller argument (`k - 1` is an `int`).
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a loop that writes an encoding front to back | `while rest >= B invariant out@ + enc(rest) == enc(x), decreases rest, { … }` | R1 |
| relate `&`, `\|`, `>>` to `%`, `/` | `assert(((y & 0x7F) \| 0x80) == y % 128 + 128 && y >> 7 == y / 128) by (bit_vector);` (no `requires`) | R2 |
| the low 7 bits with the continuation bit, as a byte | `((y & 0x7F) \| 0x80) as u8` | R2 |
| a fact about every `nat` by induction | a `proof fn` with `decreases n` that calls itself on a smaller argument | R3 |
| unfold a recursive spec fn one level deeper | mention the deeper term: `assert(pow128(0) == 1);` | R4 |
| the value of a closed spec expression | `assert(pow128(10) > 0xFFFF_FFFF_FFFF_FFFF) by (compute);` | R5 |
| "below `B^k` means at most `k` digits" | `requires 1 <= k, x < pow(k) ensures enc(x).len() <= k decreases k` | W1 |
| use a lemma in exec code | `proof { lemma(x as nat, 10); }` | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
