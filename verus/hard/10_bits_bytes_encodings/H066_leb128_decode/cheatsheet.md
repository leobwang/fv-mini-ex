# H066 · LEB128 decode, canonical: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** (or **Wn**) here is function **rn_…** (or
**wn_…**) there. Toggle its step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `loop`/`while` with invariants and
`decreases`, `assert`, `spec fn`, `proof fn`, `u8`/`u32`/`u64`, spec arithmetic on `int`,
`assert(F) by (bit_vector) requires …;` (M121), `assert(F) by (compute);` and induction with a
recursive proof fn (M127). **New here:** "or is add" for disjoint bits, an invariant that ties a
spec power to an exec shift, induction that peels the first element of a `Seq` past a `push`,
`by (nonlinear_arith)` with `requires`, unfolding one more level at the empty sequence,
`assert forall … implies … by { lemma(x); }`, and a loop invariant over every candidate answer.

**Symbols.** `leb(x)` is canonical unsigned LEB128 (frozen, as in M127): the 7-bit groups of `x`,
least significant first; every byte but the last is its group plus `0x80` (bit 7, the
continuation bit; bit 0 is the least significant), and the last byte is the top group, `< 128`.
`t.is_prefix_of(s)` is vstd's: `t.len() <= s.len()` and `s` begins with `t`. `pow128(k)` is
`128^k`, and `val(t)` (a helper, not frozen) is the number whose 7-bit groups, least significant
first, are the bytes of `t` taken `% 128`. In the guide, `hex(x)` is the hex digits of `x` (least
significant first), `hval(t)` reads them back, `pow16(k)` is `16^k`, and `unary(k)` is `k` bytes 1
then a 0; the guide lemma `hex_digits_small(x)` says every digit of `hex(x)` is `< 16`. `&`, `|`,
`<<` are bitwise and, or, shift left.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H066` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| bitvector assertion not satisfied | the bit-vector solver could not prove the formula from the assert's own `requires`: a `let`, a bound, or the "no bits lost" condition is missing | add the missing `requires` line (R1) |
| requires not satisfied (on a `requires` line of a `bit_vector` or `nonlinear_arith` assert) | that hypothesis is not known where the assert stands | an invariant that carries it (in the exercise: `acc < 1u64 << shift`, `i <= 9`) |
| possible bit shift underflow/overflow | an exec `x << k` whose amount is not known to be below the width | keep `i <= 9` and `shift == 7 * i` in the invariant |
| invariant not satisfied before loop | the invariant is false, or not known, at the start (`1 << 0 == 1` is not known without bit_vector) | a `bit_vector` fact before the loop (R2) |
| invariant not satisfied at end of loop body | one pass does not give the invariant again | the per-pass `bit_vector` fact (R2), the push lemma (W2), or the candidates proof (R7) |
| assertion failed, pointing at `assert forall … implies … by {` | for an arbitrary `x`, the block did not prove the right side | the lemma call at `x` (R6), or a mention of the index term (R7) |
| postcondition not satisfied on a `forall` over candidates | some exit does not know what every candidate is | the candidates invariant (R7) and an `assert forall` at that exit (R6) |
| postcondition not satisfied, ✘ `leb(x) =~= old(s).view().subrange(0, leb(x).len())` | the Some exit does not know that leb of the value is the bytes read | the soundness lemma (`lemma_leb_val`) |
| precondition not satisfied on a lemma call | the caller does not know the lemma's `requires` (`x < 2 * pow128(9)` needs pow128(9) by compute) | the missing fact (R8) |
| note: automatically chose triggers … low confidence | information about a `forall`, not an error | nothing |

In the trees Verus writes `x as nat` and `e as usize` as `clip(nat, x)` and `clip(usize, e)`, the
slice `s` as `old(s).view()`, and `v[k]` as `v.index(k)`.

---

## Part 1 · `leb128_decode`

Statement: from an arbitrary byte slice `s`, return `Some((x, n))` only when `s` begins with
`leb(x)` and `n` is its length (sound), and return exactly that whenever `s` begins with `leb(x)`
for some `u64` `x` (complete). Since no two encodings are prefixes of one another, there is at most
one such `x`, and `None` means there is none: truncated input, a trailing zero group, an 11th byte,
or a value of 2^64 or more.

### Bits to numbers

**R1 · `assert(F) by (bit_vector) requires …;` for "or is add"** changes the **context**:
afterwards `a | (d << k)` is known as the number `a + d * 2^k`. The ordinary solver knows nothing
about `|` or `<<`; the bit-vector solver sees only the `requires`, and this fact needs three: `a`'s
bits lie below bit `k` (`a < 1 << k`), `d` fits its group (`d < 16`), and `d << k` loses no bits
at the top (`k <= 28`). In spec code `+` and `*` are `int`, so `a + d * (1u32 << k)` cannot
overflow; `<<` and `|` stay `u32`. Placeholders: `a d k: u32`.

| Experiment | Verifier |
|---|---|
| probe `assert((a \| (d << k)) == a + d * (1u32 << k));` | ✗ unknown |
| off R1 `a < 1u32 << k,` | ✗ assertion `assert((a \| (d << k)) == a + d * (1u32 << k)) by (bit_vector)` |
| off R1 `d < 16,` | ✗ assertion `assert((a \| (d << k)) == a + d * (1u32 << k)) by (bit_vector)` |
| off R1 `k <= 28,` | ✗ assertion `assert((a \| (d << k)) == a + d * (1u32 << k)) by (bit_vector)` |

In the exercise the third condition is a disjunction, `shift <= 56 || b <= 1`: a full 7-bit group
fits below bit 64 only up to shift 56, and at shift 63 (the 10th byte) only a group of 0 or 1 fits.
The same assert also gives `d == b % 128` and `(b & 0x80 == 0) == (b < 128)` about the byte.

**R2 · an invariant `pow16(i) == 1u32 << k`** ties a spec power to the exec shift and changes the
**goal list**: it must hold before the loop and after each pass. Neither is known by itself, since
`<<` means nothing to the ordinary solver. A `bit_vector` fact before the loop gives `1 << 0 == 1`,
and one in the body gives `1 << (k + 4) == (1 << k) * 16`; `pow16` unfolds one level by itself.
Placeholders: `n: u32 <= 7`, `i`, `k == 4 * i`.

| Experiment | Verifier |
|---|---|
| off R2 `assert(1u32 << 0u32 == 1) by (bit_vector);` | ✗ invariant on entry `pow16(i as nat) == 1u32 << k,` |
| off R2 `assert(1u32 << (k + 4) == (1u32 << k) * 16) by (bit_vector) requires k <= 24;` | ✗ invariant maintained `pow16(i as nat) == 1u32 << k,` |

### Sequences that peel off the first element

**R3 · induction past a `push`** changes the **context**. A spec fn that peels the first element
(`hval`, the exercise's `val`) unfolds `t.push(b)` through `t.push(b).drop_first()`, while the
induction hypothesis speaks of `t.drop_first().push(b)`. They are the same sequence, but the
verifier does not see it: `=~=` compares them element by element, and then the recursive call
applies. Placeholders: `t: Seq<u8>`, `b: u8`, the claim `hval(t) <= hval(t.push(b))`.

| Experiment | Verifier |
|---|---|
| off R3 `assert(t.push(b).drop_first() =~= t.drop_first().push(b));` | ✗ postcondition `hval(t) <= hval(t.push(b)),` |
| off R3 `r3_push_grows(t.drop_first(), b);` | ✗ postcondition `hval(t) <= hval(t.push(b)),` |

**R4 · `assert(F) by (nonlinear_arith) requires A;`** changes the **goal**: `F` is proved with
products of variables, which the ordinary solver does not regroup (`16 * (y * P)` against
`y * (16 * P)`). nonlinear_arith knows spec fn definitions but not the facts around it, and
`pow16(n)` unfolds only under `n >= 1`, so the unfolding goes in its `requires`. Placeholders:
`y n: nat` with `n >= 1`.

| Experiment | Verifier |
|---|---|
| probe `assert(16 * (y * pow16((n - 1) as nat)) == y * pow16(n));` | ✗ unknown |
| probe `assert(16 * (y * pow16((n - 1) as nat)) == y * pow16(n)) by (nonlinear_arith);` | ✗ unknown |
| off R4 `assert(16 * (y * pow16((n - 1) as nat)) == y * pow16(n)) by (nonlinear_arith) requires pow16(n) == 16 * pow16((n - 1) as nat);` | ✗ postcondition `16 * (y * pow16((n - 1) as nat)) == y * pow16(n),` |

At a literal argument nothing needs restating: `X * pow16(0) == X` verifies `by (nonlinear_arith)`
alone (W1's base case), and so does the exercise's `X * pow128(0)`.

**R5 · two mentions at the empty sequence** change the **context**. Unfolding `hval(seq![b])`
gives `b % 16 + 16 * hval(seq![b].drop_first())`, and that second call stays folded. Say that the
tail is empty (`=~=`), and name `hval` of the empty sequence so it unfolds to 0. Placeholders:
`b: u8 < 16`.

| Experiment | Verifier |
|---|---|
| off R5 `assert(seq![b].drop_first() =~= Seq::<u8>::empty());` | ✗ postcondition `hval(seq![b]) == b,` |
| off R5 `assert(hval(Seq::<u8>::empty()) == 0);` | ✗ postcondition `hval(seq![b]) == b,` |

The exercise's `lemma_val_leb` and `lemma_leb_val` need exactly these two lines in their base
cases, with `val` and `leb(x)` or `t` for `seq![b]`.

### Exits that speak about every candidate

**R6 · `assert forall|x: T| P(x) implies Q(x) by { lemma(x); }`** changes the **context**: it
proves `Q(x)` for an arbitrary `x`, the block may call a lemma at that `x`, and afterwards
`forall x. P(x) ==> Q(x)` is known. With `Q(x) == false` it says no `x` satisfies `P`. A lemma
cannot be called "for every `x`" any other way. Placeholders: `s == [3, 16]`, which is `hex` of no
number because 16 is not a digit.

| Experiment | Verifier |
|---|---|
| off R6 `hex_digits_small(x);` | ✗ assertion `assert forall\|x: nat\| #[trigger] hex(x) == s implies false by {` |

**R7 · a loop invariant over every candidate answer**, `forall|k| unary(k).is_prefix_of(s) ==>
i <= k`, changes the **goal list**: it must hold at the start and after each pass. It says the
answer, if there is one, is still ahead. Every exit then uses it: when the input runs out, no
candidate is left with no extra proof; at a wrong byte, or on the way round, an `assert forall`
(R6) says what each candidate's byte `i` must be. The prefix fact reaches that byte only when it is
named: `assert(unary(k)[i as int] == …)`. Placeholders: `s: &[u8]`, the unary code `unary(k)`.

| Experiment | Verifier |
|---|---|
| off R7 `forall\|k: nat\| #[trigger] unary(k).is_prefix_of(s@) ==> i <= k,` | ✗ assertion `assert(unary(k)[i as int] == 0);` · ✗ assertion `implies k == i by {` · ✗ postcondition `forall\|k: nat\| #[trigger] unary(k).is_prefix_of(s@) ==> r == Some(k as usize),` |
| off R7 `assert(unary(k)[i as int] == 0);` | ✗ assertion `implies k == i by {` |
| off R7 `assert(unary(k)[i as int] == s@[i as int]);` | ✗ assertion `implies false by {` |
| off R7 `assert(unary(k)[i as int] == 1);` | ✗ assertion `implies i + 1 <= k by {` |

In the exercise the candidates are `x: u64` with `leb(x as nat).is_prefix_of(s@)` and the invariant
is `i < leb(x as nat).len()`. There, naming the byte (`leb(x as nat)[i as int] == b`) is optional:
with `lemma_leb_shape(x)` called in the block, every exit verifies without it. It still keeps the
exits independent: without it, deleting one exit's lemma call also fails another exit.

**R8 · `assert(F) by (compute);`** changes the **goal**: the interpreter evaluates the closed term
to any depth. The exercise needs `pow128(9) == 0x8000_0000_0000_0000` (2^63) before
`lemma_leb_top(x, 9)`, whose `requires x < 2 * pow128(9)` then holds for every `u64`.

| Experiment | Verifier |
|---|---|
| probe `assert(pow16(7) == 0x1000_0000);` | ✗ unknown |
| off R8 `assert(pow16(7) == 0x1000_0000) by (compute);` | ✗ postcondition `pow16(7) == 0x1000_0000,` |

### Worked combinations

**W1 · R3 + R4 + R5:** appending digit `b` at position `t.len()` adds `b * 16^(t.len())`. The
exercise's `lemma_val_push` is the same proof in base 128.

| Experiment | Verifier |
|---|---|
| off W1 `assert(t.push(b).drop_first() =~= t);` | ✗ postcondition `hval(t.push(b)) == hval(t) + (b % 16) as nat * pow16(t.len()),` |
| off W1 `assert((b % 16) as nat * pow16(0) == (b % 16) as nat) by (nonlinear_arith);` | ✗ postcondition `hval(t.push(b)) == hval(t) + (b % 16) as nat * pow16(t.len()),` |
| off W1 `assert(t.push(b).drop_first() =~= t.drop_first().push(b));` | ✗ postcondition `hval(t.push(b)) == hval(t) + (b % 16) as nat * pow16(t.len()),` |
| off W1 `w1_hval_push(t.drop_first(), b);` | ✗ postcondition `hval(t.push(b)) == hval(t) + (b % 16) as nat * pow16(t.len()),` |
| off W1 `assert(16 * ((b % 16) as nat * pow16((n - 1) as nat)) == (b % 16) as nat * pow16(n)) by (nonlinear_arith) requires pow16(n) == 16 * pow16((n - 1) as nat);` | ✗ postcondition `hval(t.push(b)) == hval(t) + (b % 16) as nat * pow16(t.len()),` |

**W2 · R1 + R2 + W1:** read up to 7 hex digits into a `u32` as a parser does, `acc | (d << k)`.
Invariants: the place value (R2), `acc < 1u32 << k` for R1's first `requires`, and the ghost value
`acc == hval(s[0..i])`. One `bit_vector` assert per pass; W1 and a `=~=` carry the ghost value.

| Experiment | Verifier |
|---|---|
| off W2 `acc == hval(s@.subrange(0, i as int)),` | ✗ postcondition `r == hval(s@),` |
| off W2 `k <= 24,` | ✗ assertion `assert(d == b % 16` |
| off W2 `w1_hval_push(s@.subrange(0, i as int), b);` | ✗ invariant maintained `acc == hval(s@.subrange(0, i as int)),` |
| off W2 `assert(s@.subrange(0, i as int).push(b) =~= s@.subrange(0, i + 1));` | ✗ invariant maintained `acc == hval(s@.subrange(0, i as int)),` |
| off W2 `assert(s@.subrange(0, s.len() as int) =~= s@);` | ✗ postcondition `r == hval(s@),` |

Taking out `acc < 1u32 << k` instead gives "requires not satisfied" on the `bit_vector` assert's
`acc < 1u32 << k` line. The exercise is W2 with 7-bit groups and a `u64` (its loop also keeps the
bytes read `>= 128`), plus R7's candidates invariant and an `assert forall` (R6) at every exit.

## Traps

- **Soundness alone is not enough, and neither is completeness.** `None` everywhere is sound;
  the completeness clause rules it out. Completeness alone allows a wrong `Some` on input that
  encodes nothing; soundness rules that out.
- **The bit-vector solver sees only its own `requires`** (R1). Restate `d`'s `let`, the bound
  `acc < 1u64 << shift`, and the "no bits lost" condition `shift <= 56 || b <= 1`, even though the
  invariant and the `i == 9 && b > 1` exit already say so.
- **`1u64 << shift` is not `pow128(i)` to the ordinary solver.** Keep the link as an invariant and
  step it with a `bit_vector` fact (R2), starting from `1u64 << 0u64 == 1`.
- **The 10th byte.** 2^64 - 1 needs 10 bytes, and the 10th holds only bit 63, so it must be 0 or
  1 (and 0 is a trailing zero group). `i == 9 && b > 1` rejects both an 11th byte and an overflow.
- **Canonical means shortest.** `[0x80, 0x00]` decodes to 0 in Go's `binary.Uvarint`, but `leb(0)`
  is `[0x00]`, so here it gives `None`. Only a single byte may be 0.
- **A lemma about every candidate needs `assert forall … by { lemma(x); }`** (R6). Calling it once
  outside proves nothing about the other candidates.
- **Name the byte you reason about.** The prefix fact `unary(k).is_prefix_of(s@)` gives
  `unary(k)[i] == s[i]` only where the term `unary(k)[i as int]` appears (R7). In the exercise the
  line `assert(leb(x as nat)[i as int] == b);` is optional: the finished proof verifies without
  it. Without it the exits lean on each other: deleting `lemma_leb_top` also fails the Some exit's
  `assert forall`, and deleting `lemma_leb_val` also fails those of the trailing-zero and Some
  exits.
- **`val` peels off the first byte, the loop adds bytes at the end.** The push lemma (W1) and a
  `=~=` between `(first i bytes).push(b)` and the first `i + 1` bytes bridge the two (R3).
- **nonlinear_arith does not see the context** (R4): `pow128(n) == 128 * pow128(n - 1)` holds only
  under `n >= 1`, so restate it in its `requires`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| `a \| (d << k)` as a number | `assert((a \| (d << k)) == a + d * (1u32 << k)) by (bit_vector) requires a < 1u32 << k, d < 16, k <= 28;` | R1 |
| a byte's group and its continuation bit | `d == b % 128 && ((b & 0x80 == 0) == (b < 128))` in the same assert, with `d == (b & 0x7F) as u64` in its `requires` | R1 |
| a spec power equal to an exec shift | `invariant pow16(i as nat) == 1u32 << k`, `assert(1u32 << 0u32 == 1) by (bit_vector);` before, `1u32 << (k + 4) == (1u32 << k) * 16` per pass | R2 |
| induction past `t.push(b)` (first-element recursion) | `assert(t.push(b).drop_first() =~= t.drop_first().push(b)); lemma(t.drop_first(), b);` | R3 |
| regroup a product with a spec fn | `assert(F) by (nonlinear_arith) requires pow16(n) == 16 * pow16((n - 1) as nat);` | R4 |
| unfold at the empty sequence | `assert(t.drop_first() =~= Seq::<u8>::empty()); assert(f(Seq::<u8>::empty()) == 0);` | R5 |
| "no `x` satisfies `P`" with a lemma per `x` | `assert forall\|x: T\| #[trigger] P(x) implies false by { lemma(x); }` | R6 |
| completeness of a decoder | `invariant forall\|x\| #[trigger] code(x).is_prefix_of(s@) ==> i < code(x).len()` | R7 |
| the prefix fact at byte `i` | `assert(code(x)[i as int] == b);` inside the `assert forall` (needed in R7; optional in the exercise) | R7 |
| a closed constant such as 128^9 | `assert(pow128(9) == 0x8000_0000_0000_0000) by (compute);` | R8 |
| a ghost value for an accumulator | `invariant acc == val(s@.subrange(0, i as int))`, then the push lemma and a `=~=` per pass | W1, W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
