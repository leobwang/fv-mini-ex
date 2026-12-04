# Verus 10 · Bits, bytes, encodings

Catalog section for `verus/medium|hard/10_bits_bytes_encodings/` (warm-ups in `verus/easy/`). Part of `plan/BUILD_SPEC.md`; index and change log in [`../verus.md`](../verus.md). Source: catalog run, reviewed.

## Topic conventions

**Topic conventions (verus 10, fixed by the pilot E107, E108, E109, M121)**

- **Frozen bit spec, copied verbatim:** `spec fn bit(x: u64, i: u64) -> bool { (x >> i) & 1 == 1 }`. It is a plain `spec fn` (not `pub open`), bit 0 is the LSB, and the index is always `u64`, even when the result is `u32` (write `bit(pending, r as u64)`). Every GOAL restates the numbering in one line. A single-function problem puts `bit` in the same `// BEGIN SPEC` block as its fn, after the SKELETON (E107, E108). A problem with several functions gives `bit` its own BEGIN/END SPEC block before the first SKELETON (M121).
- **Frozen codec specs, copied verbatim from E109:** `is_scalar(c: u32)` and `utf8(c: u32) -> Seq<u8>`, an `if / else if` chain of `seq![…]` arms written with `/`, `%` and `+`, with `as u8` on each element. Every standard comes with a learner-visible `proof fn <name>_check_value() ensures <spec>(input) == seq![…]`, proved `by (compute)`, inside BEGIN SPEC. The GOAL quotes the value.
- **Models:** there is no channel, crash or leakage model. Decoders take arbitrary bytes and have no `requires` on their content. They state soundness plus completeness, or an exact None characterization (catalog Modeling rules). Integers only. Every exec shift amount must be provably below the width, and the spec excludes `w == 64` so that `1u64 << w` stays a valid shift.
- **Layout:** header `// ID | Title | time | constructs`, then GOAL, then GUIDE ("Entries R1–Rn [and worked combination W1]"). Only `use vstd::prelude::*;` so far. Then `verus! { … } // verus!`, with one `/* SKELETON · <fn> */` above each function's spec. HINTS H1–H3 come after the macro, and H3 is the full answer. The solution differs from the problem only in the bodies, plus `// WHY:` comments. Function names come from the domain (`set_bit`, `next_irq`, `utf8_encode`, `insert_field`, `extract_field`). The folder slug keeps the catalog name. The header time must equal the catalog Time column: E108's header says 2-3 min but the catalog says 1-2, so one of them needs fixing.
- **Bit-vector assert style:** one `assert(<all postconditions joined with &&, forall inside>) by (bit_vector)` per function or branch. Put `requires` on separate lines, one hypothesis per line, each with a trailing comma, and the `;` on its own line, so every line can be toggled with `// ◀ Rk`.
- **SKELETON phrasing:** numbered steps with the entry tags right-aligned. For the bit-vector step, give a small table of its requires (hypothesis | why | entry), and give the exact count. When the mask is inline inside r's definition, say "no separate m" (the M121 learner tripped on "four items vs three requires"). End with "Checkpoints." and the exact Verus strings: "postcondition not satisfied", "bitvector assertion not satisfied", "possible arithmetic underflow/overflow", "possible bit shift underflow/overflow".
- **Guide placeholders:** guides work on `u32` words with `pub open spec fn bit32(x: u32, i: u32) -> bool` (same body) and bound 32. Do not use E107's `on`. They use a different operation than the exercise: clear or toggle instead of set, `|` or `^` instead of `&`, placing a value into a zero word instead of insert. Codec guides use a sibling standard, e.g. UTF-16 (RFC 2781) for UTF-8. Header: "Part W: entries combined, on objects that are not the exercise's (…)".
- **Measured facts. Restate everything a bit-vector assert needs:**
  - The bit-vector solver sees only its own `requires`: not the fn `requires`, not `let`s, not the branch condition. Restate every `let` and every bound it needs.
  - It unfolds non-recursive spec fn bodies (`bit`, `bit32`) by itself. Nothing needs unfolding by hand. The catalog's E107 note says otherwise and is wrong.
  - In the bit-vector solver a shift by ≥ the width is 0. So a missing `k < 64` hypothesis gives "bitvector assertion not satisfied", not an overflow error.
- **Measured facts. Exec shifts and the mask's `- 1`:**
  - An exec shift checks only its amount; the shifted value has no overflow goal.
  - `off < 64` follows from `off + w <= 64` and `1 <= w` without any help.
  - `(1u64 << w) - 1` is flagged as an underflow until `assert(1u64 << w >= 1) by (bit_vector) requires w < 64;` comes before it. A `requires v < (1u64 << w)` already supplies this fact.
- **Measured facts. Types in spec code** (state this once in every SKELETON that restates a mask):
  - `-`, `+` and `*` become `int`, while `<<`, `>>`, `&`, `|` and `!` stay `uN`. So only the `- 1` is rewritten: `m == sub(1u64 << w, 1) << off`.
  - `((1u64 << w) - 1) << off` in spec code fails with "no method named `spec_shl` … int".
  - `j - off` used as an index must be `(j - off) as u64` (otherwise "mismatched types"). A raw `>> (j - off)` gives "bit-shift with possibly negative shift".
- **Measured facts. Library specs, triggers, casts:**
  - `w.trailing_zeros()` carries an automatic vstd spec, but it speaks only about `w`. One forall bit-vector assert carries the facts back to the source words.
  - That assert's `#[trigger]` must sit on a term the goal mentions, e.g. `bit(pending, j)`. With the trigger on `bit(m, j)` the assert still verifies but never fires. A trigger on a comparison is rejected before verification.
  - Narrowing casts: two casts of equal values are equal, with no bound needed.
  - A transliteration of a `/`/`%` spec verifies with no proof at all. That is why a fixed layout alone is easy-tier.
  - Code with shifts and masks needs one bit-vector assert per multi-byte branch, with the branch's bound in its `requires`: `P | y == P + y` only when the bits are disjoint.
- **Pilot calibration:** the M121 learner took about 10-15 min and 12 verifier runs, used no hints, and every checkpoint gave the stated result. Keep mediums at "one bit-vector assert per function, or a loop or variable width on top".
- **Tooling trap:** `tools/check-file` accepts only `problem.*`, `solution.*`, `guide.*` and `cheatsheet.md` inside a real `<ID>_<slug>` folder. A scratch copy (`scratch_a.rs`) is refused with "not a problem file". Guides and SKELETONs must not suggest scratch copies; experiments edit `problem.rs` or `guide.rs` in place and revert with `git restore`.


**Scope:** Verus topic 10 covers fixed-width bit manipulation and byte-level codecs: bit specs and masks, register bit fields, word-indexed bitmaps, endianness (little-endian n-byte codec, big-endian network record), struct and array marshalling, variable-length encodings (LEB128, UTF-8, Base64, RLE, an LSB-first bit stream) and checksums (CRC-32, Adler-32), each checked against a frozen arithmetic spec, with decoders proved sound and complete. Boundaries with other topics: wrapping/checked arithmetic and Montgomery/Barrett go to 02; IPv4 ones'-complement checksums and TLV parsing go to 14; SECDED/ECC goes to 17; fixed-point, quantization and BPE go to 16; page-table bit fields go to 12.

**Libraries and features:** vstd prelude (Seq, Vec views, slices `&[u8]`, Seq::new, seq![]), `by (bit_vector)` with `requires`, `by (compute)`, `by (nonlinear_arith)`, the vstd spec of `u64::trailing_zeros` (automatic; axiom at vstd::std_specs::bits::axiom_u64_trailing_zeros), vstd::arithmetic::div_mod (lemma_add_mod_noop, lemma_mod_twice, lemma_mod_bound, lemma_fundamental_div_mod, lemma_mod_add_multiples_vanish, lemma_mod_mod), vstd::bits (lemma_u64_shr_is_div, lemma_u64_shl_is_mul, lemma_u64_pow2_no_overflow), vstd::arithmetic::power2 (pow2, lemma2_to64), `vstd::assert_seqs_equal!` (it must be path-qualified), and Vec::extend_from_slice / append. vstd::bytes (u16/u32/u64 to/from_le_bytes and lemma_auto_spec_*_to_from_le_bytes) exists, so it goes on the BANNED line wherever it would trivialize a problem. #[verifier::type_invariant] is NOT used for structs whose Vec fields are mutated (it is rejected, see features_checked). Such structs use a learner-visible `wf()` predicate in the style of H04.

**Modeling rules** (every problem in this topic states these):

- Bit numbering is frozen topic-wide: `spec fn bit(x: uN, i: uN) -> bool { (x >> i) & 1 == 1 }`, where bit 0 is the least significant bit. A problem that uses another order (M43 reads its bits MSB-first) says so in GOAL.
- Codec specs are written ARITHMETICALLY with `/`, `%`, `+` and `*` on int/nat, and produce `Seq<u8>`. An exec body may use either bit operations (bridged with `by (bit_vector)`) or the same arithmetic. Probed: a fixed-layout field codec written with literal `/` and `%` (UTF-8 encode of one scalar, a 7-byte header, a bit-packed header byte) verifies with NO proof. So a fixed layout alone is at most an easy. A medium must add a loop, a variable width, a struct invariant, or an inversion that SMT cannot do by itself (the base64 group decode hits the rlimit).
- Each standard is reduced to a NAMED subset frozen on the card. CRC-32 means CRC-32/ISO-HDLC: reflected, polynomial 0xEDB88320, init 0xFFFFFFFF, xorout 0xFFFFFFFF, defined bit by bit with LSB first. Adler-32 is RFC 1950 §9 (modulus 65521, A starts at 1, B at 0). LEB128 is unsigned, canonical shortest form, at most 10 bytes for u64. Base64 is RFC 4648 §4: standard alphabet, '=' padding, canonical (pad bits zero). UTF-8 is RFC 3629: scalar values <= 0x10FFFF excluding 0xD800..=0xDFFF, shortest form only. The bit stream is DEFLATE order (RFC 1951 §3.1.1, LSB first). Multi-byte integers are little-endian, except the record problem, which uses network byte order (big-endian) and says so.
- Every spec that encodes a standard comes with a frozen check value (e.g. CRC-32("123456789") == 0xCBF43926, Adler-32("Wikipedia") == 0x11E60398, leb(300) == [0xAC, 0x02], utf8(0x20AC) == [0xE2, 0x82, 0xAC]). The author proves it `by (compute)` in the solution. In crc32_bitwise it is also a learner-facing frozen proof fn.
- Decoders take arbitrary, adversarial bytes and have no `requires` on their content. A decoder spec states BOTH soundness (Some((x, n)) ==> the first n bytes are exactly encode(x)) and completeness (the input starts with encode(x) ==> the result is Some((x, |encode(x)|))), or an exact None characterization. Together these force rejection of non-canonical, overlong, truncated and invalid input, and rule out a decoder that always returns None.
- Encoders that could produce several valid outputs are pinned by the spec: RLE requires maximal runs, the bitmap allocator is first-fit, base64 padding is canonical, and bit-writer padding is zeros.
- Integers only, never floats. Spec values are int/nat. Exec values are u8/u16/u32/u64 and must be overflow-free. An exec shift amount must be provably below the bit width.
- Fixed small widths come first (u64 single bit, one u64 bitmap word, one 3-byte base64 group, one scalar). General lengths and multi-word versions are mediums or hards.
- Structs whose Vec fields are mutated use a learner-visible `spec fn wf(&self)` in requires/ensures, not #[verifier::type_invariant]: Vec::set/push on a field of a type-invariant struct is rejected at this Verus version.
- No time, crash or channel models are needed. Every property is a functional safety property (round trip, equality with a spec, exact rejection, no overflow). There is no liveness.

| ID | Title | Tier | Time | Was |
|---|---|---|---|---|
| E107 | Set one bit | easy | 2-3 min |  |
| E108 | Lowest set bit | easy | 1-2 min |  |
| E109 | UTF-8 encode one scalar | easy | 2-3 min |  |
| M121 | Register bit fields | medium | 10-15 min |  |
| M122 | Bitmap over words | medium | 10-15 min |  |
| M123 | Bits to number | medium | 10-15 min | M43 |
| M124 | Byte histogram | medium | 15-20 min | M40 |
| M125 | Little-endian n-byte codec | medium | 15-20 min |  |
| M126 | Marshal an array of records | medium | 15-20 min |  |
| M127 | LEB128 encode | medium | 15-20 min |  |
| M128 | Base64 group codec | medium | 15-20 min |  |
| M129 | Run-length encoding | medium | 15-20 min |  |
| M130 | Adler-32 | medium | 15-20 min |  |
| M131 | CRC-32, bit by bit | medium | 10-15 min |  |
| H064 | Popcount (Kernighan) | hard | 45-90 min | H08 |
| H065 | LSB-first bit writer | hard | 1-1.5 h |  |
| H066 | LEB128 decode, canonical | hard | 1-2 h |  |
| H067 | UTF-8 decode with validation | hard | 1-1.5 h |  |
| H068 | Base64 with padding | hard | 1.5-2 h |  |
| H069 | Table-driven CRC-32 | hard | 45-90 min |  |
| H070 | Adler-32 with deferred modulo | hard | 1-2 h |  |

#### E107 · Set one bit

`set_one_bit` · easy · 2-3 min

- **Spec:** With the topic's frozen `spec fn bit(x: u64, i: u64) -> bool { (x >> i) & 1 == 1 }` (bit 0 = LSB), implement `fn set_bit(x: u64, i: u64) -> (r: u64)` with `requires i < 64` and `ensures bit(r, i), forall|j: u64| j < 64 && j != i ==> bit(r, j) == bit(x, j)`.
- **Constructs:** bit(x, i) spec convention, per-bit forall postcondition, by (bit_vector) with requires, exec shift-amount check
- **Notes:** Introduces the topic's `bit` spec, which later problems reuse. It differs from E29 (fixed bit identities): here the facts are per-bit, under a forall, with requires. Trap for the card: `1u64 << i` needs `i < 64`, otherwise Verus reports a bit shift overflow. The bv assert must restate `r == x | (1u64 << i)` in its requires, and spec fns (`bit`) must be unfolded by hand inside bit_vector. Probed: verifies.

#### E108 · Lowest set bit

`lowest_set_bit` · easy · 1-2 min

- **Spec:** `fn lowest_set_bit(x: u64) -> (r: u32)` with `requires x != 0` and `ensures r < 64, (x >> r) & 1 == 1, forall|j: u32| j < r ==> #[trigger] ((x >> j) & 1) == 0`, i.e. r is the index of the least significant 1 bit.
- **Constructs:** u64::trailing_zeros and its vstd spec (std methods that carry specs)
- **Notes:** Re-probed: `x.trailing_zeros()` verifies with no lemma call. A shift loop is also accepted. The stub `0 // TODO` fails (x = 2). This is the warm-up for the first-fit allocator, which uses `(!w).trailing_zeros()` plus one bv fact (probed).

#### E109 · UTF-8 encode one scalar

`utf8_encode_scalar` · easy · 2-3 min

- **Spec:** Frozen `is_scalar(c: u32)` (c <= 0x10FFFF and not 0xD800..=0xDFFF) and `utf8(c: u32) -> Seq<u8>` (RFC 3629 shortest form, four length cases written with / and %: [c], [0xC0 + c/64, 0x80 + c%64], [0xE0 + c/4096, 0x80 + (c/64)%64, 0x80 + c%64], [0xF0 + c/262144, 0x80 + (c/4096)%64, 0x80 + (c/64)%64, 0x80 + c%64]). Implement `fn utf8_encode(c: u32) -> (r: Vec<u8>)` with `requires is_scalar(c)` and `ensures r@ == utf8(c)`.
- **Constructs:** case split on code-point ranges against a frozen standard, exact `as u8` casts, Vec::push building a Seq
- **Notes:** RETIERED from medium: probed, a transliteration with `/` and `%` verifies with no proof at all. A mask/shift version needs one bv assert per length (3-byte case probed), and the card shows both. Its real role is to introduce the frozen `utf8` / `is_scalar` that the hard UTF-8 decoder reuses verbatim. Author check value: `utf8(0x20AC) == [0xE2, 0x82, 0xAC]` by (compute).

#### M121 · Register bit fields

`bit_field_insert_extract` · medium · 10-15 min

- **Spec:** Device-register field access on a u64: `fn insert_field(x: u64, v: u64, off: u64, w: u64) -> (r: u64)` requires `1 <= w < 64, off + w <= 64, v < (1u64 << w)` and ensures `forall|j: u64| j < 64 ==> bit(r, j) == if off <= j && j < off + w { bit(v, (j - off) as u64) } else { bit(x, j) }`. `fn extract_field(x: u64, off: u64, w: u64) -> (r: u64)` has the same width/offset requires and ensures `r < (1u64 << w), forall|j: u64| j < w ==> bit(r, j) == bit(x, (j + off) as u64)`.
- **Constructs:** variable-width masks, bit_vector with several requires, add/sub inside bit_vector, underflow of (1 << w) - 1
- **Notes:** w == 64 is excluded on purpose (`1u64 << 64` is an invalid shift), and the card says so. Traps: `(1u64 << w) - 1` is flagged as an underflow until a bv fact gives `1u64 << w >= 1`; inside bit_vector write `sub(j, off)` / `add(j, off)`. The spec is tight: other bits are preserved, and extract is fully determined because r < 2^w. Probed by the draft: each function verifies with one bv assert.

#### M122 · Bitmap over words

`bitmap_words_test_set_clear` · medium · 10-15 min

- **Spec:** Frozen view `spec fn bits_view(w: Seq<u64>) -> Seq<bool> { Seq::new((w.len() * 64) as nat, |i: int| bit(w[i / 64], (i % 64) as u64)) }`. Implement `fn test(w: &Vec<u64>, i: usize) -> (r: bool)` with `requires i < w.len() * 64` and `ensures r == bits_view(w@)[i as int]`. `fn set(w: &mut Vec<u64>, i: usize)` (same requires) ensures `final(w).len() == old(w).len(), bits_view(final(w)@) == bits_view(old(w)@).update(i as int, true)`, and `fn clear` likewise with `.update(i as int, false)`.
- **Constructs:** word/offset split i / 64 and i % 64, Vec::set, assert forall over a Seq::new view, =~=, bit_vector per word
- **Notes:** Builds on set_one_bit. The new parts are the index split, proving that other words are untouched (j / 64 != i / 64), and, in the same word, that other offsets are untouched. `test` alone is near-automatic; `set`/`clear` carry the problem. Probed by the draft: `set` verifies with one bv assert, an `assert forall` and `=~=`. The hard allocator reuses this view.

#### M123 · Bits to number

`bits_to_number` · medium · 10-15 min, was M43

- **Spec:** Unchanged from M43: with the frozen `pow2`, `lemma_pow2_mono` and `bits_val(s: Seq<bool>)` (MSB first, Horner peeled from the right with drop_last), implement `fn from_bits(b: &Vec<bool>) -> (r: u64)` with `requires b.len() <= 64` and `ensures r == bits_val(b@)`.
- **Constructs:** Vec<bool>, Horner loop, pow2 bound invariant, by (compute) for 2^64, overflow
- **Notes:** Absorbed as is (verus/medium/M43_bits_to_number.rs). It reads bits MSB-first, unlike the topic's LSB-first `bit`; GOAL already says so. Convert to the folder format (problem/solution/guide/cheatsheet) when moving.

#### M124 · Byte histogram

`byte_histogram` · medium · 15-20 min, was M40

- **Spec:** Unchanged from M40: with the frozen `count(s: Seq<u8>, x: u8) -> nat` (drop_last recursion), implement `fn histogram(v: &Vec<u8>) -> (h: Vec<u64>)` with `ensures h.len() == 256, forall|b: int| 0 <= b < 256 ==> h[b] == count(v@, b as u8)`.
- **Constructs:** vec![0; 256], bytes as indices, per-bucket invariant, Vec::set, overflow bound h[b] <= i
- **Notes:** Absorbed as is (verus/medium/M40_byte_histogram.rs). Convert to the folder format when moving.

#### M125 · Little-endian n-byte codec

`little_endian_codec` · medium · 15-20 min

- **Spec:** Frozen `pow256(n: nat) -> nat` and `le_val(s: Seq<u8>) -> nat` (0 on the empty sequence, else `s[0] + 256 * le_val(s.subrange(1, s.len() as int))`). Implement `fn encode_le(x: u64, n: usize) -> (r: Vec<u8>)` with `requires 1 <= n <= 8, x < pow256(n as nat)` and `ensures r.len() == n, le_val(r@) == x`. Implement `fn decode_le(s: &[u8]) -> (r: u64)` with `requires s.len() <= 8` and `ensures r == le_val(s@)`.
- **Constructs:** variable-width byte loop, exact `as u8` cast after % 256 or & 0xFF, value spec over Seq with front recursion, inductive bound lemma le_val(s) < pow256(s.len()) for decode overflow, nonlinear weight invariant
- **Notes:** BANNED: u16_from_le_bytes, u32_from_le_bytes, u64_from_le_bytes, u16_to_le_bytes, u32_to_le_bytes, u64_to_le_bytes, from_le_bytes, to_le_bytes (the vstd::bytes names exist; re-probed). The spec is tight: le_val is injective at a fixed length, so encode's output is unique. Unlike the fixed-layout record problem, the width is a variable, so no transliteration exists, and the lesson is the pow256 bound lemma. It differs from M43 in using bytes, LSB-first order, and both directions.

#### M126 · Marshal an array of records

`record_array_marshalling` · medium · 15-20 min

- **Spec:** Frozen `enum Kind { Data, Ack, Reset }` with `tag(k)` = 0/1/2, `struct Header { kind: Kind, len: u16, seq: u32 }`, `ser(h)` = 7 bytes in network byte order (big-endian) [tag(kind), len / 256, len % 256, seq / 2^24, (seq / 2^16) % 256, (seq / 256) % 256, seq % 256], `ser_all(v: Seq<Header>)` (empty for empty, else `ser_all(v.drop_last()) + ser(v.last())`) and `spec fn bad_tag_at(s: Seq<u8>, i: int) -> bool { s[7 * i] > 2 }`. Implement `fn serialize_all(v: &Vec<Header>) -> (r: Vec<u8>)` with `ensures r@ == ser_all(v@)`. Implement `fn parse_all(s: &[u8]) -> (r: Option<Vec<Header>>)` with `ensures (r matches Some(v) ==> ser_all(v@) == s@), (r is None ==> s.len() % 7 != 0 || exists|i: int| 0 <= i < s.len() / 7 && #[trigger] bad_tag_at(s, i))`.
- **Constructs:** big-endian field layout, enum tag decode with rejection, loop over a flat buffer with 7*i offsets, ghost flatten invariant ser_all(out@) == s@.subrange(0, 7i), subrange concatenation with =~=, exists witness for rejection
- **Notes:** RESHAPED from the draft's single 7-byte header: probed, a single fixed-layout serialize/parse (even a bit-packed flags byte) verifies with NO proof by transliterating `/` and `%`, so on its own it is an easy. The per-record codec is now the free part, and the lesson is the array: the flatten invariant and the exact None clause, which together with Some force a total, exact parser (a parser that always returns None fails). Big-endian here complements the little-endian codec. BANNED: to_be_bytes, from_be_bytes, swap_bytes, u16_from_le_bytes, u32_from_le_bytes. Probed: the spec compiles (an arithmetic trigger inside exists is also accepted), and the None stub fails.

#### M127 · LEB128 encode

`leb128_encode` · medium · 15-20 min

- **Spec:** Frozen canonical unsigned LEB128 `spec fn leb(x: nat) -> Seq<u8>` (`seq![x as u8]` if x < 128, else `seq![(x % 128 + 128) as u8] + leb(x / 128)`) and `spec fn pow128(k: nat) -> nat`. Implement `fn leb128_encode(x: u64) -> (r: Vec<u8>)` with `ensures r@ == leb(x as nat), r.len() <= 10`.
- **Constructs:** loop invariant out@ + leb(rest) == leb(x), Seq associativity, bit_vector (or arithmetic) for the 7-bit group and continuation bit, inductive length-bound lemma
- **Notes:** The `r.len() <= 10` clause keeps this medium: it needs a lemma such as `x < pow128(k), k >= 1 ==> leb(x).len() <= k`, plus `u64::MAX < pow128(10)` by (compute). Without the clause the problem is a 5-minute loop. Author check values (probed): `leb(300) == [0xAC, 0x02]`, `leb(u64::MAX).len() == 10`. The decode direction is a hard problem.

#### M128 · Base64 group codec

`base64_group_codec` · medium · 15-20 min

- **Spec:** Frozen RFC 4648 alphabet `b64_char(v: u8) -> u8` for v < 64 ('A'..'Z', 'a'..'z', '0'..'9', '+', '/'), `is_b64(c: u8) -> bool`, and `enc_group(b0, b1, b2) -> (u8, u8, u8, u8)`, which maps n = b0*65536 + b1*256 + b2 to the characters of n / 262144, (n / 4096) % 64, (n / 64) % 64 and n % 64. Implement `fn encode_group(b0: u8, b1: u8, b2: u8) -> (r: (u8, u8, u8, u8))` with `ensures r == enc_group(b0, b1, b2)`. Implement `fn decode_group(c0: u8, c1: u8, c2: u8, c3: u8) -> (r: Option<(u8, u8, u8)>)` with `ensures (r matches Some(t) ==> enc_group(t.0, t.1, t.2) == (c0, c1, c2, c3)), (r is None <==> !(is_b64(c0) && is_b64(c1) && is_b64(c2) && is_b64(c3)))`.
- **Constructs:** 24-bit packing, sextet split by bit_vector or div_mod lemmas, alphabet map and its inverse by range cases, Option decoder with exact rejection
- **Notes:** Tier checked: the alphabet inverse verifies automatically, but a transliterated decode_group hits the rlimit (probed). The learner needs the packing/split identity (bv, probed by the draft, or lemma_fundamental_div_mod). Trap for the card: `((n >> 12) & 63) as u8 < 64` is not known without its own bv fact. The None-iff clause rules out a decoder that rejects everything. Every 4-tuple of alphabet characters is the image of exactly one triple, so Some is always achievable. Padding and whole-buffer length belong to the hard problem.

#### M129 · Run-length encoding

`run_length_encoding` · medium · 15-20 min

- **Spec:** Frozen `rle_decode(p: Seq<(u8, u8)>) -> Seq<u8>` (each pair (count, byte) becomes `Seq::new(count as nat, |_k: int| byte)`, concatenated, peeled with drop_last). Implement `fn rle_encode(v: &Vec<u8>) -> (r: Vec<(u8, u8)>)` with `ensures rle_decode(r@) == v@, forall|k: int| 0 <= k < r.len() ==> r[k].0 >= 1, forall|k: int| 0 <= k < r.len() - 1 ==> r[k].1 != r[k + 1].1 || r[k].0 == 255`.
- **Constructs:** variable-length codec with a ghost decode invariant, pending-run state, Seq::new repeat, =~= on concatenations, u8 counter cap at 255
- **Notes:** The maximality clause is what makes this RLE: without it, emitting (1, b) for every byte passes, and that is the trivial solution reviewers must try. Invariant shape: `rle_decode(out@) + Seq::new(cnt, |_| cur) == v@.subrange(0, i)`, plus the facts relating out's last pair to cur. Probed by the draft: the spec compiles and a one-pair encoder verifies.

#### M130 · Adler-32

`adler32_simple` · medium · 15-20 min

- **Spec:** Frozen RFC 1950 Adler-32 as unreduced sums: `sum_bytes(s)` (int, drop_last), `sum_a(s) = 1 + sum_bytes(s)`, `sum_b(s)` (0 when empty, else `sum_b(s.drop_last()) + sum_a(s)`), and `adler32(s) = (sum_b(s) % 65521) * 65536 + sum_a(s) % 65521`. Implement `fn adler32_bytes(data: &[u8]) -> (r: u32)` with `ensures r == adler32(data@)`.
- **Constructs:** mod congruence lemmas (vstd::arithmetic::div_mod::lemma_add_mod_noop), invariants on reduced state a == sum_a(prefix) % 65521, u32 bounds, packing (b << 16) | a by bit_vector or * 65536 +
- **Notes:** The spec is deliberately unreduced, so reducing at each step is a proof obligation rather than a transliteration; with a mod-each-step spec this would be easy. Author check value: adler32("Wikipedia") == 0x11E60398 by (compute) (the A part == 920 was probed). The hard deferred-modulo version reuses this spec.

#### M131 · CRC-32, bit by bit

`crc32_bitwise` · medium · 10-15 min

- **Spec:** Frozen CRC-32/ISO-HDLC spec: `crc_step(c: u32)` (if c & 1 == 1 then (c >> 1) ^ 0xEDB88320 else c >> 1), `crc_bits(c, k: nat)` (k steps, peeled from the front), `crc_byte(c, b) = crc_bits(c ^ (b as u32), 8)`, `crc_raw(c, s)` over `s.drop_last()`, and `crc32(s) = crc_raw(0xFFFF_FFFF, s) ^ 0xFFFF_FFFF`. Prove the frozen sanity lemma `proof fn crc32_check() ensures crc32(seq![0x31u8, 0x32, 0x33, 0x34, 0x35, 0x36, 0x37, 0x38, 0x39]) == 0xCBF43926, crc32(Seq::<u8>::empty()) == 0`. Implement `fn crc32_bitwise(data: &[u8]) -> (r: u32)` with `ensures r == crc32(data@)`, using an outer loop over bytes and an inner loop of 8 shift/conditional-XOR steps.
- **Constructs:** nested loop invariants, front-peeled remaining-work invariant crc_bits(cur, 8 - k) == crc_byte(c, b), drop_last prefix invariant, by (compute) on a frozen standard check value
- **Notes:** ABSORBS the draft's crc32_check_value easy as a frozen check lemma. As a standalone problem it only repeated E35's `by (compute)`; here it pins the spec to the standard. Re-probed: compute proves the check value in ~0.3 s, and even `crc32(empty) == 0` fails with an empty body, so the stub fails. Key idea: the inner invariant stated as remaining work, which unfolds once per step at fuel 1. No bit_vector is needed if the exec step mirrors crc_step's if-then-else. The table-driven version is hard.

#### H064 · Popcount (Kernighan)

`popcount_kernighan` · hard · 45-90 min, was H08

- **Spec:** Unchanged from H08: with the frozen `popcount(x: u64) -> nat` (`(x % 2) + popcount(x / 2)`), prove `lemma_kernighan(y)` (`requires y != 0`, `ensures popcount(y & sub(y, 1)) + 1 == popcount(y)`), implement `popcount_loop(x) -> (r: u64)` with `ensures r == popcount(x)`, and implement `is_pow2(x) -> (b: bool)` with `ensures b == (popcount(x) == 1)`.
- **Constructs:** by (bit_vector), sub, induction on x / 2, decreases, clear-lowest-bit loop
- **Milestones:**
  1. lemma_odd: y % 2 == 1 ==> y & sub(y, 1) == sub(y, 1), sub(y, 1) / 2 == y / 2, sub(y, 1) % 2 == 0
  2. lemma_even: y % 2 == 0, y != 0 ==> (y & sub(y, 1)) % 2 == 0 and (y & sub(y, 1)) / 2 == (y / 2) & sub(y / 2, 1)
  3. lemma_popcount_le: popcount(x) <= x
  4. lemma_popcount_zero: popcount(x) == 0 <==> x == 0
- **Notes:** Absorbed as is (verus/hard/H08_popcount.rs) with its existing milestones. Solution path: two bv milestones, then induction on y / 2 for Kernighan, then the loop with invariant c + popcount(y) == popcount(x). Convert to the folder format when moving.

#### H065 · LSB-first bit writer

`bit_writer` · hard · 1-1.5 h

- **Spec:** Frozen DEFLATE-order bit sequences: `byte_bits(b: u8) -> Seq<bool>` (`Seq::new(8, |i| bit(b, i))`, LSB first), `bytes_bits(s: Seq<u8>) -> Seq<bool>` (concatenation, drop_last recursion) and `lsb_bits(v: u64, k: nat) -> Seq<bool>` (`Seq::new(k, |i| bit(v, i))`). `struct BitWriter { out: Vec<u8>, acc: u8, nacc: u32 }` has a learner-written `wf()` and a frozen `closed spec fn view(&self) -> Seq<bool> { bytes_bits(self.out@) + lsb_bits(self.acc as u64, self.nacc as nat) }`. `fn new() -> (w: Self)` ensures `w.wf(), w@ == Seq::<bool>::empty()`. `fn write_bits(&mut self, v: u32, k: u32)` requires `old(self).wf(), k <= 32` and ensures `final(self).wf(), final(self)@ == old(self)@ + lsb_bits(v as u64, k as nat)`. `fn finish(self) -> (r: Vec<u8>)` requires `self.wf()` and ensures `bytes_bits(r@) == self@ + Seq::new(((8 - self@.len() % 8) % 8) as nat, |_i: int| false)`.
- **Constructs:** accumulator struct invariant (nacc < 8, high bits of acc zero), bits crossing byte boundaries, bytes_bits push lemma, bit_vector for acc | (b << nacc), zero padding on flush
- **Milestones:**
  1. lemma_bytes_bits_push: bytes_bits(s.push(b)) == bytes_bits(s) + byte_bits(b)
  2. lemma_acc_push: nacc < 8, acc >> nacc == 0 ==> lsb_bits(acc | (bit << nacc), nacc + 1) == lsb_bits(acc, nacc).push(bit == 1), and the new acc still has zero high bits
  3. lemma_full_byte: lsb_bits(acc, 8) == byte_bits(acc)
  4. lemma_lsb_bits_split: lsb_bits(v, k + 1) == lsb_bits(v, k).push(bit(v, k))
- **Notes:** Bit order is LSB-first (DEFLATE, RFC 1951 §3.1.1), the opposite of M43; the card says so. There are no requires on v: only its low k bits are written. The zero-padding clause in finish forces wf to keep acc's high bits zero, which is the invariant the learner must discover. Uses wf() because `out.push` on a field of a type-invariant struct is rejected. Solution path: write one bit per iteration of a k-step loop, flushing at 8, each step justified by the push milestones; finish pads and flushes. A reader is out of scope: it would be the bitmap test plus M43.

#### H066 · LEB128 decode, canonical

`leb128_decode` · hard · 1-2 h

- **Spec:** With `leb` and `pow128` frozen as in LEB128 encode, implement `fn leb128_decode(s: &[u8]) -> (r: Option<(u64, usize)>)` with `ensures (r matches Some((x, n)) ==> n <= s.len() && s@.subrange(0, n as int) == leb(x as nat)), (forall|x: u64| #[trigger] leb(x as nat).len() <= s.len() && s@.subrange(0, leb(x as nat).len() as int) == leb(x as nat) ==> r == Some((x, leb(x as nat).len() as usize)))`. Soundness forces rejection of non-canonical encodings (a final 0x00 after a continuation byte), values above u64::MAX (a 10th byte > 1) and truncated input.
- **Constructs:** prefix-free codec reasoning, soundness + completeness spec, accumulator x | (d << 7i) by bit_vector, ghost value of a digit prefix, 10-byte bound
- **Milestones:**
  1. lemma_leb_shape: every byte of leb(x) except the last is >= 128, leb(x).last() < 128, and leb(x).last() != 0 unless leb(x).len() == 1
  2. lemma_leb_len: x < pow128(k) and k >= 1 ==> leb(x).len() <= k (so <= 10 for u64)
  3. lemma_leb_prefix_unique: leb(x) and leb(y) both prefixes of t ==> x == y
  4. loop invariant: acc == value of the first i 7-bit digits, acc < pow128(i), and every byte before i has its continuation bit set
- **Notes:** The card freezes 'canonical' as a named subset: real protobuf decoders accept non-canonical forms, this spec does not. Solution path (about 1-1.5 h): a loop over at most 10 bytes accumulating `acc |= (b & 0x7F) << 7i` (the step was probed by bit_vector). On the terminator, reject if `i > 0 && b == 0` or `i == 9 && b > 1`, then show `s[..i+1] == leb(acc)` through the ghost digit value and lemma_leb_shape. Completeness: any leb(x) prefix drives the loop to the same exit.

#### H067 · UTF-8 decode with validation

`utf8_decode_validate` · hard · 1-1.5 h

- **Spec:** With `is_scalar` and `utf8` frozen as in the UTF-8 encode warm-up, implement `fn utf8_decode(s: &[u8]) -> (r: Option<(u32, usize)>)` with `ensures (r matches Some((c, n)) ==> is_scalar(c) && n == utf8(c).len() && n <= s.len() && s@.subrange(0, n as int) == utf8(c)), (forall|c: u32| is_scalar(c) && #[trigger] utf8(c).len() <= s.len() && s@.subrange(0, utf8(c).len() as int) == utf8(c) ==> r == Some((c, utf8(c).len() as usize)))`. The spec thereby rejects overlong forms, surrogates, values above 0x10FFFF, stray continuation bytes, invalid lead bytes (0xC0, 0xC1, 0xF5..0xFF) and truncated sequences.
- **Constructs:** lead-byte classification, validity as the image of the encoder, reverse bridges (bytes ==> re-encoding), completeness over a quantified code point with assert forall
- **Milestones:**
  1. lemma_lead_class: is_scalar(c) ==> utf8(c)[0] determines utf8(c).len() (< 0x80 -> 1, 0xC2..0xDF -> 2, 0xE0..0xEF -> 3, 0xF0..0xF4 -> 4)
  2. lemma_cont: every byte of utf8(c) after the first is in 0x80..=0xBF
  3. lemma_dec_k (k = 2, 3, 4): bytes with the length-k shape, assembled into c, satisfy utf8(c) == those bytes whenever c is in the k-th range (the 3-byte bv bridge was probed)
  4. lemma_range_k: utf8(c).len() == k <==> c is in the k-th range, which is what makes overlong forms fail soundness
- **Notes:** Real RFC 3629 subset: shortest form only. Tier checked: a transliterated decoder fails the completeness clause even at the 1-byte exit (probed), so this is not automation-trivial. Because the spec is arithmetic, most per-case bridges are linear (mask/shift exec needs bv), so the time is 1-1.5 h rather than the draft's upper 2 h. Solution path: branch on the lead byte, check the continuation bytes and length, assemble c, then reject if c is below the range minimum (overlong), a surrogate, or above 0x10FFFF. Soundness comes from lemma_dec_k; completeness from lemma_lead_class plus lemma_cont plus lemma_range_k.

#### H068 · Base64 with padding

`base64_full_codec` · hard · 1.5-2 h

- **Spec:** Reuses the medium's frozen `b64_char`, `is_b64` and `enc_group`, plus frozen `b64(s: Seq<u8>) -> Seq<u8>` (RFC 4648 §4, recursive from the front: with 3+ bytes, the 4 characters of enc_group(s[0], s[1], s[2]) followed by b64(s.subrange(3, s.len())); with 2 bytes, the first 3 characters of enc_group(s[0], s[1], 0) followed by '='; with 1 byte, the first 2 characters of enc_group(s[0], 0, 0) followed by "=="; empty for 0 bytes). Implement `fn b64_encode(data: &[u8]) -> (r: Vec<u8>)` with `ensures r@ == b64(data@)`. Implement `fn b64_decode(t: &[u8]) -> (r: Option<Vec<u8>>)` with `ensures (r matches Some(v) ==> b64(v@) == t@), (forall|v: Seq<u8>| #[trigger] b64(v) == t@ ==> r matches Some(w) && w@ == v)`.
- **Constructs:** group-wise loop over subranges, length arithmetic 4 * ceil(n / 3), padding cases, canonical rejection (nonzero pad bits, misplaced '=', bad length), injectivity of an encoder
- **Milestones:**
  1. lemma_b64_len: b64(s).len() == 4 * ((s.len() + 2) / 3), and no character before the last group is '='
  2. lemma_b64_split: b64(s.subrange(0, 3k)) + b64(s.subrange(3k, n)) == b64(s) for 3k <= n (concatenation at group boundaries)
  3. lemma_group_inverse: the medium's group decoder inverts enc_group; for the padded tails, the decoded characters reproduce the padded group only when the pad bits are zero
  4. lemma_b64_injective: b64(u) == b64(v) ==> u == v (via the length and split lemmas)
- **Notes:** The heaviest hard problem in the topic. If learner simulation exceeds 2 h or about 40 verifier runs, split it into 'Base64 encode with padding' and 'Base64 decode, canonical' as two hards (the hard count would then be 9). Soundness forces canonical decoding: "QR==" must be rejected because its pad bits are nonzero, and '=' anywhere but the last 1-2 positions is invalid. Solution path: encode is a group loop plus the tail (30 min). Decode checks len % 4 == 0, decodes full groups as in the medium (bv sextet split, probed), and handles the last group's padding with zero-bit checks (45 min). Completeness comes from injectivity plus soundness (30 min).

#### H069 · Table-driven CRC-32

`crc32_table_driven` · hard · 45-90 min

- **Spec:** With the CRC-32 spec frozen in crc32_bitwise, prove `proof fn lemma_table_step(c: u32, b: u8) ensures crc_byte(c, b) == crc_bits((c ^ (b as u32)) & 0xFF, 8) ^ (c >> 8)`. Implement `fn make_table() -> (t: Vec<u32>)` with `ensures t.len() == 256, forall|i: int| 0 <= i < 256 ==> t[i] == crc_bits(i as u32, 8)`. Implement `fn crc32_table(t: &Vec<u32>, data: &[u8]) -> (r: u32)` with `requires t.len() == 256, forall|i: int| 0 <= i < 256 ==> t[i] == crc_bits(i as u32, 8)` and `ensures r == crc32(data@)`.
- **Constructs:** GF(2) linearity by bit_vector, induction over a fuel-1 recursion, table-building loop with a per-entry invariant, table lookup indexed by a masked byte
- **Milestones:**
  1. lemma_step_xor: crc_step(a ^ b) == crc_step(a) ^ crc_step(b) (one bv assert, probed)
  2. lemma_bits_xor: crc_bits(a ^ b, k) == crc_bits(a, k) ^ crc_bits(b, k) (induction on k)
  3. lemma_high_shift: c & 0xFF == 0 ==> crc_bits(c, 8) == c >> 8 (probed via unfolding plus bv shift facts)
  4. lemma_table_step from the three above, using c ^ b == (c & !0xFF) ^ ((c ^ b) & 0xFF) and (c ^ b) >> 8 == c >> 8
- **Notes:** The frozen `lemma_table_step` forces the domain content: an exec body that skips the table still has to prove it. Alternative path (probed): the 8-fold mask-form identity `s8(x) == (x >> 8) ^ s8(x & 0xFF)` is one bv assert (~1 s); the learner then bridges crc_step to the mask form and unfolds crc_bits 8 times. Solution path: milestones (30 min), make_table with an inner 8-step loop reusing the medium's remaining-work invariant (20 min), then the byte loop (15 min).

#### H070 · Adler-32 with deferred modulo

`adler32_deferred_modulo` · hard · 1-2 h

- **Spec:** With the Adler-32 spec of the medium, plus frozen `wsum(s)` (0 when empty, else `wsum(s.drop_last()) + sum_bytes(s)`), implement `fn adler_chunk(a: u32, b: u32, data: &[u8], lo: usize, hi: usize) -> (r: (u32, u32))` with `requires a < 65521, b < 65521, lo <= hi <= data.len(), hi - lo <= 5552`. It must return the EXACT unreduced values: `ensures r.0 == a + sum_bytes(data@.subrange(lo as int, hi as int)), r.1 == b + (hi - lo) * a + wsum(data@.subrange(lo as int, hi as int))`. Then implement `fn adler32_fast(data: &[u8]) -> (r: u32)` with `ensures r == adler32(data@)`, reducing mod 65521 once per chunk of at most 5552 bytes.
- **Constructs:** NMAX overflow argument by nonlinear_arith, concatenation lemmas for sum_bytes / wsum / sum_b, mod congruence across chunks, loops over subranges
- **Milestones:**
  1. lemma_nmax: n <= 5552, a, b <= 65520 ==> b + n*a + 255 * (n*(n+1)/2) <= 0xFFFF_FFFF (probed with two nonlinear_arith products; fails at 5553)
  2. lemma_wsum_bound: wsum(s) <= 255 * (s.len() * (s.len() + 1) / 2)
  3. lemma_concat: sum_bytes(s + t) == sum_bytes(s) + sum_bytes(t) and wsum(s + t) == wsum(s) + t.len() * sum_bytes(s) + wsum(t)
  4. lemma_sum_b_concat: sum_b(s + t) == sum_b(s) + t.len() * sum_a(s) + wsum(t), so per-chunk mod reduction is sound
- **Notes:** The unreduced ensures of the frozen `adler_chunk` rule out reducing mod each step inside the chunk, so the NMAX overflow proof cannot be dodged. 5552 is exactly zlib's NMAX. Solution path: the bound and concat lemmas (40 min), the chunk loop with invariants on the exact sums (20 min), then the outer loop with lemma_add_mod_noop-style mod lemmas (20 min).

**Features checked at the pin:**

| Feature | OK | Evidence |
|---|---|---|
| REVIEWER re-probe: #[verifier::type_invariant] struct with a Vec field mutated in place | **no** | r2_tinv.rs: `self.words.set(0, x)` inside `fn setw(&mut self, ..)` gives `error: this function call takes a &mut ref of a field of a datatype with a user-defined type invariant; thus, this function should be marked no_unwind`. Confirms the draft: use wf() predicates |
| REVIEWER re-probe: u64::trailing_zeros spec, including the (!w) first-clear-bit path | yes | r3_tz.rs: `x.trailing_zeros()` proves `r < 64, (x >> r) & 1 == 1, forall\|j: u32\| j < r ==> #[trigger] ((x >> j) & 1) == 0` with no lemma. `first_clear(w)` with `assert(nw != 0) by (bit_vector) requires nw == !w, w != 0xFFFF_FFFF_FFFF_FFFFu64;` and `assert((w >> r) & 1 == 0) by (bit_vector) requires nw == !w, (nw >> r) & 1 == 1, r < 64;`: 4 verified |
| REVIEWER re-probe: by (compute) on the CRC-32 check value; crc32(empty) needs help | yes | r4_crc.rs: `assert(crc32(seq![0x31u8, ..., 0x39]) == 0xCBF43926u32) by (compute);` verified. A proof fn `ensures crc32(Seq::<u8>::empty()) == 0` with an EMPTY body FAILS (0xFFFFFFFF ^ 0xFFFFFFFF is not known without bv/compute), so a frozen check lemma's empty stub fails as required |
| REVIEWER re-probe: vstd::bytes LE codecs (to BAN), Vec::extend_from_slice, assert_seqs_equal! path | yes | r7_misc.rs: `use vstd::bytes::*;` `u32_to_le_bytes(x)`, `u32_from_le_bytes(v.as_slice())`, `lemma_auto_spec_u32_to_from_le_bytes()` gives `y == x`; `r.extend_from_slice(v.as_slice()); proof { vstd::assert_seqs_equal!(r@, v@); }` proves `r@ == v@`: verified |
| REVIEWER tier probe: UTF-8 encode of one scalar by arithmetic transliteration | yes | r1_utf8_translit.rs: four-case encoder pushing `(0xC0 + c / 64) as u8`, `(0x80 + c % 64) as u8`, ... against the frozen `utf8(c)`: `1 verified, 0 errors` with NO proof. So the draft's medium is an easy |
| REVIEWER tier probe: fixed 7-byte header serialize/parse by transliteration | yes | r5_header.rs: big-endian `ser(h)` with `/` and `%`, `serialize` pushing the same expressions, and `parse` rebuilding `len = s[1]*256 + s[2]` and the u32 from 4 bytes, against `Some ==> s[..7] == ser(h)`, `None ==> s.len() < 7 \|\| s[0] > 2`: `2 verified, 0 errors` with NO proof, in 1.2 s. The draft's medium is an easy; it was reshaped |
| REVIEWER tier probe: bit-packed header byte parse by transliteration | yes | r8_packed.rs: byte0 = ver*16 + tag*4 + urgent*2, parse with `(s[0] / 4) % 4`, `s[0] / 16`, reserved-bit rejection: `1 verified` with NO proof. A packed flags byte does not rescue the header as a medium |
| REVIEWER tier probe: base64 group decode by transliteration (no proof) | **no** | r9_b64.rs: alphabet inverse `val(c)` verifies automatically, but `decode_group` (n = s0*262144 + s1*4096 + s2*64 + s3, b0 = n / 65536, ...) against `enc_group(t) == (c0..c3)` and the None-iff clause gives `Resource limit (rlimit) exceeded`. The medium tier is honest |
| REVIEWER tier probe: UTF-8 decoder completeness without proof | **no** | r10_utf8dec.rs: a transliterated decoder for the 1- and 2-byte cases fails the quantified completeness postcondition `forall\|c: u32\| is_scalar(c) && #[trigger] utf8(c).len() <= s.len() && ... ==> r == Some(..)` already at the 1-byte exit. The hard needs real lemmas |
| REVIEWER probe: record-array spec with arithmetic inside an exists trigger | yes | r11_rec.rs: both `exists\|i: int\| 0 <= i < s.len() / 7 && #[trigger] bad_tag_at(s@, i)` (spec fn `s[7 * i] > 2`) and `#[trigger] s[7 * i] > 2` compile, and the `None` stub fails both postconditions |
| REVIEWER probe: Morton interleave via magic masks (not used) | yes | r6_morton.rs: the 4-step `(x \| (x << 8)) & 0x00FF00FF ...` spread proven per bit by one `by (bit_vector)` forall assert each, 0.34 s. A Morton medium would collapse to one assert for anyone who knows the trick, so it was not added |
| REVIEWER probe: branchy ZigZag decoder casts | **no** | r7_misc.rs: `-((u >> 1) as i64) - 1` gives `possible arithmetic underflow/overflow` and the value postcondition fails: the cast value is unknown until a bv fact bounds `u >> 1 < 0x8000_0000_0000_0000`. Consistent with dropping ZigZag |
| (draft, kept) by (bit_vector) with requires and a forall over a u64 bit index (set_bit) | yes | `assert(((r >> i) & 1 == 1) && forall\|j: u64\| j < 64 && j != i ==> (((r >> j) & 1 == 1) == ((x >> j) & 1 == 1))) by (bit_vector) requires r == x \| (1u64 << i), i < 64;` verified |
| (draft, kept) exec shift amount is checked | yes | `fn shl_unbounded(x: u32, k: u32) -> u32 { x << k }` -> `error: possible bit shift underflow/overflow` |
| (draft, kept) by (compute) on LEB128, Adler and NMAX constants | yes | `leb(300) == seq![0xACu8, 0x02u8]`, `leb(0xFFFF_FFFF_FFFF_FFFF).len() == 10`, `adler_a("Wikipedia") == 920`, `255*5552*5553/2 + 5553*65520 <= 0xFFFF_FFFF` (and the 5553 version `>`), all by (compute) |
| (draft, kept) CRC-32 step linearity and 8-step table identity by bit_vector | yes | `crc_step(a ^ b) == crc_step(a) ^ crc_step(b)` via one bv assert on the if-then-else form; the mask form `s8(x) == (x >> 8u32) ^ s8(x & 0xFF)` by (bit_vector) in ~1 s |
| (draft, kept) variable-width bit-field insert/extract by bit_vector | yes | `m = sub(1u64 << w, 1) << off; r = (x & !m) \| (v << off)` proves the per-bit forall with `requires 1 <= w < 64, off + w <= 64, v < (1u64 << w)`. extract `(x >> off) & ((1u64 << w) - 1)` reports an underflow until a bv fact gives `1u64 << w >= 1` |
| (draft, kept) vstd arithmetic and bits lemma import paths | yes | `use vstd::arithmetic::div_mod::{lemma_add_mod_noop, lemma_mod_twice, lemma_mod_bound, lemma_fundamental_div_mod, lemma_mod_add_multiples_vanish, lemma_mod_mod};`, `use vstd::bits::{lemma_u64_shr_is_div, lemma_u64_shl_is_mul, lemma_u64_pow2_no_overflow};`, `use vstd::arithmetic::power2::{pow2, lemma2_to64};` compile |
| (draft, kept) Base64 sextet split by bit_vector | yes | `((n >> 18) & 63) * 262144 + ((n >> 12) & 63) * 4096 + ((n >> 6) & 63) * 64 + (n & 63) == n` with `n < 0x100_0000` by (bit_vector). `((n >> 12) & 63) as u8 < 64` NOT known without its own bv fact |
| (draft, kept) RLE decode spec with Seq::new repeat; LEB accumulation step; enum tag decode; word-bitmap set; Adler NMAX by nonlinear_arith | yes | p14/p15 probes: `rle_decode(p.drop_last()) + Seq::new(p.last().0 as nat, \|_k: int\| p.last().1)` and a one-pair encoder; `r == x + d * (1u64 << mul(7u64, i))` by (bit_vector) with requires i < 9; `r matches Some(k) ==> tag(k) == b`; bitmap `set` with one bv assert + assert forall + =~=; `b + n*a + 255*(n*(n+1)/2) <= 0xFFFF_FFFF` via two nonlinear_arith products |
| (draft, kept) exec u64 -> i64 narrowing cast value with #[verifier::truncate] | **no** | `let n = #[verifier::truncate] (u as i64); assert(u >= 0x8000_0000_0000_0000 ==> n as int == u as int - 0x1_0000_0000_0000_0000);` FAILS |

**Open questions for the topic pilot:**

- Hard count is 8 against a target of 7 (mediums are 11, so the 22 total matches 3 + 12 + 7). If one hard must go, the candidates are the bit writer (not in the brief) or a lighter base64 (encode only). Decide after the learner simulation on base64_full_codec, which may instead need splitting into two hards.
- Should the 12th medium slot stay empty? A Morton-code (bit interleave) medium was considered and rejected: probed, the magic-mask version is one bv assert per clause (0.34 s), so it collapses for anyone who knows the trick. ZigZag + varint was also considered: a branchy ZigZag decoder needs one extra bv bound to make the i64 cast value known (probed), and the encode half duplicates LEB128 encode.
- The bitmap allocator and bit writer use wf() predicates because Vec::set/push on a field of a #[verifier::type_invariant] struct is rejected (re-probed). Topic 04 should note this limitation so the two topics stay consistent.
- Topic-wide authoring rule proposed for other byte topics (e.g. 14): fixed-layout codecs with literal / and % verify with no proof (probed on UTF-8 encode, a 7-byte header and a packed flags byte), so they can only be easies or a free sub-part of a larger medium. Confirm this applies across topics.
- Neighbour boundaries assumed: IPv4/ones'-complement checksum and TLV go to 14 (record_array_marshalling uses fixed-size records, no length field, so it stays on this side), SECDED to 17, wrapping/checked arithmetic and ZigZag to 02, BPE/int8 to 16. Confirm that no Fletcher/Internet checksum is wanted here.

<details><summary>Reviewer's changes to the draft</summary>

- RETIERED utf8_encode_scalar from medium to easy: probed, a / and % transliteration of the frozen utf8 spec verifies with no proof. It now serves as the domain warm-up that introduces `utf8` / `is_scalar` for the hard decoder.
- DROPPED the crc32_check_value easy as a standalone problem (it only repeated E35's by (compute)). Its check value is now a frozen learner-facing proof fn `crc32_check` inside crc32_bitwise, and the CRC spec definition moved there too. Re-probed: compute proves it, and even crc32(empty) == 0 fails with an empty body.
- RESHAPED header_marshalling into record_array_marshalling: probed, a single fixed 7-byte header (and a bit-packed flags-byte variant) serializes and parses with NO proof, so it was an easy. The medium now marshals a Vec of records with a flatten invariant and an exact None clause (an exists over the record index via the `bad_tag_at` spec fn). It switches to big-endian network byte order to cover the endianness direction the LE codec does not. Spec compiles and the stub fails (probed).
- Tier-checked base64_group_codec: the transliterated decode_group hits the rlimit (probed), so the medium is honest. No change.
- Tier-checked utf8_decode_validate: the transliterated decoder fails completeness (probed), so it stays hard. Time narrowed to 1-1.5 h, because the arithmetic spec makes most per-case bridges linear. Its statement now also requires n <= s.len() in the Some clause, invalid lead bytes are named, and the milestone byte ranges are corrected (lead bytes 0xC2..0xDF and 0xF0..0xF4).
- Made the base64 b64 spec precise for the padded tails (the first 2 or 3 characters of enc_group with zero-filled bytes), restated lemma_b64_split as concatenation at group boundaries, and noted that the hard count would become 9 if it is split.
- Fixed small spec details: bitmap_words_test_set_clear's set/clear now state their requires; insert_field's range is written `off <= j && j < off + w`; the bitmap allocator's view is written out explicitly, and its lemma_view_index carries the bound i / 64 < words.len(); bit_writer's byte_bits is defined via Seq::new, and lemma_acc_push also preserves the zero-high-bits invariant; leb128_encode now freezes pow128 for its length lemma; lemma_sum_b_concat is stated as an equation.
- Re-verified risky features myself: the type_invariant + Vec::set rejection, trailing_zeros (including the !w path), CRC compute, vstd::bytes, extend_from_slice and the path-qualified assert_seqs_equal!. Added new probes (utf8/header/packed-header transliterations, base64 group decode rlimit, utf8 decoder completeness, the record-array spec and trigger, Morton magic masks, the branchy ZigZag cast), all under scratchpad/catalog/verus_10/.
- Reordered entries in teaching order (easy, medium, hard), with the allocator and bit writer before the decoders and the CRC/Adler hards last since they build on their mediums. Absorbed problems are present with correct IDs and titles: M40 'Byte histogram', M43 'Bits to number', H08 'Popcount (Kernighan)'. Final count: 3 easy, 11 medium, 8 hard.

</details>
