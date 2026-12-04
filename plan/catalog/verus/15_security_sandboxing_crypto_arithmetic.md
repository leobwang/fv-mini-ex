# Verus 15 · Security, sandboxing, crypto arithmetic

Catalog section for `verus/medium|hard/15_security_sandboxing_crypto_arithmetic/` (warm-ups in `verus/easy/`). Part of `plan/BUILD_SPEC.md`; index and change log in [`../verus.md`](../verus.md). Source: catalog run, reviewed.

## Topic conventions

**Topic conventions** (from the pilot: E123, E124, E125, M179)

- **Layout.** Easy problems go in `verus/easy/E1xx_<slug>/`. Medium and hard go in `verus/<tier>/15_security_sandboxing_crypto_arithmetic/<ID>_<slug>/`. Each problem has `problem.rs`, `solution.rs`, `guide.rs` and `cheatsheet.md`. The header is `// ID | Title | time | constructs`, then `// GOAL`, an optional `// BANNED:` line, and a `// GUIDE` block. After that comes `use vstd::prelude::*;`, `verus! { … } // verus!`, and HINTS H1–H3 after the closing brace. Put the measured time in the header and update the catalog row to match: M179's header says 10-15 min, the catalog says 5-10, and the learner took 10-15.
- **SKELETON.** Write `/* SKELETON · <fn> */` right before the `// BEGIN SPEC` that has the hole. Use numbered steps with the entry tags (`R1`, `R2, R3`) right-aligned. End with `Checkpoints.`, quoting the exact Verus message and which ensures it lands on, e.g. "postcondition not satisfied" on the two `swap@ == 1` ensures. Run every checkpoint before writing it down.
- **Two constant-time disciplines.**
  - (a) Plain-integer easies use a `BANNED:` line. E123 has `if, match, while, loop, for, &&, ||, usize`, E124 has `…, min, max, clamp`, E125 has `%, /, checked_rem, checked_div`. The ban covers learner proofs too, so each case is its own assert, never joined with `&&`.
  - (b) Secret-data problems (M179 onward) have **no BANNED line**. Rust privacy is the discipline instead: reading `.v` is E0616, `x@` is spec-only ("cannot call function `vstd::view::View::view` with mode spec"), and building the struct is "disallowed: constructor for an opaque datatype". M179 was reshaped from the catalog's u64-plus-BANNED spec to this form, so update its catalog Spec line.
- **Frozen `mod ct`. Copy it verbatim, inside the first BEGIN/END SPEC region.**
  - `mod ct { use vstd::prelude::*; pub struct SecretU64 { v: u64 } impl View for SecretU64 { type V = u64; closed spec fn view(&self) -> u64 { self.v } } … }`
  - The pub fns are `zero()`, `wrapping_sub(x, y)`, `and`, `xor`. Each takes `&SecretU64` and has one ensures, `r@ == x@.wrapping_sub(y@)` / `x@ & y@` / `x@ ^ y@` (`zero` has `r@ == 0`).
  - Later problems add only the fns they need (for example `or`, `not`, an eq-mask) in the same one-line-ensures style. They never rename these four.
  - The `ct::Leak` / `Ev::Load(i)` / `Ev::Declassify` trace is new in M180. M180's writer fixes those names, using the same private-field pattern with a private `Ghost<Seq<Ev>>`.
- **Array specs.** `spec fn limbs(a: [ct::SecretU64; 5]) -> Seq<u64> { a@.map_values(|x: ct::SecretU64| x@) }`, kept in the spec region. Ensures are one implication per case and per output, e.g. `swap@ == 1 ==> limbs(*final(a)) == limbs(*old(b))`. Use `==` in the ensures. Equality is proved entry by entry with no extra proof once every entry is known.
- **Masks and constants.**
  - In secret problems, write all-ones as `0xFFFF_FFFF_FFFF_FFFF`. Only E123 uses `u64::MAX`.
  - Powers of two are `#[verifier::inline] spec fn pow2_51() -> int { 0x8_0000_0000_0000int }`. Reuse the name `pow2_51` verbatim. Bounds are hex literals with a `// 2^115 = …` comment. Never write `2^k`, because `^` is XOR.
- **Measured: the default solver** knows nothing about `& | ^ ! >>` or narrowing casts, not even `x & u32::MAX == x` or `!0u32 == u32::MAX`. Every bit fact goes through `by (bit_vector)`.
- **Measured: the bit_vector solver** sees only its own formula plus an attached `requires`. It does not see `let` bindings, the function's `requires`, or earlier facts. There are two working styles:
  - State the fact about the expression itself (E123).
  - Name the values in the assert's `requires` (E124, E125: `requires r == base | (a & 0xFFFF), base & 0xFFFF == 0`).
  - A fact that holds for one case only gets `m == K ==> …` on the left.
- **Measured: what bit_vector rejects.**
  - A secret's view inside the formula: "unsupported for bit-vector: expression conversion Call(… view …)".
  - `old(a)`: "`old` is not supported in `bit_vector` assert".
  - `a[0]@`: this Verus version panics.
  - The pattern that works: a `proof fn` on plain `u64` words, called as `proof { lemma(mask@, a[i]@, b[i]@); }` **before** that limb is written. No ghost copies are needed, which supersedes the catalog note on M179.
- **Measured: what closes without help.**
  - `ct::wrapping_sub(&ct::zero(), s)` under `s@ <= 1` gives both mask cases with no lemma. The reversed operands give `mask@ == swap@`, which is a checkpoint.
  - Exec `%` and `/` by a literal prove the split with no proof at all, so ban them whenever the point is `&`/`>>`.
  - `|` instead of `+` adds no overflow goal.
  - Spec arithmetic inside bit_vector (`lo + 0x100`) is over `int` and does not wrap.
  - "recommendation not met: value may be out of range" next to a narrowing cast is not an error.
- **Guide placeholders. `guide_sync` rejects any line copied from the spec, and the guide must obey the BANNED line.**
  - Easies use other widths and objects: u32 masks `m`; a 256-byte region `lo` and a 4 KiB page `0xFFF`; `pow2_12()` with a page/offset split.
  - Secret-type guides reuse M179's `mod toy { pub struct Word { v: u64 } … }` with `toy::zero/sub/and/or/not`, plus `[toy::Word; 3]` and `spec fn words3`. Toy deliberately has no `xor`, so the exercise's own op is absent.
  - W1 must use a different identity than the exercise (M179 used a select for a swap exercise), so the learner still has to substitute.
- **What the learner found confusing.** Copy both fixes now in M179 into every later problem:
  - Every secret-type cheatsheet's "Reading the verifier output" table needs the row for `limbs(…) =~= limbs(…) ✘  datatype is opaque here`. The note only means the sequence cannot be split further. The real cause is a missing lemma call, the wrong mask, or a missing write. Keep the note that `mut_ref_future(old(a))` = `final(a)` and `mut_ref_current(old(a))` = `old(a)`.
  - Every guide's HOW TO USE block needs the line: "To try a SKELETON checkpoint, edit problem.rs in place and restore it". `tools/check-file` takes only the problem/solution/guide/cheatsheet paths. On a scratch copy it prints "not a problem file" and exits 0, which looks like a silent pass. E123–E125 still lack this line.
- **Not piloted yet.** The path, policy, parser, anti-replay and noninterference models follow the catalog's Modeling rules unchanged. The first writer of each fixes its exact names and should record them here.


**Scope:** Verus 15 covers security code whose correctness depends on bits and bounds. That means constant-time code (secret types behind module privacy plus a ghost leakage log, or syntactically branch-free code), arithmetic in the field 2^255-19 (the curve25519-dalek u64 backend: 5 limbs of 51 bits), sandbox path resolution (openat2 RESOLVE_BENEATH and RESOLVE_IN_ROOT, symlinks), access-policy checkers (Landlock ABI v1, Capsicum rights, a seccomp classic-BPF filter verifier, SFI masking), attacker-controlled length fields (the RFC 6520 heartbeat, canonical DER lengths and nested TLV), the ESP anti-replay window, and a while-free noninterference type system. Several things belong to neighbouring topics: generic Montgomery/Barrett reduction and 128-bit multiply stay in 02, LEB128/CRC/base64 encodings stay in 10, flat TLV, IPv4 and packet filters stay in 14, and user-pointer validation and fd tables stay in 21. Problems here always prove the security property itself (no escape, no amplification, no replay, no out-of-record read, no secret-dependent trace, canonical encoding), never a generic algorithm.

**Libraries and features:** From vstd::prelude::*: Vec, slices, [T; N] arrays with a@, Seq, Set, Map, spec_fn, Ghost<T>, deep_view(), and sub() for fixed-width subtraction in bit_vector proofs. From vstd::arithmetic::div_mod::*: lemma_mod_multiples_vanish, lemma_small_mod, lemma_fundamental_div_mod. From vstd::arithmetic::mul::*: group_mul_properties, lemma_mul_is_distributive_add_other_way. Proof modes: by (bit_vector) on u8/u64/u128, including `requires` clauses and variable shifts; by (nonlinear_arith); by (compute). Other features: #[verifier::type_invariant] with use_type_invariant; #[verifier::inline] spec constants; arbitrary-size int literals with the `int` suffix; Rust module privacy (private fields in `mod ct`) to enforce the secret-type discipline; exec recursion on Box enums; loops with lexicographic `decreases a, b`. Not used: atomics, state machines, PCell/PPtr. by (integer_ring) is not used because it is unavailable at this version.

**Modeling rules** (every problem in this topic states these):

- Safety only. The theorems take these forms: 'never escapes', 'never amplifies', 'never accepts a replay', 'never reads outside the record', 'the trace is independent of secrets', and 'Some/None characterised in both directions'. No liveness. Interpreters terminate by fuel or by a strictly increasing pc. Step and hop counters are nat/u64 counters.
- Paths are sequences of components: Seq<Seq<u8>> in spec, Vec<Vec<u8>> in exec, viewed with p.deep_view() (equality needs =~=). The component classes are frozen. Empty (from '//') and "." are skipped. ".." means parent. Every other component is normal. A normal component is nonempty, is not "." or "..", and contains no b'/' and no 0u8. Component-sequence inputs carry `requires wf_path(p)`: no component contains b'/' or 0u8. canonical(p) means every component is normal, and the root is always canonical. Byte paths are split on b'/' by a frozen split(s) defined on s.drop_last(). The named semantics: RESOLVE_BENEATH rejects an escaping '..' (returns None). RESOLVE_IN_ROOT clamps '..' at the root, and absolute symlink targets restart at the root. The symlink hop budget is fixed at 8 (Linux uses 40), and running out is ELOOP = None.
- Constant time. Secret values exist only behind a frozen `mod ct` with private fields; Rust privacy rejects direct access and construction (E0616, checked). Its pub fns are the constant-time instruction set, trusted and branch-free inside, each with an ensures on the closed view. The leakage trace is a `ct::Leak` struct with a private Ghost<Seq<Ev>> log that only the module's fns can extend. It records public observations only: Ev::Load(public index) and Ev::Declassify. 'Constant time' means the final log equals the old log plus a frozen spec function of public inputs (lengths) only. Straight-line problems instead use the syntactic discipline `BANNED: if, match, while, loop, for, &&, ||`. check.py strips comments and matches these as word-bounded tokens everywhere outside spec regions, so `forall` is not hit, but learner proof blocks and helper lemmas are scanned too. The whole `mod ct` block, bodies included, sits inside one spec region.
- Field arithmetic: p = 2^255 - 19 in five u64 limbs of radix 2^51 ([u64; 5]). val(l) = l[0] + l[1]*2^51 + l[2]*2^102 + l[3]*2^153 + l[4]*2^204. Every weight and p is a `#[verifier::inline] spec fn` returning a `0x…int` literal. A plain (non-inline) spec fn constant makes `x * w()` nonlinear for Z3, and the proofs fail. Congruence is stated as `val(r) % p() == (expr) % p()`. The canonical form is `val(r) == val(h) % p()` with all limbs < 2^51. Every requires/ensures states its limb bounds explicitly; the bounds are part of the frozen spec, as in dalek's comments. Wide products are computed in u128. No floats. The named subset is the curve25519-dalek backend/serial/u64/field.rs functions sub (bias plus weak reduce), mul, and to_bytes (the q computation and final carry only), plus RFC 7748 §5 cswap and clamping.
- Rights and policies are u64 bitmasks. A set of rights is a mask, and subset(x, y) is `x & !y == 0`. Facts about bits use by (bit_vector), with widths fixed in the spec. Landlock is reduced to ABI v1: the 13 filesystem rights (EXECUTE = bit 0 … MAKE_SYM = bit 12, names frozen in a comment), LANDLOCK_RULE_PATH_BENEATH rules only, and a handled-access mask per layer (unhandled rights are always allowed). Layers are ANDed. Capsicum is reduced to cap_rights_limit(2) on one u64 rights word.
- Parsers take an attacker-controlled `&[u8]` and return Option. Every spec states both directions: Some ⇒ the bytes are exactly the frozen encoding, and None ⇒ no valid encoding exists at that point. This rules out `None // always`. Out-of-bounds reads are already verification errors in Verus, so a parser problem is about trusting no length field, canonicality and the exact Some/None boundary, and the bounds check must be written without usize overflow. DER is the X.690 subset: definite lengths n < 65536 (short form, 0x81 n, 0x82 hi lo), the minimal form only, and single-byte tags (low 5 bits != 31). The heartbeat is the RFC 6520 subset: type(1) | payload_length(2, BE) | payload | padding (at least 16 bytes); response padding is frozen to 16 zero bytes (real padding is random).
- Fixed small instances: SFI region 2^16 bytes (the general 2^k version is noted only); scalar 32 bytes; 5 limbs; anti-replay window 64 bits (RFC 4303 §3.4.3, seq 0 never valid); classic BPF scratch memory M[16] and seccomp_data of 16 u32 words (64 bytes), BPF_MAXINSNS 4096, no backward jumps.
- Noninterference compares two runs. Memories are spec_fn(nat) -> int. Labels are a Seq<bool> of high variables, and a variable outside the label table counts as High (conservative). The statement is: low-equivalent inputs (agreeing on every low variable) give low-equivalent outputs, and a well-typed low expression evaluates equally in both.

| ID | Title | Tier | Time | Was |
|---|---|---|---|---|
| E123 | Constant-time select | easy | 1-3 min |  |
| E124 | SFI address masking | easy | 2-3 min |  |
| E125 | Split a wide limb at bit 51 | easy | 2-3 min |  |
| M179 | Constant-time conditional swap | medium | 5-10 min |  |
| M180 | Constant-time compare, specified by its trace | medium | 15-20 min |  |
| M181 | Oblivious table lookup | medium | 10-15 min |  |
| M182 | Field subtraction with bias and weak reduction | medium | 10-15 min |  |
| M183 | X25519 scalar clamping | medium | 15-20 min |  |
| M184 | Heartbeat echo that trusts no length field | medium | 10-15 min |  |
| M185 | Canonical DER length | medium | 10-20 min |  |
| M186 | RESOLVE_BENEATH path normalisation | medium | 15-20 min |  |
| M187 | Resolve a byte path inside the root | medium | 15-20 min |  |
| M188 | Landlock rule check | medium | 15-20 min |  |
| M189 | Landlock policies only restrict | medium | 15-20 min |  |
| M190 | Capsicum rights only shrink | medium | 10-15 min |  |
| H101 | Field multiplication in radix 2^51 | hard | 1-2 h |  |
| H102 | Canonical field representative | hard | 45-90 min |  |
| H103 | Symlink resolution that never escapes the root | hard | 1-2 h |  |
| H104 | Seccomp classic-BPF filter verifier | hard | 1-1.5 h |  |
| H105 | DER SEQUENCE children stay inside their parent | hard | 1-2 h |  |
| H106 | Noninterference for a while-free language | hard | 45-75 min |  |

#### E123 · Constant-time select

`ct_select_mask` · easy · 1-3 min

- **Spec:** fn ct_select(mask: u64, a: u64, b: u64) -> (r: u64) requires mask == 0 || mask == u64::MAX; ensures r == if mask == u64::MAX { a } else { b }. BANNED: if, match. The intended body is the mask idiom (a & mask) | (b & !mask), and its proof is one bit_vector assert per mask value.
- **Constructs:** by (bit_vector) on a mask identity, BANNED branching keywords, constant-time select idiom
- **Notes:** Verified to fail without bit_vector (p12_noauto.rs). The GOAL explains why a branch on a secret leaks timing. It is the warm-up for cswap and the oblivious table lookup.

#### E124 · SFI address masking

`sfi_mask_64k` · easy · 2-3 min

- **Spec:** fn sandbox_addr(base: u64, a: u64) -> (r: u64) requires base & 0xFFFF == 0, base <= 0xFFFF_FFFF_FFFF_0000; ensures base <= r < base + 0x10000 (as int), and (base <= a < base + 0x10000) ==> r == a. This is Wahbe-style software fault isolation, which masks the address instead of bounds-checking it: r = base | (a & 0xFFFF). BANNED: if, match.
- **Constructs:** bit_vector with requires, sandbox region invariant (in-region, and identity on in-region addresses)
- **Notes:** Fixed 64 KiB region, as in NaCl-style SFI. The general 2^k region is feasible (p13_sfi.rs) but only adds shift plumbing. The second ensures rules out returning the constant `base`.

#### E125 · Split a wide limb at bit 51

`split_limb_51` · easy · 2-3 min

- **Spec:** fn split51(x: u128) -> (r: (u64, u64)) requires x < 2^115; ensures r.0 < 2^51 and x == r.0 + r.1 * 2^51 (as int). BANNED: /, %. Use & 0x7ffffffffffff and >> 51, as in the dalek carry chain.
- **Constructs:** u128 bit_vector with requires, & and >> instead of % and /, radix-2^51 limbs
- **Notes:** The ban is needed: with exec / and %, linear arithmetic proves it with no proof. Verified form: `assert(lo < 2^51 && hi < 2^64 && x == lo + hi * 2^51) by (bit_vector) requires lo == x & m, hi == x >> 51, x < 2^115;` (p19_split.rs). This split lemma is the key that unlocks fe_sub_reduce (where its u64 version alone makes the carry congruence automatic), fe_freeze and fe_mul's u128 carry chain.

#### M179 · Constant-time conditional swap

`ct_cswap_field_elements` · medium · 5-10 min

- **Spec:** fn ct_cswap(swap: u64, a: &mut [u64; 5], b: &mut [u64; 5]) requires swap <= 1; ensures swap == 1 ==> final(a)@ == old(b)@ && final(b)@ == old(a)@, and swap == 0 ==> final(a)@ == old(a)@ && final(b)@ == old(b)@. This is RFC 7748 cswap (dalek conditional_swap): mask = 0u64.wrapping_sub(swap), t = mask & (a[i] ^ b[i]), a[i] ^= t, b[i] ^= t. BANNED: if, match, while, loop, for, &&, ||.
- **Constructs:** wrapping_sub mask from a bit, XOR-swap under a mask with bit_vector, &mut arrays with old/final and =~=, syntactic constant-time discipline
- **Notes:** Straight-line over the 5 limbs, because loops are banned. One bit_vector lemma (masked XOR-swap, for mask 0 and MAX) is called per limb; the learner copies limbs into ghost locals first (bit_vector rejects old()). The ban on `&&`/`||` also covers learner proof code, so the bit_vector lemma states each direction separately. The spec rules out a no-op (fails swap == 1) and an unconditional swap (fails swap == 0). A multiply-select a*(1-s) + b*s also passes and is also branch-free. The GOAL asks for the mask idiom and explains why. It differs from ct_select: two outputs, &mut arrays, and the mask derived from a bit.

#### M180 · Constant-time compare, specified by its trace

`ct_compare_leak_trace` · medium · 15-20 min

- **Spec:** A frozen `mod ct` provides SecretBytes (closed view Seq<u8>, public len()), SecretU8, Leak (private ghost log of Ev::Load(nat) | Ev::Declassify), load(i, leak) (appends Load(i)), xor, or, zero, and declassify_is_zero(x, leak) (appends Declassify, returns x@ == 0). The learner writes fn ct_eq(a: &SecretBytes, b: &SecretBytes, leak: &mut Leak) -> (r: bool) requires a@.len() == b@.len(); ensures r == (a@ == b@) && final(leak).log() == old(leak).log() + ct_eq_trace(a@.len()).push(Ev::Declassify). The frozen ct_eq_trace(n) is Load(0), Load(0), …, Load(n-1), Load(n-1): a function of the public length only. An early-exit memcmp cannot satisfy the log clause.
- **Constructs:** secret types behind module privacy, ghost leakage log, OR-of-XOR accumulator invariant with bit_vector, subrange equality invariant, =~= on logs
- **Notes:** The whole `mod ct`, bodies included, goes in one spec region. Its bodies are the trusted model and are branch-free. Feasibility verified end to end (p14_cteq.rs, 17 verified at rlimit 5). Invariant: (acc@ == 0) <==> a@.subrange(0,i) == b@.subrange(0,i), plus log == old + ct_eq_trace(i). It needs a subrange(0,0) =~= assert at entry. Secret values give no exec bool except through declassify_is_zero, so an early exit needs several Declassify events, and the trace forbids that. Trivial r = true also fails.

#### M181 · Oblivious table lookup

`ct_table_lookup` · medium · 10-15 min

- **Spec:** A frozen `mod ct` provides SecretU64 (closed view u64), a secret index SecretIdx (closed view u64), zero(), eq_mask(i: u64, s: &SecretIdx) -> SecretU64 (view == if i == s@ { u64::MAX } else { 0 }), and_pub(m: &SecretU64, x: u64) (view m@ & x) and or(x, y) (view x@ | y@). The learner writes fn ct_lookup(table: &Vec<u64>, idx: &SecretIdx) -> (r: SecretU64) requires idx@ < table.len(); ensures r@ == table[idx@]. The secret index cannot be read, so only a full masked scan works. This models dalek LookupTable::select and the cache-timing defense.
- **Constructs:** secret index type (memory access pattern as leakage), mask-and-OR accumulation, loop invariant with a case split on idx@ < i, bit_vector select facts (MAX & x == x, 0 & x == 0, x | 0 == x)
- **Notes:** No trace is needed: privacy makes any secret-dependent address impossible, and correctness then forces a full scan (the GOAL says so). Invariant: acc@ == if idx@ < i { table[idx@] } else { 0 }. Author trap for the frozen eq_mask body: d = i ^ s; nd = 0u64.wrapping_sub(d); ((d | nd) >> 63).wrapping_sub(1). wrapping_sub's result is not visible inside bit_vector, so the author bridges with the int fact nd == 2^64 - d (review/r13d.rs, verified). Use u64, not usize, for indices inside `mod ct`.

#### M182 · Field subtraction with bias and weak reduction

`fe_sub_reduce` · medium · 10-15 min

- **Spec:** fn fe_sub(a: &[u64; 5], b: &[u64; 5]) -> (r: [u64; 5]) requires every limb of a and b < 2^54; ensures r[0] < 2^51 + 19*2^13, r[i] < 2^51 + 2^13 for i in 1..5, and val(r) % p() == (val(*a) - val(*b)) % p(), with p = 2^255 - 19 and val the radix-2^51 value. This is dalek FieldElement51::sub. To avoid u64 underflow it adds 16p as limb constants (16(2^51-19) on limb 0, 16(2^51-1) on limbs 1-4) before subtracting. It then applies the weak reduction reduce: c_i = t_i >> 51, low 51 bits kept, c_i added to limb i+1, and 19*c_4 added to limb 0 (since 2^255 ≡ 19 mod p).
- **Constructs:** u64 underflow avoidance with bias constants, u64 bit_vector split lemma (>> and & as / and %), carry chain, linear val with inline literal weights, lemma_mod_multiples_vanish with a variable multiple
- **Notes:** Merged from the draft's fe_sub and fe_carry_reduce. Bias alone verifies with no proof (review/r02_fesub.rs), and the reduction alone is done once a split lemma is called per limb (review/r04_reduce_splits.rs); neither is a medium on its own. Combined, splits alone exceed the rlimit. Verified solution path at rlimit 5 (review/r11_subreduce2.rs): split lemma on each t_i, then assert val(t) == val(a) - val(b) + 16p and val(r) == val(t) - c4*p, then lemma_mod_multiples_vanish(16 - c4, val(a) - val(b), p()). Wrong solutions to test: wrapping_sub without bias (congruence fails), bias without reduction (bounds fail), dropping 19*c4 (congruence fails), bias 16(2^51-1) on limb 0 (val off by 16*18).

#### M183 · X25519 scalar clamping

`x25519_scalar_clamp` · medium · 15-20 min

- **Spec:** fn clamp(k: &mut [u8; 32]) ensures final(k)@[0] == old(k)@[0] & 248, final(k)@[31] == (old(k)@[31] & 127) | 64, bytes 1..=30 unchanged, le(final(k)@) % 8 == 0 and 2^254 <= le(final(k)@) < 2^255. Here le is the frozen little-endian value le(s) = if s.len() == 0 { 0 } else { s[0] + 256*le(s.drop_first()) }. This is RFC 7748 §5 decodeScalar25519.
- **Constructs:** &mut [u8; 32] with a@, recursive LE value spec, two induction lemmas (le < 256^len; le split at the last byte), by (compute) for 256^31, bit_vector for the byte masks
- **Notes:** Fully verified (review/r09_clamp.rs, 8 verified): le_bound (one recursive call), le_last (recursive call, s.drop_first().drop_last() =~= s.drop_last().drop_first(), one nonlinear_arith step), pow256(31) == 2^248 by (compute), and bit_vector for x0 % 8 == 0 and 64 <= x31 <= 127. Trap: old() is not allowed inside bit_vector, so copy the old bytes into ghost locals. The byte-level ensures follow from the 2-line body. A body that only sets bit 254 fails the % 8 clause; one that forgets & 127 fails the upper bound.

#### M184 · Heartbeat echo that trusts no length field

`heartbeat_bounded_echo` · medium · 10-15 min

- **Spec:** Frozen RFC 6520 subset: a record rec: &[u8] is type(1) | payload_length(2, big-endian) | payload | padding. well_formed(rec) holds iff rec.len() >= 19, rec[0] == 1 (request), and 3 + plen + 16 <= rec.len(), where plen = rec[1]*256 + rec[2]. response(rec) = [2, rec[1], rec[2]] + rec[3 .. 3+plen] + 16 zero bytes. fn heartbeat_response(rec: &[u8]) -> (r: Option<Vec<u8>>) ensures (r is Some <==> well_formed(rec@)) and r is Some ==> r->Some_0@ == response(rec@). A malformed request is silently discarded (None), as the RFC requires.
- **Constructs:** attacker length field vs actual record length, overflow-safe check (n > rec.len() - 19 after rec.len() >= 19), copy loop with a subrange invariant, Seq concatenation and Seq::new with =~=
- **Notes:** Heartbleed (CVE-2014-0160) was exactly a copy of plen bytes without checking plen against the record length. In Verus that version is rejected because rec[3+i] goes out of bounds. A version that checks against the wrong bound fails the <==> clause. Verified (review/r08_hb.rs, 3 verified). Padding is frozen to zeros here; real padding is random, and the GOAL says so. This is the parser that copies; the DER problems are the ones about canonicality.

#### M185 · Canonical DER length

`der_length_canonical` · medium · 10-20 min

- **Spec:** Frozen spec der_len(n) for n < 65536: [n] if n < 128, [0x81, n] if n < 256, else [0x82, n / 256, n % 256] (X.690 minimal definite form). fn parse_der_len(buf: &[u8], off: usize) -> (r: Option<(usize, usize)>) ensures: r is Some((n, k)) ==> n < 65536, off + k <= buf.len(), buf@.subrange(off, off + k) == der_len(n); r is None ==> for every n < 65536, der_len(n) is not a prefix of buf@.subrange(off, buf.len()) (and off > buf.len() gives None). Non-minimal forms (0x81 0x05, 0x82 0x00 0x80) and the indefinite 0x80 are rejected.
- **Constructs:** bounds checks on an attacker-controlled offset, case analysis on the first byte, completeness proof by assert forall over n, Seq subrange equality
- **Notes:** Probed (review/r05_der.rs): every Some branch verifies automatically; both None branches fail and need the assert-forall case analysis (e.g. 0x81 b with b < 0x80 matches no der_len(n)). The None direction is what rules out 'always None'. The minimality checks are the security point (signature malleability, BIP66-style).

#### M186 · RESOLVE_BENEATH path normalisation

`path_resolve_beneath` · medium · 15-20 min

- **Spec:** fn resolve_beneath(p: &Vec<Vec<u8>>) -> (r: Option<Vec<Vec<u8>>>) requires wf_path(p.deep_view()) (no component contains b'/' or 0u8). beneath(ps) is the frozen fold: ''/'.' skip, '..' pops, and '..' on an empty stack gives None. depth(ps) counts +1 for normal, -1 for '..', 0 otherwise. Ensures: r is None <==> exists k <= p.len() with depth(p.deep_view().take(k)) < 0; r is Some ==> r->Some_0.deep_view() =~= beneath(p.deep_view())->Some_0, canonical(that result), and its length == depth(p.deep_view()).
- **Constructs:** Vec<Vec<u8>> stack with push(clone)/pop and deep_view, exec component classification (== on Vec<u8>), fold invariant on take(i), lemma linking the fold to the declarative depth condition
- **Notes:** This is openat2 RESOLVE_BENEATH (reject, not clamp). The wf_path precondition was missing in the draft: without it a component containing '/' is neither skip, '..' nor normal, and canonical(result) is false. The canonical-result lemma alone verifies with one recursive call (p16_rec.rs). The work is in the exec loop and the depth <-> None link (a minimal-prefix argument). The spec rules out 'always None' and 'return the input'.

#### M187 · Resolve a byte path inside the root

`path_in_root_bytes` · medium · 15-20 min

- **Spec:** fn resolve_in_root(root: &Vec<Vec<u8>>, path: &[u8]) -> (r: Vec<Vec<u8>>) requires canonical(root.deep_view()). Ensures r.deep_view() == in_root(root.deep_view(), split(path@)) and root.deep_view() is a prefix of r.deep_view(). Here split is the frozen splitter on b'/' (defined on s.drop_last()) and in_root is the frozen RESOLVE_IN_ROOT fold, where '..' clamps at the root. The learner scans the bytes once, building the current component and applying the step at each '/' and at the end.
- **Constructs:** byte scan with a partial-component buffer, invariant relating split(path.take(i)) to (stack, current), clamped '..', root-prefix (never-escapes) lemma
- **Notes:** Reshaped twice. The proof-only 'IN_ROOT never escapes' lemma verifies with one recursive call (p17_inroot.rs), so the problem is this exec version, which keeps that lemma as a sub-step. The reviewer dropped the draft's canonical(r) clause and its no-NUL precondition: canonicality needs a separate induction over split, which pushes it past 20 min, and canonicality is already taught by path_resolve_beneath. The SKELETON gives the invariant shape: stack == in_root(root, split(s).drop_last()), cur == split(s).last(). The distinct lesson against path_resolve_beneath is byte splitting plus clamp semantics.

#### M188 · Landlock rule check

`landlock_access_check` · medium · 15-20 min

- **Spec:** Frozen: struct Rule { path: Vec<Vec<u8>>, access: u64 } with a spec view, and spec granted(rules, p) = OR of access over the rules whose path is a component-prefix of p (fold on drop_last). Landlock ABI v1: 13 filesystem right bits and PATH_BENEATH rules. fn landlock_allowed(handled: u64, rules: &Vec<Rule>, p: &Vec<Vec<u8>>, req: u64) -> (r: bool) ensures r == (req & handled & !granted(rules_view, p.deep_view()) == 0).
- **Constructs:** nested loops (rules × components) with an exec component-prefix check, OR-accumulator invariant over a fold, bitmask subset test, Vec of structs holding Vec<Vec<u8>>
- **Notes:** The prefix check is component-wise, so '/home/al' is not a prefix of '/home/alice'; the GOAL names this bug class. Unhandled rights are always allowed, as in real Landlock. Wrong solutions to test: string prefix on the joined bytes, ignoring handled, AND instead of OR.

#### M189 · Landlock policies only restrict

`landlock_restrict_only` · medium · 15-20 min

- **Spec:** On the frozen Landlock model (the granted fold; allowed_layer(l, p, req) = req & l.handled & !granted(l.rules, p) == 0; allowed(layers, p, req) = AND over layers), prove three proof fns. (a) Inheritance: is_prefix(q, p) ==> subset(granted(rules, q), granted(rules, p)), so access granted on a directory holds beneath it. (b) Inserting a rule at any index i never revokes access in that layer. (c) Stacking a layer never grants: allowed(layers.push(l), p, req) ==> allowed(layers, p, req).
- **Constructs:** induction over rule sequences, Seq prefix transitivity via =~= on subranges, bit_vector OR-monotonicity and base case, insert-at-index reasoning
- **Notes:** (a) verified at rlimit 5 (p18_landlock.rs, reviewer re-run). It needs about 8 statements; a bare recursive call fails. (c) alone is near-automatic but is kept because it is the no-escalation theorem. (b) needs an induction relating granted(rules.insert(i, r)) to granted(rules) | (maybe r.access). It shares the model with landlock_access_check, but it teaches metatheory rather than an exec checker.

#### M190 · Capsicum rights only shrink

`capsicum_rights_only_shrink` · medium · 10-15 min

- **Spec:** struct CapFd { fd: u32, rights: u64, max: Ghost<u64> } with closed getters rights() and max(). The learner writes the body of the frozen #[verifier::type_invariant] spec fn inv(self) and the methods. new(fd, r) gives rights() == max() == r. limit(&mut self, mask) gives final rights == old rights & mask, with max unchanged (cap_rights_limit). derive(&self, mask) -> CapFd has the same max and rights == self.rights() & mask. allows(&self, req) -> (b: bool) ensures b == (req & !self.rights() == 0) && (b ==> req & !self.max() == 0): no amplification beyond the original grant.
- **Constructs:** #[verifier::type_invariant], use_type_invariant, Ghost field, bit_vector subset preservation, &mut self with final
- **Notes:** Re-verified (review/r07_cap_esp.rs). Trap: bit_vector cannot mention self.rights, so copy the fields into ghost locals first. An invariant of `true` makes the second clause of allows unprovable, so the spec forces the real invariant rights & !max == 0. It differs from the Landlock problems in its construct (a type invariant on a mutable handle) and its property (no sequence of calls gains rights).

#### H101 · Field multiplication in radix 2^51

`fe_mul_radix51` · hard · 1-2 h

- **Spec:** fn fe_mul(a: &[u64; 5], b: &[u64; 5]) -> (r: [u64; 5]) requires every limb of a and b < 2^54; ensures every limb of r < 2^52 and val(r) % p() == (val(*a) * val(*b)) % p(), with p = 2^255 - 19. Model: dalek FieldElement51::mul. Five u128 accumulators hold the cross terms, and terms of weight 2^(255+51j) are folded in as 19*a_i*b_k. Then a u128 carry chain runs, the top carry times 19 goes into limb 0, and one extra carry moves from limb 0 to limb 1.
- **Constructs:** u128 wide products, nonlinear bounds, row-by-row polynomial expansion with nonlinear_arith, congruence folding 2^255 ≡ 19, u128 carry chain with bit_vector splits
- **Milestones:**
  1. row_i: (x * w_i) * val(b) == Σ_j (x * b_j) * w_{i+j} for i = 0..4 (by nonlinear_arith on literal weights), hence val(a) * val(b) == Σ_{k=0..8} c_k * w_k with c_k = Σ_{i+j=k} a_i b_j
  2. fold: Σ_{k<9} c_k w_k == rhs + (c5 + c6 w1 + c7 w2 + c8 w3) * p() where rhs = (c0+19c5) + (c1+19c6) w1 + (c2+19c7) w2 + (c3+19c8) w3 + c4 w4, so the two are congruent mod p (lemma_mod_multiples_vanish)
  3. bounds: limbs < 2^54 ==> each product < 2^108 and each 19-scaled product < 2^113, so every accumulator < 2^116 < 2^128 (no u128 overflow; one nonlinear_arith bound lemma per product shape)
  4. carry: the u128 carry chain (split_limb_51 on each accumulator) plus 19*carry4 and the extra limb-0 carry gives limbs < 2^52 and changes the value by a multiple of p
- **Notes:** Solution path: compute acc0..acc4 in u128, prove acc-value ≡ val(a)val(b) via milestones 1-2, then a carry chain as in fe_sub_reduce but on u128. Feasibility: the row lemmas verify at rlimit 5 (p10_mul5.rs), and so does the fold milestone (review/r12_fold.rs). The u128 carry chain reuses the verified split pattern; it was not probed end to end. A direct 5x5 (or even 2x2) nonlinear_arith with a variable radix exceeds the rlimit, and integer_ring is unavailable, so the SKELETON must prescribe the row-lemma route. Weights w1..w8 are inline int literals. The reviewer raised the input bound from 2^52 to 2^54 to match dalek's documented mul precondition, which also lets fe_sub_reduce outputs feed fe_mul. Recheck the accumulator bound arithmetic when authoring (dalek states < 2^54 inputs give accumulators < 2^128).

#### H102 · Canonical field representative

`fe_freeze_canonical` · hard · 45-90 min

- **Spec:** fn fe_freeze(h: &[u64; 5]) -> (r: [u64; 5]) requires h[0] < 2^51 + 19*2^13 and h[i] < 2^51 + 2^13 for i in 1..5 (exactly fe_sub_reduce's output bounds); ensures every limb of r < 2^51 and val(r) == val(*h) % p(), so r is the unique representative in [0, p). This models the first half of dalek to_bytes: q = (h0 + 19) >> 51, then q = (h_i + q) >> 51 along the limbs, then h0 += 19q, a carry chain, and the bit above 2^255 masked off. BANNED: if, match (branch-free, because q depends on secret data).
- **Constructs:** carry chain computing a quotient, two-sided bounds val(h) < 2p, branch-free conditional subtraction, bit_vector splits, exact equality with % p
- **Milestones:**
  1. val(h) < 2 * p() from the limb bounds (linear)
  2. the q-chain yields q == (val(h) + 19) / 2^255, and q is 0 or 1
  3. q == 1 <==> val(h) >= p()
  4. after adding 19q, carrying and masking the top bit, val(r) == val(h) - q * p() and every limb < 2^51; conclude with lemma_small_mod-style reasoning that this equals val(h) % p()
- **Notes:** Probed: the bare dalek body with a split lemma on all 10 intermediate values exceeds the rlimit (review/r14_freeze.rs), so the milestones carry real weight. Solution path: prove milestone 2 by five explicit split steps (no loop), relating each partial q to the partial value plus 19, then combine. The ban on `if` also covers learner proof code (check.py scans helper lemmas too), so the case split on q is written with ==> or two helper lemmas. Wrong solutions to test: returning h (fails when val(h) >= p), and a conditional subtraction of p written with if (banned).

#### H103 · Symlink resolution that never escapes the root

`symlink_resolve_in_root` · hard · 1-2 h

- **Spec:** Frozen model: enum Node { Dir, File, Link(Seq<Seq<u8>>, bool /*absolute*/) } and a filesystem fs: Map<Seq<Seq<u8>>, Node>, given in exec as a Vec of entries with a frozen exec lookup. The spec resolve(fs, root, cur, rest, hops) has decreases (hops, rest.len()). Its steps: ''/'.' skip; '..' clamps at the root; a normal component c looks up cur.push(c). Absent gives None (ENOENT). A Link with hops == 0 gives None (ELOOP). A Link otherwise restarts with cur' = (absolute ? root : cur), rest' = target + rest.drop_first() and hops - 1. A File followed by more components gives None. fn resolve_in_root(fs, root, path: &Vec<Vec<u8>>) -> Option<Vec<Vec<u8>>> requires wf_fs (every link target's components contain no '/' or NUL), canonical(root) and wf_path(path). It ensures the result equals resolve(fs, root, root, path, 8), and when Some, the result has root as a prefix and is canonical.
- **Constructs:** worklist loop with lexicographic decreases (hops, rest length), remaining-computation loop invariant (spec(state) == spec(initial)), Map-backed model behind a frozen exec lookup, prefix-preservation lemma over a nested recursion
- **Milestones:**
  1. never_escapes: has_root_prefix(cur) && canonical(cur) && wf_path(rest) ==> every Some result of resolve(fs, root, cur, rest, h) has the root prefix and is canonical (induction mirroring resolve's cases)
  2. unfold: one-step equation resolve(fs, root, cur, rest, h) == resolve(fs, root, cur', rest', h') for each case, used in the loop body
  3. wf_fs && wf_path(rest) ==> wf_path(target + rest.drop_first())
- **Notes:** Solution path: keep the remaining components in a Vec in reverse order (so the front pops cheaply). The loop invariant is resolve(state) == resolve(initial), and each iteration applies milestone 2. Lexicographic loop decreases is verified (p20_misc2.rs). This is RESOLVE_IN_ROOT with the hop budget cut from 40 to 8. The frozen lookup body sits in a spec region. The point: malicious links such as '../../../etc' or '/etc' stay inside the root. The reviewer added the wf_path(path) precondition (needed for the canonical clause).

#### H104 · Seccomp classic-BPF filter verifier

`seccomp_bpf_filter_verifier` · hard · 1-1.5 h

- **Spec:** Frozen subset of classic BPF as used by seccomp: #[derive(Clone, Copy)] enum Insn { LdAbs(u32), LdMem(u32), St(u32), AndK(u32), Jeq { k: u32, jt: u8, jf: u8 }, Ja(u32), Ret(u32) }. The spec run(prog, data: Seq<u32> /*16 words = 64-byte seccomp_data*/, pc, a, mem: Seq<u32> /*M[16]*/, fuel) -> Option<u32> returns None on any fault (pc out of range, k unaligned or >= 64, mem index >= 16) or when the fuel runs out. The spec wf(prog) requires 1 <= len <= 4096, the last insn is Ret, every LdAbs k has k % 4 == 0 && k < 64, every LdMem/St k < 16, and every jump target pc + 1 + off < len. The learner writes fn check_filter(prog: &Vec<Insn>) -> (r: bool) ensures r == wf(prog@), and proves proof fn halts(prog, data, mem) requires wf(prog), data.len() == 16, mem.len() == 16, ensures run(prog, data, 0, 0, mem, prog.len()) is Some.
- **Constructs:** exec checker loop over an enum Vec with overflow-safe jump arithmetic, interpreter spec with fuel, soundness theorem (checked ==> never faults and halts within len steps), induction on len - pc with fuel >= len - pc
- **Milestones:**
  1. check loop invariant: r-so-far <==> every insn below i satisfies the per-insn condition; at the end, also last-is-Ret
  2. step_ok: wf(prog) && pc < len ==> the instruction at pc does not fault, and either returns or moves to a pc' > pc (forward-only jumps)
  3. halts_from: wf(prog) && pc < len && fuel >= len - pc ==> run(prog, data, pc, a, mem, fuel) is Some (induction on len - pc)
- **Notes:** Solution path: milestone 1 for the exec part, milestones 2-3 for soundness; halts is halts_from at pc 0. Modeled on Linux bpf_check_classic / seccomp_check_filter (forward jumps, bounded aligned loads). The fuel bound makes 'halts' a bounded safety fact (no fault within len steps), not liveness. The read-before-write check on M[] is left out: memory starts zeroed in the model, and the GOAL says so. 'Always false' fails r == wf. Jump arithmetic must be done in u64 (pc + 1 + k overflows u32/usize on 32-bit thinking).

#### H105 · DER SEQUENCE children stay inside their parent

`der_sequence_children` · hard · 1-2 h

- **Spec:** Frozen: der_len(n) as in the medium, and the recursive spec decomp(buf: Seq<u8>, s: int, e: int, cs: Seq<(u8, usize, usize)>) that pins every child to its position. If cs is empty, then s == e. Otherwise, with (tag, vs, ve) = cs[0]: s < e, buf[s] == tag with tag & 31 != 31, the header bytes buf[s+1 .. vs] == der_len(ve - vs), vs <= ve <= e, and decomp(buf, ve, e, cs.drop_first()). fn parse_children(buf: &[u8], start: usize, end: usize) -> (r: Option<Vec<(u8, usize, usize)>>) requires start <= end <= buf.len(); ensures r is Some ==> decomp(buf@, start, end, r->Some_0@), and r is None ==> no cs satisfies decomp(buf@, start, end, cs).
- **Constructs:** header parsing inside a parent window (the bound is end, not buf.len()), consumed-prefix loop invariant, prefix-freeness and uniqueness of DER headers, exists/forall completeness proof
- **Milestones:**
  1. der_len_prefix_free: der_len(n) and der_len(m) both prefixes of s ==> n == m
  2. head_unique: decomp(buf, s, e, cs) && cs.len() > 0 ==> cs[0] is determined by the bytes at s (tag, value range)
  3. loop invariant: decomp(buf, start, end, parsed + rest) <==> decomp(buf, pos, end, rest) for the children parsed so far (append lemma for decomp)
- **Notes:** Bug class: a nested length that exceeds the outer length (reading past the parent while still inside buf). The window bound end, not buf.len(), is what the proof must use. The reviewer replaced the draft's concatenation-based valid_decomp: it did not pin value ranges to their positions (a range pointing at identical bytes elsewhere in buf satisfied it), so it did not express 'inside the parent'. It differs from topic 14's flat TLV in nesting, canonical form and uniqueness. Solution path: loop over pos with the medium's header logic bounded by end; the None branches use milestones 1-2 to refute any decomposition.

#### H106 · Noninterference for a while-free language

`noninterference_while_free` · hard · 45-75 min

- **Spec:** Frozen: enum Exp { Lit(u64), Var(usize), Add(Box<Exp>, Box<Exp>), Lt(Box<Exp>, Box<Exp>) } and enum Cmd { Skip, Assign(usize, Exp), Seq(Box<Cmd>, Box<Cmd>), If(Exp, Box<Cmd>, Box<Cmd>) }. eval(e, m) and run(c, m) work over memories spec_fn(nat) -> int, and hi: Seq<bool> marks the high variables (out of range = high). The Volpano–Smith typing wt(hi, pc, c): Assign(x, e) is ok iff x is high or (!pc && !high(e)); If(e, c1, c2) is ok iff both branches are ok under pc || high(e). The learner writes fn typecheck(hi: &Vec<bool>, c: &Cmd) -> (r: bool) ensures r == wt(hi@, false, *c), and proves proof fn noninterference(hi, c, m1, m2) requires wt(hi, false, c), low_eq(hi, m1, m2), ensures low_eq(hi, run(c, m1), run(c, m2)).
- **Constructs:** exec recursion over Box ASTs with decreases, structural induction proofs, a confinement lemma (implicit flows), two-run relational statement, spec_fn memories with pointwise update
- **Milestones:**
  1. expr_ni: !high(e) && low_eq(m1, m2) ==> eval(e, m1) == eval(e, m2)
  2. confinement: wt(hi, true, c) ==> every low x has run(c, m)(x) == m(x)
  3. main induction on c; the If case with a high guard uses confinement on both runs, which may take different branches
- **Notes:** Replaces a dropped medium (expression-level NI plus checker, too automatic with two recursive calls), which is milestone 1 here. Being while-free keeps run total without fuel, and the GOAL names the subset. Wrong checker to test: ignoring pc in Assign, which must fail on the implicit flow `if h { l := 1 }`. Dafny 15 H079 and Lean 16 state the same theorem (Dafny with While and fuel), so this is a candidate for a shared Rnn.

**Features checked at the pin:**

| Feature | OK | Evidence |
|---|---|---|
| Rust module privacy enforces the secret-type / leak-log discipline (re-verified by reviewer) | yes | review/r06_priv.rs: `x.v == 0` on ct::SecretU8 and `leak.log = Ghost(..)` from outside `mod ct` give `error[E0616]: field `v` of struct `ct::SecretU8` is private` and `error[E0616]: field `log` of struct `ct::Leak` is private`. A nested `mod ct { use vstd::prelude::*; ... }` inside verus! compiles. |
| Ghost<Seq<Ev>> field in an exec struct, extended via &mut self in module fns; closed spec getters; enum equality in ensures | yes | p01_ct.rs `pub struct Leak { log: Ghost<Seq<Ev>> }`, `leak.log = Ghost(leak.log@.push(Ev::Load(i as nat)))`, ensures `final(leak).log() == old(leak).log().push(..)`: 15 verified |
| Constant-time compare feasibility (OR of XORs + trace spec), at the strict rlimit | yes | p14_cteq.rs re-run by reviewer at --rlimit 5: 17 verified, 0 errors |
| by (bit_vector) mask select / or-xor-zero / wrapping_sub mask from a literal bit | yes | p01_ct.rs `assert(mask == u64::MAX ==> (a & mask) \| (b & !mask) == a) by (bit_vector);`, `(acc \| (x ^ y)) == 0 <==> (acc == 0 && x == y)` on u8; p12_noauto.rs shows these fail without bit_vector |
| wrapping_sub results inside bit_vector (oblivious eq_mask for ct_table_lookup) | yes | review/r13c.rs: `assert(nd == sub(0u64, d))` after `let nd = 0u64.wrapping_sub(d)` FAILS (the wrapping_sub spec does not reach bit_vector). Working bridge in review/r13d.rs: the int fact `d != 0 ==> nd as int == 0x10000000000000000 - d as int` (automatic), then `assert((d >= 0x8000000000000000u64 \|\| nd >= 0x8000000000000000u64) ==> (d \| nd) >> 63 == 1u64) by (bit_vector)`, so eq_mask(i, s) == if i == s {u64::MAX} else {0}: 4 verified. Use u64 indices, not usize. |
| bit_vector cannot mention struct fields or old(); copy them to ghost locals first | yes | review/r07_cap_esp.rs with `self.rights` inside by (bit_vector): `error: unsupported for bit-vector: expression conversion UnaryOpr(Field(...))`. review/r09_clamp.rs with `old(k)@[0]` inside: `error: `old` is not supported in `bit_vector` assert`. Both verify after `let ghost o = self.rights;` / `let o0 = old(k)@[0];` in the proof block. |
| bit_vector on u128 relating & and >> to % and /, and the split identity without / or % | yes | p19_split.rs `assert(lo < 0x8000000000000 && hi < 0x10000000000000000 && x == lo + hi * 0x8000000000000) by (bit_vector) requires lo == x & 0x7ffffffffffff, hi == x >> 51, x < 2^115;` verified |
| bit_vector with variable shift amounts (anti-replay window), re-verified by reviewer | yes | review/r07_cap_esp.rs: `((b << d) >> k) & 1 == (b >> ((k - d) as u64)) & 1` requires d<64,k<64,k>=d; `((b << d) >> k) & 1 == 0` requires k<d; `((b \| (1u64 << k)) >> j) & 1 == 1 <==> (((b >> j) & 1 == 1) \|\| j == k)`: all verified (12 verified in file). The shift amount must be cast `(k - d) as u64`. |
| Arbitrary-size int literals for 2^153 … 2^408 and p | yes | `spec fn w3() -> int { 0x200000000000000000000000000000000000000int }` up to w8 = 2^408 (review/r12_fold.rs) compile. Without the `int` suffix: `error: integer out of range number too large to fit in target type` |
| #[verifier::inline] spec constants keep limb reasoning linear | yes | p15_inline.rs (inline w1..w5, p) verified; the same with plain spec fns (p08_reduce.rs) fails `assert(val(r) == val(a) - c4 * p())` |
| Tier honesty: fe_sub with bias constants alone | **no** | review/r02_fesub.rs: the bare body `r[i] = (a[i] + 16(2^51-19 or 2^51-1)) - b[i]` with ensures `val(r) % p() == (val(*a) - val(*b)) % p()` and limbs < 2^56 verifies with NO proof (1 verified). Standalone fe_sub is too automatic for a medium, so it is merged with the weak reduction (dalek's sub calls reduce). |
| Tier honesty: weak reduction (carry chain) | yes | review/r03_reduce_noproof.rs: bare carry chain (bounds assumed) fails `val(r) % p() == val(a) % p()`. review/r04_reduce_splits.rs: with only a 1-line bit_vector split lemma called on each limb it verifies (3 verified), so the draft's per-limb asserts and mod lemma were unnecessary. review/r10_subreduce.rs (bias + reduce, splits only) exceeds rlimit 10. review/r11_subreduce2.rs adds `assert(val(t) == val(*a) - val(*b) + 16 * p()); assert(val(r) == val(t) - c4 * p()); lemma_mod_multiples_vanish(16 - c4, ..)` and verifies at --rlimit 5. |
| vstd::arithmetic::div_mod lemmas for congruences mod p | yes | `use vstd::arithmetic::div_mod::*;` lemma_mod_multiples_vanish(16 - c4, val(a) - val(b), p()) in review/r11_subreduce2.rs; lemma_mod_multiples_vanish(k, rhs, p()) in review/r12_fold.rs |
| 5x5 limb product expansion (row lemmas), at the strict rlimit | yes | p10_mul5.rs re-run by reviewer at --rlimit 5: 11 verified, 0 errors (row0..row4 by (nonlinear_arith) on literal weights + distributivity) |
| fe_mul fold step 2^255 ≡ 19 over 9 coefficients | yes | review/r12_fold.rs at --rlimit 5: `assert(Σ_{k<9} c_k*w_k == rhs + k*p())` with k = c5 + c6*w1 + c7*w2 + c8*w3 and rhs the 5 folded coefficients, then `lemma_mod_multiples_vanish(k, rhs, p())`: 1 verified |
| by (integer_ring) | **no** | review/r01_ring.rs: `error: unknown prover name for assert-by (supported provers: 'compute_only', 'compute', 'bit_vector', and 'nonlinear_arith')` |
| Tier honesty: fe_freeze not automatic | yes | review/r14_freeze.rs: dalek q-chain + 19q + carry chain with a split lemma on all 10 intermediate values, no other proof: `Resource limit (rlimit) exceeded` at rlimit 10, so the milestones are needed |
| [u64; 5] arrays, &mut [u8; 32]; X25519 clamp full solution | yes | review/r09_clamp.rs: recursive le(s) = s[0] + 256*le(s.drop_first()), lemmas le_bound (1 recursive call) and le_last (recursive call + one nonlinear_arith step + 2 =~=), `assert(pow256(31) == 2^248) by (compute)`, and two bit_vector byte facts: 8 verified, including `le % 8 == 0` and `2^254 <= le < 2^255` |
| Tier honesty: DER length parser | yes | review/r05_der.rs: with the bare body, every Some branch (including `der_len(hi*256+lo)` for 0x82) is proved automatically, and both None branches (`forall n < 65536 ==> !is_prefix(der_len(n), ..)`) fail, so the completeness proof is the real content |
| Heartbeat echo (slice length field, copy loop, Seq concat) | yes | review/r08_hb.rs: `if n > rec.len() - 19 { return None; }` after `rec.len() < 19` check, copy loop with invariant `v@ == seq![2u8, rec@[1], rec@[2]] + rec@.subrange(3, 3 + i)`, padding loop with Seq::new: 3 verified, ensures `r is Some <==> well_formed(rec@)` and exact response |
| #[verifier::type_invariant] + use_type_invariant on a rights struct (re-verified) | yes | review/r07_cap_esp.rs: CapFd { fd: u32, rights: u64, max: Ghost<u64> }, `#[verifier::type_invariant] spec fn inv(self) -> bool { self.rights & !self.max@ == 0 }`, new/limit/allows with `proof { use_type_invariant(&*self); }` and bit_vector on ghost copies: verified |
| Box enum AST: spec recursion, structural-induction proof fn, exec recursion with decreases e | yes | p16_rec.rs `fn is_low(e: &Exp, hi: &Vec<bool>) -> (r: bool) ensures r == !high(*e, hi@) decreases e`: verified (4 verified at --rlimit 5, reviewer re-run) |
| #[derive(Clone, Copy)] enum in Vec, `let i = prog[pc]; match i {..}` | yes | p11_misc.rs fetch(prog: &Vec<Insn>, pc) verified |
| Vec<Vec<u8>> path stacks: push(c.clone()), pop, deep_view(), exec == on Vec<u8> | yes | p21_view.rs `p.deep_view()[0] =~= p[0]@` (with == it fails, so use =~=); p20_misc2.rs `fn veq(a: &Vec<u8>, b: &Vec<u8>) -> (r: bool) ensures r == (a@ == b@) { a == b }` verified |
| Seq<Seq<u8>> fold specs on drop_last, Map<Seq<Seq<u8>>, _>, Option results with ->Some_0 | yes | p16_rec.rs beneath/step + canon lemma; p11_misc.rs fs_ok over Map<Seq<Seq<u8>>, u8>; `r->Some_0` in ensures |
| Slices &[u8] with overflow-safe bounds check | yes | p11_misc.rs read_u16_be: `if buf.len() >= 2 && off <= buf.len() - 2` with ensures `r is Some <==> off as int + 2 <= buf.len()` verified |
| Lexicographic loop decreases (hop budget, remaining components) | yes | p20_misc2.rs `while h > 0 \|\| r > 0 decreases h, r,` verified |
| spec_fn(nat) -> int memories with pointwise update | yes | p20_misc2.rs `spec fn upd(m: spec_fn(nat) -> int, x: nat, v: int) -> spec_fn(nat) -> int { \|y: nat\| if y == x { v } else { m(y) } }` + lemma verified |
| Tier honesty: IN_ROOT never-escapes lemma (proof-only) | **no** | p17_inroot.rs: one recursive call proves prefix + canonical, so as a proof-only medium it was reshaped into the byte-path exec problem |
| Tier honesty: Landlock inheritance lemma, at the strict rlimit | yes | p18_landlock.rs re-run by reviewer at --rlimit 5: the real proof `inherit` (recursive call, =~= on subranges, bit_vector OR step, bit_vector base `0u64 & !0u64 == 0`) passes; the only error is the intentionally bare `inherit_try` (postcondition not satisfied) |
| Tier honesty: warm-ups not automatic | yes | p12_noauto.rs: ct_select, split51 and sfi with bare bodies all fail their postconditions (3 errors) |
| BANNED token matching (check.py banned_hits) | yes | tools/check.py:296-310: comments and spec regions are blanked; word-ending names get `(?<![\w'])name(?![\w'])`, so `for` does not hit `forall`; symbol names (`&&`, `\|\|`, `/`, `%`) match anywhere else, including learner proof blocks, helper lemmas and `\|\| expr` closures |

**Open questions for the topic pilot:**

- Confirm that `./check --freeze verus` and the stub check accept a spec region holding a whole `mod ct { … }` with pub fn bodies and `use vstd::prelude::*` inside it, and that guide_sync's 'no restated spec declaration' rule does not trip on a guide that defines its own small secret module.
- BANNED symbol tokens (`&&`, `||`, `/`, `%`) and keywords (`if`, `for`) are matched in all learner code outside spec regions, including proof blocks and helper lemmas (tools/check.py banned_hits; comments are stripped and `for` does not hit `forall`). For cswap and fe_freeze this forces implication-style proofs. Confirm this strictness is wanted, or add an exec-only ban mode.
- Overlap boundaries to confirm with the coordinator. (1) The cBPF verifier vs Verus 14's 'packet filters' (if 14 plans a BPF-style filter interpreter, 14 should keep evaluation and 15 the static-check soundness). (2) The cBPF verifier vs Dafny 15's 'bytecode VM with a verifier' and Lean 16's bytecode-verifier soundness. (3) fe_* vs Verus 02's Montgomery/Barrett and 128-bit multiply. (4) der_* vs 14's flat TLV. (5) ESP anti-replay vs 14's sliding windows. The Verus 14 catalog file is still a stub, so these could not be checked.
- Make noninterference_while_free a shared Rnn with Dafny 15 H079 and Lean 16? The Dafny version includes While with fuel; aligning would mean adding While (and fuel) here or dropping it there.
- fe_mul end-to-end feasibility: rows (p10_mul5.rs) and fold (review/r12_fold.rs) pass at rlimit 5, but the u128 accumulator bounds and carry chain were not prototyped. Calibrate while authoring and split into more lemmas if the main body hits rlimit 5. Also re-derive the accumulator bound from dalek's comments for the chosen < 2^54 input bound.
- Easy count is 4 against a target of 3. The SFI mask is the only sandboxing warm-up, and split_limb_51 is now the key lemma for three field problems, so none was cut.

<details><summary>Reviewer's changes to the draft</summary>

- Merged fe_sub_with_bias and fe_carry_reduce into one medium, fe_sub_reduce (dalek's real sub = 16p bias + weak reduce). Probe review/r02_fesub.rs showed bias-only fe_sub verifies with no proof at all. review/r04_reduce_splits.rs showed the reduction becomes automatic once a 1-line split lemma is called per limb, contradicting the draft's claim that per-limb asserts and a mod lemma were needed. The merged version needs 3 proof lines plus the split lemma and passes at rlimit 5 (review/r11_subreduce2.rs).
- Added medium heartbeat_bounded_echo (RFC 6520 / Heartbleed): a copy driven by an attacker length field, with an exact Some/None boundary. It fills the brief's 'bounds-checked parser' slot with the canonical real bug and restores 12 mediums after the merge. Verified end to end (review/r08_hb.rs).
- path_resolve_beneath: added `requires wf_path(p)`. Without it, a component containing '/' or NUL is neither skip, '..' nor normal, and the canonical(result) ensures is false.
- path_in_root_bytes: dropped the canonical(r) ensures and the no-NUL precondition, keeping exact equality with the fold and the root-prefix (no-escape) clause. Canonicality needs an extra induction over split, which pushes it past the medium band, and canonicality is already taught by path_resolve_beneath.
- der_sequence_children: replaced the concatenation-based valid_decomp with a recursive decomp that pins each child's value range to its position. The draft's definition let ranges point at identical bytes elsewhere in buf, so it did not express 'children stay inside their parent'. Also fixed the type mismatch (Seq<(u8, int, int)> vs the Vec<(u8, usize, usize)> view).
- esp_anti_replay_window: new() now ensures wf(). With a learner-written wf and no such clause, nothing ruled out wf == false. The acceptance clauses were restated over int with seq <= top made explicit.
- fe_mul_radix51: input bound raised to 2^54 (dalek's documented mul precondition), so fe_sub_reduce outputs and other < 2^54 values feed it. Milestone 2 now states the verified fold identity exactly, milestone 3's bounds were updated, and the rows and fold were re-verified at the strict rlimit 5.
- fe_freeze_canonical: confirmed hard. The bare body with split lemmas exceeds the rlimit (review/r14_freeze.rs). Requires now reference fe_sub_reduce's bounds. Added the note that BANNED `if` also covers learner proof code.
- ct_cswap_field_elements: retimed 10-15 to 5-10 min (one bit_vector lemma called per limb). Noted that a multiply-select also passes and that bit_vector rejects old().
- ct_table_lookup: indices switched from usize to u64 (SecretIdx). Recorded the author trap that wrapping_sub's result is invisible to bit_vector, with the verified bridge (review/r13d.rs).
- x25519_scalar_clamp: the numeric clauses were unprobed in the draft. Now fully verified (review/r09_clamp.rs), and the old()-in-bit_vector trap is recorded.
- der_length_canonical: retimed 15-20 to 10-20 min. Probe review/r05_der.rs shows all Some branches are automatic and only the None completeness needs work.
- capsicum_rights_only_shrink: re-verified, with the trap recorded that bit_vector cannot mention struct fields.
- split_limb_51 notes: it is now the key lemma for fe_sub_reduce, fe_freeze and fe_mul.
- features_checked: re-verified integer_ring (unavailable), module privacy, the ESP shift/set-bit lemmas, the type invariant, and p10/p14/p16/p18 at rlimit 5 (p18's only failure is the intentional bare probe). Added entries for the fe_sub automation, the reduce automation, the fold lemma, freeze non-automation, the DER tier, heartbeat, clamp, the wrapping_sub/bit_vector bridge, and the bit_vector restrictions on fields and old(). The carry-chain entry now says the split lemma alone suffices.
- Open questions: resolved the `for` vs `forall` question by reading check.py (word-bounded, no hit) and replaced it with the stricter fact that bans apply to proof code too. Added the Verus 14 packet-filter and sliding-window overlap risk (that catalog is still a stub) and the shared-Rnn question for noninterference.
- Reviewer probes are in /private/tmp/claude-501/-Users-psixyzt-code-learn-fv-mini-ex/ddbeac06-29d7-4ce7-87d4-522fbd965e93/scratchpad/catalog/verus_15/review/ (r01-r14). No repository file was modified.

</details>
