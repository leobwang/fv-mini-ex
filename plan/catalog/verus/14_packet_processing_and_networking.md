# Verus 14 · Packet processing and networking

Catalog section for `verus/medium|hard/14_packet_processing_and_networking/` (warm-ups in `verus/easy/`). Part of `plan/BUILD_SPEC.md`; index and change log in [`../verus.md`](../verus.md). Source: catalog run, reviewed.

## Topic conventions

**Topic conventions** (written by the topic pilot, BUILD_SPEC §8.1; pilot E120–E122, M167)

- **Shared spec names (copy the text exactly).** `spec fn oc_add(a: int, b: int) -> int { if a + b > 0xFFFF { a + b - 0xFFFF } else { a + b } }` (E120). `spec fn be16(b: Seq<u8>, i: int) -> int { b[i] * 256 + b[i + 1] }` (E122). `spec fn seq_lt(a: int, b: int) -> bool { 0 < (b - a) % 0x1_0000_0000 < 0x8000_0000 }` (E121). Byte-buffer checksums use M167's `word_at(b: Seq<u8>, k: int)` (zero-pads an odd last byte with `if 2 * k + 1 < b.len() { b[2 * k + 1] as int } else { 0 }`) and `ocsum_words(b, k)` (`decreases k`, `if k <= 0 { 0 } else { oc_add(ocsum_words(b, k - 1), word_at(b, k - 1)) }`). Word-sequence problems (M168, H093) use the catalog's `ocsum(s: Seq<u16>)` (a `drop_last` fold of the same `oc_add`) and `sum`. Literals are always `0xFFFF`, `0x1_0000_0000` and `0x8000_0000`. Spec arithmetic is over `int`, with `as int` in the ensures.
- **The catalog differs from what was built (coordinator to fix):** E121's exercise is `fn seq_diff(a: u32, b: u32) -> (r: i32) ensures (r - (b - a)) % 0x1_0000_0000 == 0, r > 0 <==> seq_lt(a as int, b as int)`, not a bool `seq_lt`, and its header says 2-3 min. Later problems reuse the spec `seq_lt`. The exec bool form `let d = b.wrapping_sub(a); 0 < d && d < 0x8000_0000` verifies with no proof.
- **Exec idioms that later problems repeat.**
  - Bounds test: `buf.len() >= k && off <= buf.len() - k`, with the length test on the left of `&&`.
  - Field read: `(buf[off] as u16) * 256 + buf[off + 1] as u16`. Widen first, then `* 256 +`. Never `<< 8 |` unless there is a bit_vector bridge.
  - Step-2 word loop: `invariant n == b.len(), n <= 0xFFFF, i % 2 == 0, i <= n + 1, acc <= 0xFFFF, acc == ocsum_words(b@, i as int / 2)`, with `decreases n + 1 - i`.
  - Accumulator and carry: accumulate in `u32` and fold the carry with `if s > 0xFFFF { s - 0xFFFF } else { s }`.
  - Final complement: `let a = acc as u16; assert(!a == 0xFFFFu16 - a) by (bit_vector); !a`.
- **Channel, time and leakage model.** Not piloted yet: follow the catalog's Modeling rules word for word. The receiver channel is a frozen `requires` over a ghost `sent: Seq<u8>`. Absolute sequence numbers are ghost `nat` with `seq == abs % 0x1_0000_0000`. Time is `u64` with `requires now >= self.last`. The topic has no crash model and no leakage model.
- **File layout.**
  - Paths: `verus/easy/E###_slug/` and `verus/medium|hard/14_packet_processing_and_networking/M###_slug/`.
  - Header: `// ID | Title | time | constructs`. The GOAL names the RFC and gives a "Subset:" sentence. When a problem introduces a shared spec fn, the GOAL ends with "X is this topic's …; later problems reuse it".
  - Then the 3-line GUIDE block, which reads "Entries R1–Rn and worked combination W1", or "R1–Rn: one per construct" when there is no W.
  - Then `use vstd::prelude::*;` (the only import), `verus! {`, `/* SKELETON · fn_name … */`, `// BEGIN SPEC` (spec fns plus the exec signature) `// END SPEC`, the stub `0 // TODO` / `None // TODO`, `} // verus!`, and the HINTS block H1–H3, where H3 is near-literal code.
  - solution.rs is problem.rs with the body filled in and `// WHY:` comments. Problem spec fns are plain `spec fn`; guide spec fns are `pub open spec fn`.
  - The cheatsheet links `ANNOTATION_EFFECTS.md` as `../../` from easy and `../../../` from medium/hard.
- **SKELETON.** Numbered steps, each with its entry refs right-aligned (`R1`, `R3`). Write loop invariants as a two-column list: the clause on the left, why it is needed on the right. End with `Checkpoints (try them on a copy with tools/check-file <copy>). Without X: "<error>" on <clause>, and "<error>".` All of M167's checkpoints reproduced exactly. Fixes for later problems:
  - When a checkpoint drops a loop invariant, also mention the extra note "while loop: not all errors may have been reported; rerun with a higher value for --multiple-errors".
  - When an exercise checkpoint shows more errors than the matching guide `off` row (M167 R2: the acc invariant fails as well), add one line in the cheatsheet saying so.
  - The M167 SKELETON could be copied clause by clause, so the learner only had to read and never had to discover anything (solved in 1 run, about 10 min). From M168 on, state each invariant's fact in words with its entry ref, and leave the literal clauses to H2/H3.
- **The guide never uses the problem's objects.** No `oc_add`, `be16`, `word_at`, `ocsum_words`, `seq_lt`, 16-bit fields or sequence numbers in R or W entries. Placeholders used so far:
  - E120: `mod_add` (mod 251) on `u8`, widened to `u16`.
  - E121: `u16`/`i16` words, with `i32` as the wider type, and a two's-complement field decode.
  - E122: the last byte of a buffer, a 4-byte field (`k = 4`, an IPv4 address) and a 12-bit VLAN ID.
  - M167: `pair_at`, `msum` (pair sums mod 1000), `mod_add` (mod 1000) and `bsum` (one byte at a time).
  - Later checksum guides use sums mod a small constant. Sequence guides use mod-2^16 counters. Parsers use other fields. Do not redefine `mod_add` with a third modulus: choose a new name.
- **Measured facts (checked on Verus).**
  - A non-recursive spec fn unfolds automatically and evaluates on constants. A recursive fold unfolds only one level, so its range (`acc <= 0xFFFF`) needs its own invariant or an induction.
  - A narrowing cast never reports overflow. If the value may not fit, the result is unknown, the ensures fails, and Verus prints the note "recommendation not met: value may be out of range of the target type". The same holds for `u32 as i32`.
  - Fix for a value that may not fit: subtract in `i64`, then cast. Or assert `d >= 0x8000_0000 ==> (d as i32) == d - 0x1_0000_0000` by (bit_vector).
  - Compile errors that stop Verus before verification:
    - `0x1_0000_0000` in a `u32` expression: "integer literal out of range U(32)".
    - `buf[off] * 256` in `u8`: "integer literal out of range U(8)".
    - `ocsum_words(b@, i / 2)` with `i: usize`: E0308. Write `i as int / 2`.
  - `&`, `>>`, `<<`, `|` and `!` have no arithmetic meaning without `by (bit_vector)`. `!a == 0xFFFFu16 - a` holds only at `u16` width; it is false on `u32`.
  - `decreases n - i` fails for an odd `n`.
  - Each `usize` overflow check is printed twice (for 32-bit and for 64-bit).
- **Tree notation to explain in "Reading the verifier output".**
  - `index(b, i)` is `b[i]`, and `length(b)` is `b.len()`.
  - `clip(u32, x)` is `x as u32`, and `tmp%` is an operand computed earlier.
  - `old(buf).view().index(k)` is `buf@[k]`, and `X.len%returns_clause_autospec()` is `X.len()`.
  - Hex literals print in decimal (`4294967296`).
- **Recurring traps for the Traps sections.**
  - `a < b` across wraparound gives the wrong answer.
  - `off + k <= len` is the CVE overflow pattern.
  - `len - k` without a length test first underflows.
  - The boundary is part of the spec: `> 0xFFFF` not `>=`, `<=` not `<`, and `d < 0x8000_0000` not `<=`.
  - Subtract `0xFFFF`, not `0x10000`.
  - Reading `b[i + 1]` on the odd last byte is out of bounds.
  - Facts from before a loop are lost inside it unless restated (loop isolation).
  - A passing probe `assert` stays a known fact for the lines after it, so run probes one at a time.


**Scope:** Exec packet-processing code over byte buffers and the safety facts it must keep: bounds-checked header parsing (Ethernet/802.1Q/IPv4/UDP, TCP options, QUIC varints, DNS names), one's-complement checksums and their incremental update, mod-2^32 sequence-number windows and receivers, rule and route tables (first-match filters, longest-prefix match, learning switch, NAPT tables), stateful-firewall traces, and traffic shaping and scheduling counters (token bucket, DRR). Boundaries: generic varint/marshalling/CRC encodings belong to Verus 10; 24-bit RDMA PSN arithmetic and credits to Verus 18; order-entry throttles to Verus 20; virtqueue and NIC descriptor rings to Verus 21; hash-map internals to Verus 06. Protocol-level state-machine proofs (Go-Back-N, full TCP state machine) are Dafny 12, and liveness is Lean 14.

**Libraries and features:** vstd::prelude (Seq, Set, Map, Vec and slice views, Option, Ghost/Tracked params, ghost struct fields), `by (bit_vector)` with variable shift amounts on u8/u16/u32/u64, `vstd::bits::lemma_u32_shr_is_div`, `vstd::arithmetic::power2::pow2`, `by (nonlinear_arith)`, wrapping_sub/wrapping_add/saturating_sub/checked_mul specs, `#[verifier::type_invariant]` + `use_type_invariant`, lexicographic `decreases` on spec fns and while loops, Seq::flatten / map_values / remove / update / subrange / drop_first / drop_last, reveal_with_fuel. No state-machine macros, no atomics, no HashMap (HashMapWithView probed and available but deliberately unused).

**Modeling rules** (every problem in this topic states these):

- A packet is a byte buffer (`&[u8]` or `Vec<u8>`, view `Seq<u8>`). Multi-byte fields are big-endian, and the spec defines them arithmetically (`be16(b,i) = b[i]*256 + b[i+1]`, `be32` likewise), never through exec shifts. Exec code may use shifts and masks and bridge them with `by (bit_vector)`.
- Every problem names its standard subset in the GOAL, and the frozen spec encodes exactly that subset: RFC number, which fields are read, which options or codes exist, and what is out of scope (e.g. 'Ethernet II + at most one 802.1Q tag, no QinQ'; 'IPv4 without options in checksum problems'; 'DNS RFC 1035 labels + backward-only compression pointers, no EDNS'). Where the subset is stricter than the RFC, the GOAL says so in plain words.
- Parsers are total: malformed or short input gives `None`/`false` and never panics. Specs pin the result exactly (`r == spec(b@)`), so `None` <==> the frozen spec says invalid, and `Some(x)` ==> x equals the spec decoding.
- One's-complement arithmetic is the frozen spec `oc_add(a,b) = if a+b > 0xFFFF { a+b-0xFFFF } else { a+b }` over int. `ocsum` is the left fold of `oc_add` (from 0, via drop_last) over a `Seq<u16>`. A header or segment is valid iff `ocsum(words) == 0xFFFF`. Checksum problems use a fixed 20-byte (10-word) IPv4 header with IHL = 5 (checksum at word 5, source address at words 6-7) and the RFC 793 TCP pseudo-header layout (src words 0-1, dst words 2-3, zero+protocol word 4 == 6, TCP length word 5, TCP checksum at word 14).
- Sequence numbers are `u32`, specified in int mod 2^32 (`0x1_0000_0000`). Comparisons are valid only within half the space (2^31). Window and segment lengths are bounded in `requires` (e.g. `wnd, len < 2^30`). Absolute (unwrapped) sequence numbers exist only as ghost `nat` with `seq == abs % 2^32`.
- Receiver channel model (frozen in `requires`): segments may be lost, duplicated or reordered. They are never corrupted (each arriving `(seq, byte)` agrees with a frozen ghost sender stream `sent: Seq<u8>` at some absolute index), and never more than 2^31 away from `rcv_nxt` (the MSL assumption).
- Time is a `u64` integer cycle counter that never goes backwards (`requires now >= self.last`). Rates are integer tokens per cycle. No floats anywhere.
- Rule sets and tables are `Vec`s of small `Copy` structs. Their meaning (first match with an explicit default action, longest prefix with ties to the smallest index, one entry per key) is a frozen spec fn over the `Seq` view. Table uniqueness and injectivity are type invariants or frozen `well_formed` predicates.
- Stateful structs whose internal invariant the learner writes as a `#[verifier::type_invariant]` also ship a frozen constructor `fn new() -> Self` with an exact ensures (empty ghost state), so the invariant cannot be `false`; all public ensures are stated over frozen ghost/abstract state, never over the learner's invariant.
- Specs must rule out do-nothing implementations: receivers, replay windows and schedulers have ensures that force progress on good input (an in-window fresh packet is accepted; an in-window byte is stored or delivered; the contiguous run is fully delivered; the next packet does not fit), not only 'never bad'.
- Fixed small instances first: 64-bit anti-replay bitmap, receive window W = 8 slots, IPv4 header of 10 words, DNS message <= 512 bytes, fragment size given in 8-byte units. General sizes appear only as hard problems.
- Safety only: invariants, 'never' properties (never forward out of the ingress port, never accept a replay, never share an external port), round trips, conservation and arrival-curve bounds. No eventual-delivery claims. Termination of exec loops via `decreases` is required as usual.

| ID | Title | Tier | Time | Was |
|---|---|---|---|---|
| E120 | End-around carry | easy | 1-3 min |  |
| E121 | Serial-number comparison | easy | 1-3 min |  |
| E122 | Bounds-checked big-endian read | easy | 2-3 min |  |
| M167 | Internet checksum of a buffer | medium | 10-15 min |  |
| M168 | Why the checksum verifies | medium | 15-20 min |  |
| M169 | Ethernet/IPv4/UDP flow key | medium | 15-20 min |  |
| M170 | TCP options are well formed | medium | 10-15 min |  |
| M171 | QUIC variable-length integer | medium | 15-20 min |  |
| M172 | Segment acceptability and trim | medium | 10-15 min |  |
| M173 | First-match packet filter | medium | 10-15 min |  |
| M174 | Longest-prefix match | medium | 15-20 min |  |
| M175 | Removing a shadowed rule | medium | 15-20 min |  |
| M176 | Learning switch never reflects | medium | 15-20 min |  |
| M177 | Deficit round robin turn | medium | 15-20 min |  |
| M178 | Conntrack admits replies only after a handshake | medium | 15-20 min |  |
| H093 | NAT rewrite with incremental checksum | hard | 45-90 min |  |
| H094 | DHCP options encode/decode round trip | hard | 1-2 h |  |
| H095 | IPsec anti-replay window | hard | 45-90 min |  |
| H096 | Selective-repeat receiver with wraparound | hard | 1-2 h |  |
| H097 | IPv4 fragmentation and reassembly | hard | 1-2 h |  |
| H098 | NAPT translation table | hard | 45-90 min |  |
| H099 | DNS name decompression | hard | 1-2 h |  |
| H100 | Token bucket conformance | hard | 45-90 min |  |

#### E120 · End-around carry

`end_around_carry_add` · easy · 1-3 min

- **Spec:** Implement `fn oc_add_exec(a: u16, b: u16) -> (r: u16) ensures r as int == oc_add(a as int, b as int)`, with the frozen RFC 1071 one's-complement addition `spec fn oc_add(a: int, b: int) -> int { if a + b > 0xFFFF { a + b - 0xFFFF } else { a + b } }` (the carry out of bit 15 is added back in).
- **Constructs:** widening to u32 to avoid overflow, narrowing `as u16` known only when the value fits
- **Notes:** Introduces oc_add, the unit of every checksum problem. Trap: `a + b` in u16 overflows. Probed solution: 2 lines.

#### E121 · Serial-number comparison

`serial_number_less_than` · easy · 1-3 min

- **Spec:** Implement RFC 1982 serial-number comparison for 32-bit TCP sequence numbers: `fn seq_lt(a: u32, b: u32) -> (r: bool) ensures r == (0 < (b as int - a as int) % 0x1_0000_0000 < 0x8000_0000)`, i.e. b is ahead of a by less than half the sequence space, so seq_lt(0xFFFF_FFF0, 5) holds and seq_lt(5, 0xFFFF_FFF0) does not.
- **Constructs:** wrapping_sub and its mod-2^32 spec
- **Notes:** Introduces the mod-2^32 view used by the trim and receiver problems. Probed: `let d = b.wrapping_sub(a); 0 < d && d < 0x8000_0000` verifies automatically. Trap: `a < b` is wrong across wraparound. Boundary: Verus 18 does 24-bit RDMA PSNs with masking; this is plain 32-bit wrapping_sub.

#### E122 · Bounds-checked big-endian read

`bounds_checked_read_u16` · easy · 2-3 min, moved here from topic 15

- **Spec:** fn read_u16_be(buf: &[u8], off: usize) -> (r: Option<u16>) ensures (r is Some <==> off as int + 2 <= buf.len()), and r is Some ==> r->Some_0 == buf[off] * 256 + buf[off + 1] (as int). The offset is attacker-controlled, so the check must not overflow.
- **Constructs:** slices, Option with ->Some_0, overflow-safe bounds check (off <= len - 2 after len >= 2)
- **Notes:** Trap: `off + 2 <= buf.len()` overflows usize, the classic CVE pattern, and Verus reports it. Use *256 rather than << 8, so no bit_vector is needed. Warm-up for the heartbeat and DER problems.

#### M167 · Internet checksum of a buffer

`rfc1071_checksum` · medium · 10-15 min

- **Spec:** Implement `fn inet_checksum(b: &[u8]) -> (r: u16) requires b.len() <= 0xFFFF ensures r as int == 0xFFFF - ocsum_words(b@, (b.len() as int + 1) / 2)`. Frozen: `word_at(b, k) = b[2k]*256 + (if 2k+1 < b.len() { b[2k+1] } else { 0 })` (an odd trailing byte is padded with zero, RFC 1071) and `ocsum_words(b, k)` is the left fold of `oc_add` over words 0..k (recursive on k). The loop must step two bytes at a time.
- **Constructs:** step-2 while loop with decreases, recursive spec over a word count, odd-length case, u16 `!` related to `0xFFFF - x` by bit_vector
- **Notes:** Invariant shape: `acc == ocsum_words(b@, i/2) && acc <= 0xFFFF && i % 2 == 0`, the odd last byte handled after the loop or by a guarded read. Traps: reading b[i+1] when i+1 == len; accumulating in u16; using `!acc` without the bit_vector bridge.

#### M168 · Why the checksum verifies

`ones_complement_sum_facts` · medium · 15-20 min

- **Spec:** Over the frozen `oc_add`, `ocsum` (left fold over `Seq<u16>` via drop_last) and plain `sum` (same fold with +), prove: (a) `proof fn lemma_ocsum_facts(s)` ensures `0 <= ocsum(s) <= 0xFFFF`, `ocsum(s) % 0xFFFF == sum(s) % 0xFFFF`, and `ocsum(s) == 0 <==> forall i, s[i] == 0`; (b) `proof fn lemma_sum_update(s, k, v)` requires `0 <= k < s.len()` ensures `sum(s.update(k, v)) == sum(s) - s[k] + v`; (c) the main theorem for a 10-word IPv4 header with `s[0] != 0` (version/IHL word): with `c: u16` and `c == 0xFFFF - ocsum(s.update(5, 0))`, `ocsum(s.update(5, c)) == 0xFFFF`.
- **Constructs:** induction on Seq via drop_last, % by a literal constant, assert forall for the all-zero case, Seq::update vs drop_last, combining lemmas into a theorem
- **Notes:** Probed (reviewer): (c) with an empty body fails; draft probe: (a) with an empty body fails. Domain lesson: the +0/-0 corner. The valid value is 0xFFFF, not 0, and the theorem needs one nonzero word; without `s[0] != 0` the all-zero header is a counterexample (the card says why version 4 guarantees it). (b) needs a case split k == len-1 vs k < len-1 with `s.update(k,v).drop_last() =~= s.drop_last().update(k,v)`.

#### M169 · Ethernet/IPv4/UDP flow key

`ethernet_ipv4_udp_flow_key` · medium · 15-20 min

- **Spec:** Implement `fn parse_flow(b: &[u8]) -> (r: Option<FlowKey>) ensures r == parse_spec(b@)`. `FlowKey` is a Copy struct {vlan: Option<u16>, src_ip: u32, dst_ip: u32, src_port: u16, dst_port: u16, payload_off: usize, payload_len: usize}. The frozen `parse_spec` accepts exactly: Ethernet II (dst 6, src 6, ethertype) with at most one 802.1Q tag (ethertype 0x8100, VID = TCI % 4096, then the inner ethertype); ethertype 0x0800; IPv4 with version (byte / 16) == 4, IHL (byte % 16) >= 5, 4*IHL <= total_length, and L2 header length + total_length <= b.len(); not a fragment (flags/offset word: MF bit (word / 8192) % 2 == 0 and offset word % 8192 == 0); protocol 17; UDP length >= 8 and <= total_length - 4*IHL; payload_off = L2 + 4*IHL + 8 and payload_len = UDP length - 8. All other input gives None (IPv4 checksum not checked here; no QinQ, no IPv6, IPv4 options skipped via IHL).
- **Constructs:** Option of a struct, variable offsets (VLAN tag, IHL options skipped), bounds checks ordered before reads, field extraction (IHL nibble, MF bit, 13-bit offset, 12-bit VID) with masks bridged by bit_vector or written as / and %, be16/be32
- **Notes:** No loop. The work is getting every bound before its read in a ~30-line straight-line parser whose result must equal the spec on every input (both accept and reject). Resolved open question: the spec is arithmetic and the learner may use masks (bridged) or / %; the bookkeeping across two layouts (tagged / untagged) and the exact-equality ensures is the medium-level content. Trap: checking the UDP header against b.len() instead of total_length (trailing Ethernet padding must be ignored).

#### M170 · TCP options are well formed

`tcp_options_walk` · medium · 10-15 min

- **Spec:** Implement `fn options_ok(o: &[u8]) -> (r: bool) requires o.len() <= 40 ensures r == wf_opts(o@)`. The frozen recursive `spec fn wf_opts(s: Seq<u8>) -> bool decreases s.len()` encodes the RFC 9293 §3.1 options subset: empty is ok; kind 0 (EOL) ends the list successfully; kind 1 (NOP) is one byte, then continue; kind 2 (MSS) needs a length byte equal to 4 and 4 <= remaining bytes; any other kind needs a length byte L with 2 <= L <= remaining bytes, then continues after L bytes. A kind byte with no length byte after it (for kinds >= 2) is invalid.
- **Constructs:** recursive spec on a suffix (subrange), cursor loop that jumps by a data-dependent length, invariant `wf_opts(o@) == wf_opts(o@.subrange(i, n))`, decreases
- **Notes:** Traps: reading the length byte when only the kind byte remains; L = 0 or 1 would loop forever or misalign, and the spec rejects them; the subrange-of-subrange step needs `=~=`. The DHCP hard goes further (encode/decode, both round-trip directions); this one is validation only.

#### M171 · QUIC variable-length integer

`quic_varint_decode` · medium · 15-20 min

- **Spec:** Implement `fn decode_varint(b: &[u8]) -> (r: Option<(u64, usize)>) ensures r == varint_spec(b@)` and `r matches Some((v, n)) ==> v < pow2(8*n - 2)`. The frozen spec follows RFC 9000 §16: n = 2^(b[0] / 64) ∈ {1, 2, 4, 8}; the value is the big-endian integer of b[0..n] with b[0] replaced by b[0] % 64 (a recursive `be_value` over a subrange); the result is None if b is empty or b.len() < n.
- **Constructs:** two-bit length prefix via bit_vector (`b >> 6`, `b & 0x3F`) or / %, loop accumulating `v*256 + byte` with a pow2 bound invariant, Option<tuple> in ensures, overflow
- **Notes:** Overflow of `v * 256` needs the bound invariant `v < pow2(8*i - 2)` (by nonlinear_arith or pow2 lemmas). Boundary: Verus 10 does LEB128 (continuation bits); here the length is known up front from the prefix. Card note (corrected): `r->0.1` does not parse, but `(r->0).1` and `matches` both work.

#### M172 · Segment acceptability and trim

`segment_acceptability_and_trim` · medium · 10-15 min

- **Spec:** Implement RFC 9293 §3.10.7.4 receive-side checks: `fn check_segment(rcv_nxt: u32, wnd: u32, seq: u32, len: u32) -> (r: (bool, u32, u32)) requires wnd < 0x4000_0000, len < 0x4000_0000`. r.0 must equal the frozen four-case acceptability test: len == 0 && wnd == 0: seq == rcv_nxt; len == 0 && wnd > 0: in_wnd(rcv_nxt, wnd, seq); len > 0 && wnd == 0: false; len > 0 && wnd > 0: in_wnd(rcv_nxt, wnd, seq) || in_wnd(rcv_nxt, wnd, seq + len - 1), where `in_wnd(rn, w, s) = (s - rn) % 2^32 < w`. (r.1, r.2) = (skip, keep) ensures r.1 + r.2 <= len and `forall|k| 0 <= k < len ==> (r.1 <= k < r.1 + r.2 <==> in_wnd(rcv_nxt, wnd, seq + k))`.
- **Constructs:** wrapping_sub in two directions, mod-2^32 forall spec with #[trigger], tuple return, case split per RFC table, min via if
- **Notes:** Reshaped: the draft was trim only, which (reviewer probe) SMT proves with zero annotations once the 12-line case split is written; adding the RFC four-case acceptability table gives a second case analysis (zero window, zero-length probes/ACKs) and keeps the tier honest as a code-writing medium. Lesson: a segment may start before rcv_nxt (old retransmission overlapping new data, skip = (rcv_nxt - seq) mod 2^32) or after it, and `wnd, len < 2^30` is what keeps kept bytes contiguous. Note acceptability's second disjunct and trim's keep > 0 coincide only when wnd > 0; the card points this out.

#### M173 · First-match packet filter

`first_match_packet_filter` · medium · 10-15 min

- **Spec:** Implement `fn filter(rules: &Vec<Rule>, default: Action, p: Pkt) -> (r: Action)`. `Rule` is a Copy struct {proto: Option<u8> (None = any), src_net: u32, src_mask: u32, dport_lo: u16, dport_hi: u16, action: Action}, `Pkt` is {proto: u8, src: u32, dport: u16}, frozen `matches(r, p) = (r.proto is None || r.proto == Some(p.proto)) && (p.src & r.src_mask) == r.src_net && r.dport_lo <= p.dport <= r.dport_hi`, and `Action` is {Accept, Drop}. Ensures iptables-style first match: either exists i < rules.len() with matches(rules[i], p), no matches(rules[j], p) for j < i, and r == rules[i].action; or no rule matches and r == default.
- **Constructs:** Seq of structs in spec, Option field wildcard, exists/forall first-index spec, loop invariant 'no earlier rule matched', early return with witness
- **Notes:** Spec stated with exists + forall (not a recursive eval), so the invariant is the 'none before i' shape and the early return needs the witness `i` asserted. Mask matching is the same expression in exec and spec; prefix arithmetic belongs to the LPM problem, and the semantics-preservation proof to 'Removing a shadowed rule'.

#### M174 · Longest-prefix match

`longest_prefix_match` · medium · 15-20 min

- **Spec:** Implement `fn lpm(table: &Vec<Route>, a: u32) -> (r: Option<usize>) requires forall i, table[i].len <= 32`, where `Route` is {net: u32, len: u8, hop: u16} and the frozen `pmatch(a, n, l) = l == 0 || a as int / pow2(32 - l) == n as int / pow2(32 - l)` (CIDR as arithmetic). Ensures: `Some(i)` ==> i < table.len(), table[i] matches a, every matching j has len_j <= len_i, and every matching j with len_j == len_i has i <= j; `None` ==> no entry matches.
- **Constructs:** vstd::bits::lemma_u32_shr_is_div and pow2 (exec `>>` vs spec division), len == 0 special case (no shift by 32), argmax-with-tie-break loop invariant over a filtered set, Option<usize>
- **Notes:** Probed: `(a >> k) == (n >> k)` plus lemma_u32_shr_is_div on both a and n proves pmatch. Trap: the shift by 32 when len == 0 (overflow/precondition failure). Distinct from max-element because the candidate set is filtered and the order is (len desc, index asc): update only on strictly longer.

#### M175 · Removing a shadowed rule

`shadowed_rule_removal` · medium · 15-20 min

- **Spec:** With a frozen recursive first-match semantics `spec fn eval(rules: Seq<Rule>, d: Action, p: Pkt) -> Action decreases rules.len()` (rules[0] matches ? rules[0].action : eval(rules.drop_first(), d, p); empty gives d), `matches` over proto (Option wildcard), source-address range [src_lo, src_hi] and destination-port range [dp_lo, dp_hi], and a frozen syntactic `covers(a, b)` (a.proto is None or equals b.proto, and both of a's ranges contain b's), prove `proof fn lemma_remove_shadowed(rules: Seq<Rule>, d: Action, i: int, j: int) requires 0 <= i < j < rules.len(), covers(rules[i], rules[j]) ensures forall|p: Pkt| eval(rules.remove(j), d, p) == eval(rules, d, p)`.
- **Constructs:** induction over Seq with drop_first, Seq::remove index shifting (=~=), semantic equivalence lifted by assert forall, helper lemmas (covers ==> (matches b ==> matches a); removing a rule that does not match p preserves eval at p)
- **Notes:** Soundness of a firewall optimizer pass. Solution path: fix p; induct on i; at i == 0 either rules[0] matches (both sides return its action) or it does not, so by covers rules[j] does not match either and a second small induction (removing a rule that does not match p) finishes; for i > 0 use `rules.remove(j).drop_first() =~= rules.drop_first().remove(j-1)` (probed: automatic). Empty body fails (needs induction). Upper end of medium; the card's H3 gives the second lemma's statement.

#### M176 · Learning switch never reflects

`learning_switch` · medium · 15-20 min

- **Spec:** A frozen IEEE 802.1D learning-bridge subset (no aging, no STP, unbounded table): `struct Switch { macs: Vec<(u64, u8)> }`, frozen `well_formed(s)` (all MACs < 2^48, keys pairwise distinct) and frozen `spec fn lookup(s: Seq<(u64,u8)>, k: u64) -> Option<u8>` (recursive via drop_last). Implement `fn handle(&mut self, src: u64, dst: u64, in_port: u8) -> (r: Fwd) requires well_formed(old macs), src < 2^48, dst < 2^48`, Fwd = {Port(u8), Flood, Filter}, ensuring: well_formed(final macs); forall k, lookup(final, k) == if k == src { Some(in_port) } else { lookup(old, k) }; r == Port(q) iff lookup(final, dst) == Some(q) && q != in_port; r == Filter iff lookup(final, dst) == Some(in_port); r == Flood iff lookup(final, dst) is None. Hence r is never Port(in_port).
- **Constructs:** table well-formedness predicate (distinct keys), lookup spec over a Vec of pairs, find-then-set-or-push, Seq::update lemma under distinct keys, enum result with case spec
- **Notes:** Spec reshaped from a Map view to a frozen `lookup` (a Map built from a Seq of pairs needs `choose`, awkward on a card). Solution path: a find loop with 'not found ==> key absent' invariant; set in place (needs a lemma: under distinct keys, lookup after update at k's index) or push when absent (lookup of push is one unfolding). Learn before forwarding: a frame with src == dst is Filter, the 'never reflect' case. Distinctness matters: just pushing duplicates breaks well_formed.

#### M177 · Deficit round robin turn

`drr_scheduler_turn` · medium · 15-20 min

- **Spec:** Implement one queue's turn of Deficit Round Robin (Shreedhar-Varghese 1995): `fn serve_turn(q: &Vec<u32>, head: usize, deficit: u32, quantum: u32, Ghost(maxp): Ghost<int>) -> (r: (usize, u32))`. Requires every q[k] in [1, maxp], `deficit < maxp`, `maxp <= quantum <= 0x7FFF_FFFF`, `head <= q.len()`. With frozen `sum` over a subrange, ensures head <= r.0 <= q.len() (packets q[head..r.0] are sent, in order) and sum(q[head..r.0]) <= deficit + quantum always; if r.0 < q.len() then sum(q[head..r.0]) + r.1 == deficit + quantum and r.1 < q[r.0] (the next packet does not fit); if r.0 == q.len() then r.1 == 0 (empty-queue reset).
- **Constructs:** conservation invariant with a recursive subrange sum, 'next packet does not fit' exit condition, overflow bound from deficit < maxp <= quantum, ghost parameter
- **Notes:** Fixed: the draft did not bound what is sent when the queue empties, so returning q.len() with r.1 == 0 was always allowed (send everything regardless of quantum). Invariant: `sum(q[head..i]) + d == deficit + quantum` while serving; the sum-extend step needs a subrange/drop_last lemma. The reset to 0 on empty is the rule implementations most often drop. Distinct from the token bucket: per-turn conservation, not a rate over time.

#### M178 · Conntrack admits replies only after a handshake

`conntrack_handshake_safety` · medium · 15-20 min

- **Spec:** A frozen simplified nf_conntrack TCP tracker: states {New, SynSent, SynRecv, Established, Closed}, events {dir: Orig/Reply, kind: Syn/SynAck/Ack/Data/Rst}, a frozen `step(state, ev)` table (New --Orig Syn--> SynSent --Reply SynAck--> SynRecv --Orig Ack--> Established; any Rst --> Closed; Closed --Orig Syn--> SynSent; every other event leaves the state unchanged), `run(trace)` (left fold from New via drop_last), and `allow(state, ev)` (Reply Data allowed only in Established). Prove `proof fn lemma_reply_data_safe(t: Seq<Ev>, k: int) requires 0 <= k < t.len(), t[k] == (Reply, Data), allow(run(t.take(k)), t[k]) ensures exists|a, b, c| 0 <= a < b < c < k && t[a] == (Orig, Syn) && t[b] == (Reply, SynAck) && t[c] == (Orig, Ack)`.
- **Constructs:** trace induction with take/drop_last, strengthened invariant relating state to a seen-prefix predicate, existential witnesses carried through induction
- **Notes:** The SKELETON gives the invariant's shape: for each state, the handshake prefix it implies (SynSent ==> a Syn seen; SynRecv ==> Syn then SynAck; Established ==> all three in order). The learner proves it is preserved by step (a case split on the table) and applies it at k, carrying witnesses through `t.take(n+1).drop_last() =~= t.take(n)`. Safety only. Cross-language overlap with Dafny 12 is about a different object (protocol endpoint vs middlebox filter).

#### H093 · NAT rewrite with incremental checksum

`nat_incremental_checksum` · hard · 45-90 min

- **Spec:** Prove RFC 1624 eqn 3 and use it in a source-NAT rewrite. `fn incr_update(hc: u16, m: u16, m2: u16, Ghost(s): Ghost<Seq<u16>>, Ghost(c): Ghost<int>, Ghost(k): Ghost<int>) -> (r: u16)` requires 0 <= c, k < s.len(), c != k, ocsum(s) == 0xFFFF, s[c] == hc, s[k] == m, and exists j != c with s.update(k, m2)[j] != 0; it ensures ocsum(s.update(k, m2).update(c, r)) == 0xFFFF and r == 0xFFFF - oc_add(oc_add(0xFFFF - hc, 0xFFFF - m), m2) (O(1), no loop). Then `fn snat(ip_csum: u16, tcp_csum: u16, old_src: u32, new_src: u32, Ghost(iph): Ghost<Seq<u16>>, Ghost(seg): Ghost<Seq<u16>>) -> (r: (u16, u16))` with the frozen layouts (iph.len() == 10, iph[5] == ip_csum, iph[6..8] == old_src hi/lo words, iph[0] / 4096 == 4; seg = RFC 793 pseudo-header + TCP segment with seg[0..2] == old_src words, seg[4] == 6, seg[14] == tcp_csum, seg.len() >= 15) and both input checksums valid, ensures the header with words 6-7 replaced by new_src and word 5 by r.0, and the segment with words 0-1 replaced by new_src and word 14 by r.1, both have ocsum == 0xFFFF. The segment is ghost only, so exec cannot recompute its checksum.
- **Constructs:** ghost-only data forcing an incremental algorithm, residues mod 0xFFFF over a Seq fold, Seq::update sum lemma, the +0/-0 corner, bit_vector for `!`, chaining two updates through an intermediate valid state
- **Milestones:**
  1. proof fn lemma_valid_iff(s: Seq<u16>) ensures ocsum(s) == 0xFFFF <==> (sum(s) % 0xFFFF == 0 && exists|i| 0 <= i < s.len() && s[i] != 0)
  2. proof fn lemma_oc_add_residue(a: int, b: int) requires 0 <= a, b <= 0xFFFF ensures oc_add(a, b) % 0xFFFF == (a + b) % 0xFFFF, 0 <= oc_add(a, b) <= 0xFFFF
  3. proof fn lemma_one_word(s: Seq<u16>, c: int, k: int, m2: u16, r: u16): the incr_update postcondition as a pure lemma over int, before writing the exec fn
  4. proof fn lemma_snat_step(...): after the hi-word update the intermediate header is valid and still has a nonzero non-checksum word, so the lo-word update applies
- **Notes:** Probed (reviewer): lemma_one_word with an empty body fails. Resolved open question: lemma_ocsum_facts and lemma_sum_update ship PROVED in the stub (marked 'given: the content of Why the checksum verifies'), so the hard does not redo the medium; the learner's work is the residue algebra, the nonzero-word side condition, the exec fn with `!` bridged, and chaining four incr_update calls. Solution path: residues give sum(new) ≡ 0 mod 0xFFFF, the nonzero word (version 4, protocol 6) excludes all-zero, lemma_valid_iff closes. The guide shows RFC 1624's point (eqn 2 fails at -0) as a probe.

#### H094 · DHCP options encode/decode round trip

`dhcp_options_round_trip` · hard · 1-2 h

- **Spec:** RFC 2132 options subset: wire code 0 = Pad (one byte, skipped), 255 = End, any other code c is followed by a length byte L and L data bytes. Abstract options are `Seq<(u8, Seq<u8>)>`, well formed iff codes are in 1..=254 and data length <= 255; exec `Opt` is {code: u8, data: Vec<u8>} viewed via map_values. Frozen spec `enc(x)` (no pads, then End) and recursive `dec(b) -> Option<Seq<(u8, Seq<u8>)>>` (skips pads; stops at End, ignoring trailing bytes; None on truncation or missing End). Implement `fn encode(opts: &Vec<Opt>) -> (r: Vec<u8>) requires wf(opts view) ensures r@ == enc(opts view)` and `fn decode(b: &[u8]) -> (r: Option<Vec<Opt>>) ensures r view == dec(b@)`. Prove `proof fn lemma_dec_enc(x) requires wf(x) ensures dec(enc(x)) == Some(x)` and `proof fn lemma_enc_dec(b, x) requires dec(b) == Some(x), no byte of b is a Pad at an option boundary, b.last() == 255 is the End that dec stops at ensures enc(x) == b`.
- **Constructs:** spec encoder/decoder pair, nested Vec views (map_values with data@), Seq concatenation and subrange algebra, cursor loop with data-dependent jumps, both round-trip directions
- **Milestones:**
  1. proof fn lemma_dec_prefix(o, rest): dec(enc_one(o) + rest) == dec(rest) with o prepended (the key unfolding, via subrange =~= facts)
  2. proof fn lemma_dec_enc(x) ensures dec(enc(x)) == Some(x), by induction on x using lemma_dec_prefix
  3. proof fn lemma_enc_dec(b, x): the canonical direction, by induction on b.len()
  4. fn decode: loop invariant tying the cursor and the output so far to dec(b@) via the suffix (out ++ dec(suffix) == dec(b@))
- **Notes:** Solution path: lemma_dec_prefix with subrange =~= facts, then the two inductions; exec encode is a push loop with invariant `out@ + [255] == enc(opts view.take(i))`-style (End appended last). 'No pad at an option boundary' and 'ends at its End' must be a frozen spec predicate `canonical(b)`; the author defines it recursively alongside dec. Builds on 'TCP options are well formed'. Boundary with Verus 10 marshalling: sentinel codes and pad skipping are the networking content.

#### H095 · IPsec anti-replay window

`ipsec_anti_replay_window` · hard · 45-90 min

- **Spec:** RFC 4303 §3.4.3 anti-replay with a 64-packet window and 64-bit extended sequence numbers (no wrap). `struct Replay { top: u64, bm: u64, ghost acc: Set<u64> }`, bit i of bm meaning sequence number top - i was accepted; frozen `fn new() -> (r: Replay) ensures r.top == 0, r.acc == Set::empty()`. Implement `fn check_and_update(&mut self, seq: u64) -> (r: bool) requires seq >= 1`, ensuring exactly: r == (seq > old.top || (old.top - seq < 64 && !old.acc.contains(seq))); r ==> final acc == old acc.insert(seq); !r ==> final acc == old acc; final top == max(old top, seq). The learner writes the internal invariant as a #[verifier::type_invariant] (or a frozen-signature inv in requires/ensures); 'never accepts a sequence number twice' follows from the first ensures.
- **Constructs:** u64 bitmap with variable shifts under by (bit_vector), ghost Set as abstract state, forall-over-bits invariant, three-case update (ahead of window with shift or reset, in window, too old), type invariant with a frozen constructor
- **Milestones:**
  1. proof fn lemma_shl_bit(bm: u64, s: u64, i: u64) requires s < 64, i < 64 ensures ((bm << s) >> i) & 1 == if i < s { 0 } else { (bm >> (i - s)) & 1 }
  2. proof fn lemma_set_bit(bm: u64, d: u64, i: u64) requires d < 64, i < 64 ensures ((bm | (1 << d)) >> i) & 1 == if i == d { 1 } else { (bm >> i) & 1 }
  3. spec fn inv(self) -> bool: every element of acc is <= top, and for i < 64 with i <= top, bit i of bm == 1 <==> acc.contains(top - i)
  4. proof fn lemma_advance(...): shifting by d = seq - top (or resetting to 0 when d >= 64) and setting bit 0 preserves inv for acc.insert(seq) and the new top
- **Notes:** Fixed: the draft's ensures allowed rejecting every in-window packet (always-false was a valid solution for seq <= top); the spec now pins acceptance exactly, with a frozen constructor so the learner's invariant cannot be false. Probed: both bit lemmas prove by bit_vector with variable shifts; the in-window marking step proves with assert forall + 2 asserts. Too-old packets (top - seq >= 64) are rejected even if fresh, per the RFC. Solution path: the milestones, then three branches in exec.

#### H096 · Selective-repeat receiver with wraparound

`selective_repeat_receiver` · hard · 1-2 h

- **Spec:** A receiver with u32 sequence numbers and a window of W = 8 one-byte slots: `struct Rx { rcv_nxt: u32, buf: Vec<Option<u8>>, out: Vec<u8>, ghost nxt: nat, ghost sent: Seq<u8> }`, frozen `rx_inv(self)`: buf.len() == 8, out@ == sent.take(nxt), rcv_nxt == nxt % 2^32, and for j < 8, buf[(nxt + j) % 8] == Some(b) ==> nxt + j < sent.len() && sent[nxt + j] == b. Implement `fn on_segment(&mut self, seq: u32, byte: u8)` requiring rx_inv(old) and the frozen channel model (exists a < sent.len() with a % 2^32 == seq, nxt - 2^31 <= a < nxt + 2^31, sent[a] == byte). Ensures rx_inv(final), final sent == old sent, final nxt >= old nxt, and no loss with maximal delivery: with off = (seq - old rcv_nxt) mod 2^32, if off < 8 then the byte at absolute index old nxt + off is delivered (< final nxt) or stored in its slot; every Some slot of the old window is delivered or still stored; and buf[final nxt % 8] is None (the contiguous run is fully delivered).
- **Constructs:** ghost absolute counter vs wrapping u32, half-space unwrapping lemma, ring slots via `& 7` (bit_vector) or %, delivery loop that clears slots, frozen invariant with Ghost fields, channel model in requires
- **Milestones:**
  1. proof fn lemma_unwrap(nxt, a, seq, rn, off): off == (seq - rn) mod 2^32 and off < 8 under the half-space bound imply a == nxt + off
  2. proof fn lemma_slot(rn: u32, nxt: nat, j: nat) requires rn == nxt % 2^32 ensures (rn.wrapping_add(j) & 7) == (nxt + j) % 8, since 2^32 is a multiple of 8
  3. proof fn lemma_deliver_one(...): delivering slot nxt % 8 (push, clear, nxt + 1, rcv_nxt wrapping_add 1) preserves rx_inv, the cleared slot becoming the window's new last slot
- **Notes:** Fixed: the draft's ensures were satisfied by a do-nothing body (drop every segment); progress ensures (store or deliver, no loss, run fully delivered) now rule that out, and the invariant is frozen instead of learner-written. Probed: lemma_unwrap proves with an empty body, so the hard part is the slot invariant across the delivery loop. Solution path: store if off < 8, then `while buf[rcv_nxt & 7] is Some` with rx_inv as invariant, decreases 8 - delivered_in_call (at most 8 slots can be Some). Safety only; distinct from H04 ring buffer (absolute ghost index vs wrapping u32, unordered arrivals).

#### H097 · IPv4 fragmentation and reassembly

`ipv4_fragmentation_round_trip` · hard · 1-2 h

- **Spec:** RFC 791 subset: one datagram, fragment offsets in 8-byte units (13-bit field), MF flag, in-order arrival, no overlap. Implement `fn fragment(p: &Vec<u8>, k: u16) -> (r: Vec<Frag>) requires 1 <= k, 1 <= p.len() <= 8 * 8191`, Frag = {off: u16, mf: bool, data: Vec<u8>}, ensuring frozen frag_ok(p@, k, r view): every fragment nonempty with data.len() <= 8k; all but the last have exactly 8k bytes and mf == true; the last has mf == false; off_i < 8192 and off_i * 8 == total data length before fragment i; the datas flatten to p@. Implement `fn reassemble(f: &Vec<Frag>) -> (r: Option<Vec<u8>>) ensures r view == reasm(f view)` (frozen: checks each offset against the running length, MF true on all but the last and false on the last, every non-last length a multiple of 8, then concatenates; None otherwise). Prove `proof fn lemma_reasm_frag(p, k, f) requires frag_ok(p, k, f) ensures reasm(f) == Some(p)`.
- **Constructs:** Vec<Vec<u8>> views via map_values, Seq::flatten with push lemmas and reveal_with_fuel, multiples of 8 (nonlinear_arith), u16 offset overflow bound, three holes linked by spec predicates
- **Milestones:**
  1. proof fn lemma_flatten_push(xs: Seq<Seq<u8>>, x: Seq<u8>) ensures xs.push(x).flatten() == xs.flatten() + x
  2. proof fn lemma_offsets(i: nat, k: nat): the total length before fragment i is 8*k*i, and when it is < p.len() <= 8*8191 the offset k*i fits the 13-bit field
  3. proof fn lemma_reasm_frag(p, k, f) by induction on the fragment count with an accumulator-generalized statement
- **Notes:** Probed: flatten needs reveal_with_fuel and =~= (proof mode only; `seq![]` in exec is a mode error), so milestone 1 is where the learner meets it. Solution path: fragment loop pushes p[pos .. min(pos + 8k, len)] with invariant flatten(datas) == p.take(pos) and pos == 8*k*count; reassemble mirrors reasm; the round-trip lemma generalizes reasm over a running offset. Reordering and overlap (RFC 5722) are out of scope, as the GOAL says.

#### H098 · NAPT translation table

`napt_translation_table` · hard · 45-90 min

- **Spec:** A port-translating NAT (RFC 3022 NAPT, one external address, no timeouts): `struct Napt { entries: Vec<Entry>, next: u32 }`, Entry = {int_addr: u32, int_port: u16, ext_port: u16}, ports allocated in [1024, 65536), frozen `spec fn view(self) -> Map<(u32, u16), u16>` and frozen `fn new() -> (r: Napt) ensures r.view() == Map::empty()`. The learner writes the `#[verifier::type_invariant]` (intended: internal endpoints distinct, external ports distinct, every ext_port in [1024, next), next <= 65536). Implement `fn outbound(&mut self, a: u32, p: u16) -> (r: Option<u16>)`: if old view contains (a, p) then r == Some(old view[(a,p)]) and the view is unchanged; else if r is Some(e) then e >= 1024, e is not in old view's values, and final view == old view.insert((a, p), e); r is None only when the key was absent, the view is unchanged, and 64512 mappings already exist. Implement `fn inbound(&self, e: u16) -> (r: Option<(u32, u16)>)` ensuring forall a, p: r == Some((a, p)) <==> (view contains (a, p) && view[(a, p)] == e), and r is None ==> e is not in the view's values.
- **Constructs:** #[verifier::type_invariant] + use_type_invariant, two-way injectivity, Map view of a Vec, linear-scan lookups with not-found ==> absent invariants, counter-based allocation proof
- **Milestones:**
  1. proof fn lemma_view_push(self, e: Entry): appending an entry with a fresh internal endpoint gives view().insert((e.int_addr, e.int_port), e.ext_port)
  2. proof fn lemma_fresh(self): next is not the ext_port of any entry (from the range invariant)
  3. fn find_int / fn find_ext: scans returning Option<usize> with not-found ==> forall-absent
- **Notes:** Tightened: frozen constructor, and exhaustion pinned to the real condition (64512 = 65536 - 1024 mappings), so None-always and invariant = false are both ruled out. Safety: no two flows share an external port (the reverse map is a function), and inbound inverts outbound. Solution path: the range invariant makes `next` fresh with no search; the view is the recursive or Map::new-with-choose form the author freezes (recommend recursive over drop_last, newest entry wins, which coincides with the injective reading under the invariant). Vec-backed on purpose (HashMapWithView would hide the injectivity proof); Verus 06 owns hash-map internals.

#### H099 · DNS name decompression

`dns_name_decompression` · hard · 1-2 h

- **Spec:** RFC 1035 §4.1.4 names in a message of at most 512 bytes: a label is a length byte 1..=63 plus that many bytes, 0 ends the name, a two-byte pointer 0b11xxxxxx xxxxxxxx jumps to a 14-bit offset, and length bytes 64..=191 are invalid. Frozen subset rule, stricter than RFC 1035 and stated as such in the GOAL (as in hardened resolvers): a pointer must target an offset strictly before the start of the segment that contains it. The frozen `spec fn name_at(m, pos, bound) -> Option<Seq<u8>> decreases bound, m.len() - pos` gives the uncompressed wire-format name (length bytes, labels and the final 0). Implement `fn decompress(m: &[u8], start: usize) -> (r: Option<Vec<u8>>) requires m.len() <= 512, start < m.len() ensures r view == (match name_at(m@, start, start) { Some(n) if n.len() <= 255 => Some(n), _ => None })` (the RFC 1035 255-octet limit).
- **Constructs:** lexicographic decreases on both a spec fn and a while loop, bit_vector or arithmetic for the 0xC0 tag and 14-bit offset, a spec/exec correspondence across jumps, output-length bound with early exit
- **Milestones:**
  1. proof fn lemma_unfold_label(m, pos, bound): name_at at a label equals the label bytes followed by name_at(m, pos+1+L, bound)
  2. proof fn lemma_unfold_ptr(m, pos, bound): name_at at a valid pointer (target t < bound) equals name_at(m, t, t)
  3. loop invariant: name_at(m@, start, start) == (name_at(m@, pos, bound) with out@ prepended), decreases bound, m.len() - pos
  4. proof fn lemma_len_mono: if out.len() > 255 then any Some result of name_at(m@, start, start) is longer than 255 (justifies the early exit)
- **Notes:** Probed: lexicographic `decreases bound, m.len() - pos` is accepted on both the spec fn and a while loop. The backward-pointer rule is what makes termination provable. Solution path: the cursor loop with the 'accumulated + remaining' invariant; the 255 check on out.len() exits early, justified by milestone 4. Spec tightened from the draft's 'plus at most 255' to an exact result.

#### H100 · Token bucket conformance

`token_bucket_conformance` · hard · 45-90 min

- **Spec:** A token-bucket policer with integer cycles: `struct Tb { tokens: u64, last: u64, rate: u64, burst: u64, ghost log: Seq<(int, int)> }`, log holding (time, cost) of each admitted packet; frozen `fn new(rate: u64, burst: u64, now: u64) -> Tb ensures tokens == burst, last == now, log == seq![]`. `fn admit(&mut self, now: u64, cost: u64) -> (r: bool)` requires now >= last and rate*(now-last) + burst <= u64::MAX; it ensures exactly: t' = min(burst, old tokens + rate*(now - last)), last == now, r == (cost <= t'), and if r then tokens == t' - cost and log == old log.push((now, cost)), else tokens == t' and log unchanged. Ensures also the (sigma, rho) arrival curve after every call: forall t1 <= t2 <= last, admitted_in(log, t1, t2) <= burst + rate*(t2 - t1), with frozen admitted_in = recursive sum of costs logged at times in [t1, t2]. The learner writes the type invariant.
- **Constructs:** ghost log as abstract history, quantified interval invariant the learner finds, nonlinear_arith to split rate*(now - t1), min-cap case split, recursive sum over a pushed Seq, type invariant with frozen constructor
- **Milestones:**
  1. proof fn lemma_admitted_push(log, e, t1, t2): admitted_in(log.push(e), t1, t2) == admitted_in(log, t1, t2) + (if t1 <= e.0 <= t2 { e.1 } else { 0 })
  2. spec fn inv(self) -> bool: tokens <= burst; logged times <= last; tight form forall t1 <= last, admitted_in(log, t1, last) + tokens <= burst + rate*(last - t1); plus the historic form for all t1 <= t2 <= last
  3. proof fn lemma_refill(...): the tight form is preserved by the refill in both branches of the min, the capped branch using tokens' == burst and admitted_in(log, t1, last) <= ... only for t1 > last needing nothing
  4. proof fn lemma_historic(...): for t2 < now the new entry lies outside [t1, t2], so the old historic bound carries over; t2 == now is the tight form
- **Notes:** Resolved open question: hard, because the needed invariant (tight-at-last plus historic) is not the stated property and must be found. Interval form, because cumulative-since-start is too weak (it would allow a large burst after idling). The capped-refill case is the insight: when the cap hits, admitted_in(log, t1, now) for t1 <= last is bounded by the old tight form plus rate*(now-last), and for last < t1 <= now it is 0. Frozen constructor added so inv cannot be false. Boundary: Verus 20 does a fixed-window order throttle.

**Features checked at the pin:**

| Feature | OK | Evidence |
|---|---|---|
| slice indexing, b@ view, requires on index bounds | yes | (draft) fn read_be16(b: &[u8], i: usize) -> (r: u16) requires i + 1 < b.len() ensures r as int == be16(b@, i as int) verified |
| bit_vector byte combine and nibble split | yes | (draft) assert(((hi as u16) << 8) \| (lo as u16) == (hi as u16) * 256 + (lo as u16)) by (bit_vector) requires hi <= 255u8; assert(b0 >> 4 == b0 / 16) by (bit_vector); assert(b0 & 0x0F == b0 % 16) by (bit_vector) |
| u16 bitwise not as arithmetic | yes | (draft) assert(!x == 0xFFFFu16 - x) by (bit_vector) |
| u32 widening then narrowing cast for end-around carry | yes | (draft) let s: u32 = a as u32 + b as u32; if s > 0xFFFF { (s - 0xFFFF) as u16 } else { s as u16 } proves r as int == oc_add(a, b) |
| wrapping_sub spec is automatic mod 2^32 | yes | (draft) let d = b.wrapping_sub(a); 0 < d && d < 0x8000_0000 proves r == (0 < (b as int - a as int) % 0x1_0000_0000 < 0x8000_0000) with no proof |
| ocsum facts and checksum lemmas are NOT automatic (tier check, re-verified) | yes | Reviewer probe p_oc.rs: with ocsum/sum as drop_last folds, (1) the medium's main theorem `requires s.len()==10, s[0]!=0, c == 0xFFFF - ocsum(s.update(5,0)) ensures ocsum(s.update(5,c)) == 0xFFFF` with empty body: 'postcondition not satisfied'; (2) the NAT one-word lemma (RFC 1624 eqn 3 over int, nonzero-other-word precondition) with empty body: 'postcondition not satisfied'. Draft's lemma_ocsum_facts empty-body failure also reported. |
| step-2 while loop over a byte slice with decreases | yes | (draft) while i < b.len() invariant i % 2 == 0, acc <= 0xFFFF decreases b.len() - i { ... i += 2; } verified |
| bit_vector with variable shift amounts on u64 (anti-replay bitmap), re-verified | yes | Reviewer probe p_bits.rs: proof fn lemma_shl_bit(bm: u64, s: u64, i: u64) requires s < 64, i < 64 ensures ((bm << s) >> i) & 1 == if i < s { 0u64 } else { (bm >> ((i - s) as u64)) & 1 } { assert(...) by (bit_vector) requires s < 64, i < 64; } and lemma_set_bit ((bm \| (1u64 << d)) >> i) & 1 == if i == d { 1u64 } else { (bm >> i) & 1 } both verified |
| anti-replay window invariant preserved by set-bit | yes | (draft) proof fn mark_in_window(...) ensures inv(bm \| (1u64 << ((top - seq) as u64)), top, acc.insert(seq)) verified with assert forall + lemma_set_bit + 2 asserts |
| mask vs shift prefix equivalence, variable length | yes | (draft) (a & (0xFFFF_FFFFu32 << ((32 - l) as u32))) == (n & (...)) <==> (a >> ((32 - l) as u32)) == (n >> ((32 - l) as u32)) by (bit_vector) requires 1 <= l <= 32 |
| vstd shift-is-division lemma and pow2, re-verified | yes | Reviewer probe p_bits.rs: proof fn shr_div(a: u32, k: u32) requires k < 32 ensures (a >> k) as int == a as int / vstd::arithmetic::power2::pow2(k as nat) as int { vstd::bits::lemma_u32_shr_is_div(a, k); } verified |
| lexicographic decreases on a recursive spec fn (DNS pointers), re-verified | yes | Reviewer probe p_bits.rs: spec fn name_at(m: Seq<u8>, pos: int, bound: int) -> Option<Seq<u8>> decreases bound, m.len() - pos when 0 <= pos && 0 <= bound, with label case name_at(m, pos+1+l, bound) and pointer case name_at(m, t, t) under t < bound (t = (m[pos]-0xC0)*256 + m[pos+1]) verified |
| lexicographic decreases on a while loop, re-verified | yes | Reviewer probe p_bits.rs: while pos < m.len() invariant pos <= m.len(), bound <= m.len() decreases bound, m.len() - pos { if ptr { if t < bound { bound = t; pos = t; } else { return; } } else if m[pos]==0 { return; } else { pos = pos + 1; } } verified |
| #[verifier::type_invariant] with ghost field and &mut self, re-verified | yes | Reviewer probe p_bits.rs: pub struct Bucket { tokens: u64, burst: u64, ghost admitted: int } with #[verifier::type_invariant] spec fn inv(self) -> bool; fn take(&mut self, c: u64) { proof { use_type_invariant(&*self); } ... proof { self.admitted = self.admitted + c; } } verified |
| nonlinear_arith for rate * time | yes | (draft) assert(a * c <= b * c) by (nonlinear_arith) requires 0 <= a <= b, 0 <= c; |
| Seq::flatten with reveal_with_fuel, re-verified (proof mode only) | yes | Reviewer probe p_bits.rs: proof fn flat() { let a = seq![1u8]; let b = seq![2u8, 3u8]; reveal_with_fuel(Seq::flatten, 3); assert(seq![a, b].flatten() =~= a + b); } verified. Note: `seq![..]` in an exec fn body is a mode error ('cannot call function vstd::seq::Seq::push with mode spec'); put it in proof/spec code. |
| Seq::remove index shifting against drop_first (shadowed-rule lemma) | yes | Reviewer probe p_arrow2.rs: proof fn rm(s: Seq<u8>, j: int) requires 0 < j < s.len() ensures s.remove(j).drop_first() =~= s.drop_first().remove(j - 1) {} verified with empty body |
| map_values on nested Vec views | yes | (draft) f.map_values(\|x: Frag\| x.data@) where struct Frag { off: u16, mf: bool, data: Vec<u8> }; v[0].data.len() == v@[0].data@.len() |
| Vec<Option<u8>> update | yes | (draft) v.set(i, Some(b)) ensures final(v)@ == old(v)@.update(i as int, Some(b)) |
| Option<tuple> in ensures: `matches` and parenthesized arrow (draft claim corrected) | yes | Reviewer probes: `t->0.1` is a parse error ('expected identifier or integer', p_arrow.rs), but `(t->0).1` parses and verifies: fn g(b: &[u8]) -> (r: Option<(u64, usize)>) ensures r is Some ==> (r->0).1 <= b.len() verified (p_arrow2.rs); `r == (t matches Some((v, n)) && n > 0)` also verified (p_trim.rs). Cards may use either form; the draft's 'must use matches' was wrong. |
| saturating_sub, checked_mul specs | yes | (draft) a.saturating_sub(b) ensures r == if a >= b { a - b } else { 0 }; a.checked_mul(b) ensures r is Some ==> r->0 == a * b |
| vstd::hash_map::HashMapWithView (not used by any entry) | yes | (draft) use vstd::hash_map::HashMapWithView; m.insert(5, 7); assert(m@.contains_key(5)); verified |
| SMT strength on mod-2^32 window trimming (tier check, re-verified) | yes | Reviewer probe p_trim.rs: fn trim(rn, wnd, seq, len) -> (r: (u32, u32)) requires wnd < 0x4000_0000, len < 0x4000_0000 ensures r.0 + r.1 <= len, forall\|k\| 0 <= k < len ==> (r.0 <= k < r.0 + r.1 <==> #[trigger] in_wnd(rn, wnd, seq as int + k)) with a 12-line body (ahead = seq.wrapping_sub(rn); if ahead < 2^31 {...} else { behind = rn.wrapping_sub(seq); ... }) verified with zero proof annotations. Consequence: entry reshaped to add the RFC 9293 four-case acceptability test so the medium has more than one case split. |
| half-space unwrapping lemma for selective-repeat receiver | yes | (draft) proof fn lemma_abs(nxt, a, seq, rn, off) requires nxt - 2^31 <= a < nxt + 2^31, seq == a % 2^32, rn == nxt % 2^32, off == (seq - rn) % 2^32, off < 8 ensures a == nxt + off verified with an empty body |

**Open questions for the topic pilot:**

- Boundaries with other Verus topics still need confirming by the catalog owners: Verus 10 (LEB128 and generic marshalling vs QUIC varint and DHCP options here), Verus 18 (24-bit PSN arithmetic vs 32-bit serial numbers here), Verus 20 (fixed-window throttle vs token bucket here), Verus 21 (virtqueue, so no NIC RX descriptor ring here), Verus 06 (hash-map internals).
- NAT incremental checksum now ships lemma_ocsum_facts and lemma_sum_update proved in its stub (given, not milestones). DESIGN.md does not say whether stubs may contain proved helper lemmas outside spec regions; if not allowed, restate them as milestone 0 and widen the time to 60-100 min.
- Segment acceptability and trim: even reshaped, the verifier proves correct code with no annotations (probed for the trim half). It is a code-writing medium. If the build-time tier check counts 'no proof needed' as trivial regardless of code size, move it to easy and split acceptability out as its own easy.
- Hard count is 8 against a target of 7. All eight teach something distinct; if one must go, DHCP options round trip is the closest to Verus 10 marshalling.
- Learning switch and NAPT both freeze a lookup/view over a Vec of pairs; the author should pick one recursive shape (drop_last, newest wins) and reuse it so cards are consistent, while keeping the proofs distinct (single-key update vs two-way injectivity).

<details><summary>Reviewer's changes to the draft</summary>

- Corrected a feature claim: `(r->0).1` parses and verifies (probe p_arrow2.rs); only the unparenthesized `r->0.1` fails. Removed 'cards must use matches' from the QUIC entry and features_checked.
- Re-verified 9 feature claims myself (variable-shift bit_vector lemmas, lemma_u32_shr_is_div path, lexicographic decreases on spec fn and while loop, type_invariant with ghost field and &mut self, Seq::flatten with reveal_with_fuel, Seq::remove vs drop_first, Option-tuple ensures, trim auto-proof, empty-body failures of the checksum theorem and NAT one-word lemma). Added a note that `seq![]` in an exec body is a mode error.
- DRR: fixed a hole in the spec. The draft did not bound the bytes sent when the queue empties, so returning q.len() with deficit 0 always satisfied it. Added `sum(q[head..r.0]) <= deficit + quantum` in every case.
- Anti-replay: fixed a trivial-solution hole (rejecting every in-window packet satisfied the draft). Acceptance is now pinned exactly: r == (seq > top || (top - seq < 64 && seq not in acc)). Added a frozen constructor so a learner-written type invariant cannot be false. Dropped the unneeded `top < u64::MAX` precondition.
- Selective-repeat receiver: fixed a do-nothing hole (dropping every segment satisfied the draft's safety-only ensures). Froze rx_inv instead of leaving the invariant to the learner, and added no-loss and maximal-delivery ensures. Replaced the slot milestone with a wrapping_add/& 7 statement and added a deliver-one milestone.
- NAPT: added a frozen constructor and an exact exhaustion condition (None only when 64512 mappings exist), and made inbound's None case explicit.
- Token bucket: made the exec behaviour exact in ensures, added a frozen constructor, replaced the vague 'state which in H3' with the concrete invariant (tight-at-last plus historic) and a lemma_historic milestone, widened the time to 45-90 min, and settled the hard-vs-medium open question as hard.
- NAT incremental checksum: removed the duplicate of the medium 'Why the checksum verifies' (milestone 1 restated lemma_ocsum_facts). Those facts now ship proved in the stub. Froze the IPv4 and TCP pseudo-header word layouts so snat is precise. Replaced the milestones with valid_iff, oc_add residue, one_word and the snat chaining step.
- Segment trim: reshaped to 'check_segment' with the RFC 9293 four-case acceptability test, because the trim part alone verifies with zero annotations (probed). Time is now 10-15 min.
- Learning switch: replaced the Map view, which needs `choose` over a Vec of pairs, with a frozen recursive `lookup` and per-key ensures. Kept distinct keys as a frozen well_formed predicate.
- Shadowed rule removal: named the second induction the proof needs (removing a rule that does not match p). Probed the remove/drop_first shift as automatic.
- DNS: replaced the loose 'plus at most 255 bytes' with an exact ensures (Some only when name_at is Some and its length is <= 255). Added explicit invalid length bytes 64..=191 and a milestone that justifies the early exit.
- Flow key: spelled out the mask fields as arithmetic (/ 16, % 16, / 8192 % 2, % 8192, % 4096), payload_off and payload_len, and the trap of using b.len() instead of total_length. Settled the open question: either form is accepted.
- Fragmentation: added off < 8192 to frag_ok and spelled out reasm's checks (offsets against the running length, MF placement, multiple-of-8 lengths).
- DHCP: made the reverse round trip precise through a frozen `canonical(b)` predicate (no pads, ends at the End that dec stops at) and fixed the encode invariant's End handling.
- Network byte order easy: dropped the unenforceable 'write it with << and |' requirement. Both forms are accepted.
- Conntrack: made the step table, the initial state (renamed New) and the restart after Closed explicit.
- Checked for duplicates against verus/INDEX.md (H04 ring buffer, H08 popcount, M15 prefix sums, M40 byte histogram, E29 bit_vector): none, since each entry here is about the networking object. No existing problems are absorbed. The counts stay at 3 easy, 12 medium, 8 hard.

</details>
