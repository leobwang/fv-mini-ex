// H093 | NAT rewrite with incremental checksum | 30-60 min | RFC 1624 incremental update, Ghost-only data forcing an O(1) update, residues mod 0xFFFF carried across two Seq updates, choose and exists witnesses, the +0/-0 corner, bit_vector for !, chaining exec calls through ghost intermediate states, =~= on commuting updates, milestones
// GOAL
//   A source-NAT router (RFC 3022) rewrites a packet's IPv4 source address old_src into new_src.
//   That breaks two checksums: the IPv4 header checksum (RFC 791) and the TCP checksum (RFC 793),
//   which also covers the addresses through a pseudo-header. The router does not hold the other
//   words, so it cannot recompute them; it updates them by RFC 1624 eqn 3, HC' = ~(~HC + ~m + m'):
//   HC is the old checksum, m the old value of the changed word, m' its new value, ~ the 16-bit
//   complement (!x == 0xFFFF - x) and + one's-complement addition. As in M168: a header or segment
//   is a sequence s of 16-bit words; oc_add(a, b) is a + b, minus 0xFFFF when a + b > 0xFFFF;
//   ocsum(s) folds oc_add over s from the left, starting at 0; sum(s) is the same fold with plain
//   +; s.update(k, v) is s with word k replaced by v. s is valid when ocsum(s) == 0xFFFF. hi16(a)
//   and lo16(a) are the high and low 16-bit words of a 32-bit address (a / 0x1_0000, a % 0x1_0000).
//   The words are Ghost parameters: the spec talks about them, the code cannot read them.
//   (1) incr_update: word k of a valid s changes from m to m2, the checksum is word c (value hc);
//       return eqn 3's r, and show the new sequence, with r at word c, is valid. It needs a
//       nonzero word, other than c, in the new sequence s.update(k, m2): in one's complement 0
//       ("+0") and 0xFFFF ("-0") both stand for zero, and only a nonzero word rules out +0, so
//       that the new sum is 0xFFFF.
//   (2) snat: both new checksums, for the header and the segment with new_src written in.
//   Subset: IPv4 header of 10 words, no options: the high byte of word 0 holds the version (4) and
//   the IHL (Internet Header Length, in 32-bit units: 5), so word 0 / 0x100 == 0x45; checksum
//   word 5, source address words 6-7. The TCP checksum covers the RFC 793 pseudo-header and the
//   segment as one word sequence: source address words 0-1, destination 2-3, zero and protocol
//   word 4 (== 6), TCP length word 5, then the TCP header (at least 20 bytes, so the sequence has
//   at least 16 words) with its checksum at word 14. Ports are not rewritten (no NAPT, Network
//   Address and Port Translation), no UDP. Given, proved in the frozen region: M168's two lemmas.
//
// GUIDE
//   Entries R1–R6 and worked combinations W1–W2, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The two functions below have SKELETONs: the order in which those entries are used.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
spec fn oc_add(a: int, b: int) -> int {
    if a + b > 0xFFFF { a + b - 0xFFFF } else { a + b }
}

spec fn ocsum(s: Seq<u16>) -> int
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { oc_add(ocsum(s.drop_last()), s.last() as int) }
}

spec fn sum(s: Seq<u16>) -> int
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { sum(s.drop_last()) + s.last() }
}

spec fn hi16(a: u32) -> u16 {
    (a / 0x1_0000) as u16
}

spec fn lo16(a: u32) -> u16 {
    (a % 0x1_0000) as u16
}

// Given, proved: the range, the remainder and the zero case of ocsum.
proof fn lemma_ocsum_facts(s: Seq<u16>)
    ensures
        0 <= ocsum(s) <= 0xFFFF,
        ocsum(s) % 0xFFFF == sum(s) % 0xFFFF,
        ocsum(s) == 0 <==> (forall|i: int| 0 <= i < s.len() ==> s[i] == 0),
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_ocsum_facts(s.drop_last());
        if ocsum(s) == 0 {
            assert forall|i: int| 0 <= i < s.len() implies s[i] == 0 by {
                if i < s.len() - 1 {
                    assert(s.drop_last()[i] == s[i]);
                }
            }
        }
    }
}

// Given, proved: writing v at word k changes sum(s) by v - s[k].
proof fn lemma_sum_update(s: Seq<u16>, k: int, v: u16)
    requires
        0 <= k < s.len(),
    ensures
        sum(s.update(k, v)) == sum(s) - s[k] + v,
    decreases s.len(),
{
    if k == s.len() - 1 {
        assert(s.update(k, v).drop_last() =~= s.drop_last());
    } else {
        assert(s.update(k, v).drop_last() =~= s.drop_last().update(k, v));
        lemma_sum_update(s.drop_last(), k, v);
    }
}
// END SPEC

// MILESTONE (optional: change or delete)
proof fn lemma_valid_iff(s: Seq<u16>)
    ensures
        ocsum(s) == 0xFFFF <==> (sum(s) % 0xFFFF == 0 && exists|i: int| 0 <= i < s.len() && s[i] != 0),
{
    lemma_ocsum_facts(s);
}

// MILESTONE (optional: change or delete)
proof fn lemma_one_word(s: Seq<u16>, c: int, k: int, m2: u16, r: u16)
    requires
        0 <= c < s.len(),
        0 <= k < s.len(),
        c != k,
        ocsum(s) == 0xFFFF,
        exists|j: int| 0 <= j < s.len() && j != c && s.update(k, m2)[j] != 0,
        r == 0xFFFF - oc_add(oc_add(0xFFFF - s[c], 0xFFFF - s[k]), m2 as int),
    ensures
        ocsum(s.update(k, m2).update(c, r)) == 0xFFFF,
{
    lemma_valid_iff(s);
    lemma_sum_update(s, k, m2);
    lemma_sum_update(s.update(k, m2), c, r);
    // WHY: the remainder leaves 0 or 0xFFFF; a nonzero word of the result rules out 0 ("+0")
    let j = choose|j: int| 0 <= j < s.len() && j != c && s.update(k, m2)[j] != 0;
    assert(s.update(k, m2).update(c, r)[j] != 0);
    lemma_valid_iff(s.update(k, m2).update(c, r));
}

/* SKELETON · incr_update
  Two milestones come first (above). Write t for s.update(k, m2) and u for t.update(c, r).
  1. lemma_valid_iff restates "valid" with the plain sum: a remainder of 0 mod 0xFFFF and one
     nonzero word. One call of the given lemma_ocsum_facts on s, and the verifier does both
     directions, also the flip between "not every word is 0" and "some word is not 0".      R2
  2. lemma_one_word, eqn 3 as a lemma.
     a. sum(u): call the given lemma_sum_update once per update, first on s at k, then on t at
        c. Word c of t is still s[c], because c != k.                                        R5
     b. The remainders: r is 0xFFFF minus two oc_adds, and each oc_add is a plain + up to a
        multiple of 0xFFFF. With the literal modulus the verifier gets sum(u) ≡ sum(s) by itself
        from the two calls and the definition of r. To conclude sum(u) ≡ 0 it also needs
        sum(s) ≡ 0: call lemma_valid_iff on s.                                                R5
     c. 0xFFFF, not 0: the `requires` promises a nonzero word of t other than c. Pick it with
        choose, state that u has the same nonzero word there, and call lemma_valid_iff on u.  R2, W1
  3. The body of incr_update. The complements !hc and !m mean 0xFFFF - hc and 0xFFFF - m only
     after a bit_vector assert (R4). Add them in u32 and fold the carry
     (`if x > 0xFFFF { x - 0xFFFF } else { x }`), add m2 the same way, cast back to u16 (it
     fits), and complement once more (R4 again). Before returning, a proof block calls
     lemma_one_word with the value you return: its `requires` speak of the ghost s, and
     hc == s[c], m == s[k] are the bridge.                                                  R4, R1
  Checkpoints (try them on a copy with `tools/check-file <copy>`). Without any one of the three
  bit_vector asserts: "postcondition not satisfied" on the r == … clause, and "precondition not
  satisfied" at the lemma_one_word call (two errors, one function: the summary line says
  "10 verified, 1 errors", because it counts functions). Without the lemma_one_word call: "postcondition not
  satisfied" on the ocsum clause. In lemma_one_word, without either lemma_sum_update call,
  either lemma_valid_iff call or the assert at the chosen word: "postcondition not satisfied".
  In lemma_valid_iff, without its call: "postcondition not satisfied".
*/
// BEGIN SPEC
fn incr_update(hc: u16, m: u16, m2: u16, Ghost(s): Ghost<Seq<u16>>, Ghost(c): Ghost<int>, Ghost(k): Ghost<int>) -> (r: u16)
    requires
        0 <= c < s.len(),
        0 <= k < s.len(),
        c != k,
        ocsum(s) == 0xFFFF,
        s[c] == hc,
        s[k] == m,
        exists|j: int| 0 <= j < s.len() && j != c && s.update(k, m2)[j] != 0,
    ensures
        r == 0xFFFF - oc_add(oc_add(0xFFFF - hc, 0xFFFF - m), m2 as int),
        ocsum(s.update(k, m2).update(c, r)) == 0xFFFF,
// END SPEC
{
    // WHY: `!` has no arithmetic meaning without bit_vector, and the identity holds at u16 only
    assert(!hc == 0xFFFFu16 - hc) by (bit_vector);
    assert(!m == 0xFFFFu16 - m) by (bit_vector);
    let mut x: u32 = (!hc) as u32 + (!m) as u32;
    x = if x > 0xFFFF { x - 0xFFFF } else { x };
    x = x + m2 as u32;
    x = if x > 0xFFFF { x - 0xFFFF } else { x };
    let a = x as u16;
    assert(!a == 0xFFFFu16 - a) by (bit_vector);
    let r = !a;
    proof {
        lemma_one_word(s, c, k, m2, r);
    }
    r
}

// MILESTONE (optional: change or delete)
fn incr_update_pair(hc: u16, m_hi: u16, m_lo: u16, n_hi: u16, n_lo: u16, Ghost(s): Ghost<Seq<u16>>, Ghost(c): Ghost<int>, Ghost(k): Ghost<int>, Ghost(w): Ghost<int>) -> (r: u16)
    requires
        0 <= c < s.len(),
        0 <= k,
        k + 1 < s.len(),
        c != k,
        c != k + 1,
        0 <= w < s.len(),
        w != c,
        w != k,
        w != k + 1,
        s[w] != 0,
        ocsum(s) == 0xFFFF,
        s[c] == hc,
        s[k] == m_hi,
        s[k + 1] == m_lo,
    ensures
        ocsum(s.update(k, n_hi).update(k + 1, n_lo).update(c, r)) == 0xFFFF,
{
    // WHY: the callee's `requires` has an exists; the verifier needs the witness term on its sequence
    assert(s.update(k, n_hi)[w] != 0);
    let r1 = incr_update(hc, m_hi, n_hi, Ghost(s), Ghost(c), Ghost(k));
    let ghost s1 = s.update(k, n_hi).update(c, r1);
    assert(s1.update(k + 1, n_lo)[w] != 0);
    let r2 = incr_update(r1, m_lo, n_lo, Ghost(s1), Ghost(c), Ghost(k + 1));
    assert(s1.update(k + 1, n_lo).update(c, r2) =~= s.update(k, n_hi).update(k + 1, n_lo).update(c, r2));
    r2
}

/* SKELETON · snat
  A milestone comes first (above): incr_update_pair, a 32-bit field in the adjacent words k and
  k + 1 changes, so it calls incr_update twice, the high word first. w is a word that stays
  nonzero (not c, k or k + 1).
  1. Before the first call: its `requires` asks for a nonzero word other than c in
     s.update(k, n_hi). You know s[w] != 0; state it for that updated sequence.                R3
  2. Name the intermediate sequence (high word written, checksum r1 at c) with `let ghost`. The
     first call's `ensures` says it is valid, and that is what the second call requires; its
     word k + 1 is still m_lo.                                                              R1, W2
  3. Before the second call, the same witness for the intermediate sequence with the low word
     written. The second call passes Ghost(k + 1): arithmetic on ghost values inside Ghost(..)
     is allowed in exec code, since the whole argument is ghost.                               R3
  4. After it, the result is s with n_hi at k, r1 at c, n_lo at k + 1 and r2 at c. One =~= makes
     it the sequence the `ensures` names.                                                      R6
  5. snat itself: split each address into its two words with the same / and % by 0x1_0000 that
     hi16 and lo16 use, then a cast to u16 (both fit). Written that way, the exec value matches
     hi16(old_src) in the `requires` with no bridging assert (`>> 16` would not: "precondition
     not satisfied" at both calls). Then one incr_update_pair per checksum. The header: checksum
     word 5, address words 6-7, witness word 0 (0x45 in its high byte makes it nonzero; the
     verifier gets iph[0] != 0 from the `requires` by itself, no assert needed). The segment:
     checksum word 14, address words 0-1, witness word 4 (protocol 6).                         R1
  Checkpoints. Without either witness assert: "precondition not satisfied" at that incr_update
  call, on its exists clause. Without the =~=: "postcondition not satisfied".
*/
// BEGIN SPEC
fn snat(ip_csum: u16, tcp_csum: u16, old_src: u32, new_src: u32, Ghost(iph): Ghost<Seq<u16>>, Ghost(seg): Ghost<Seq<u16>>) -> (r: (u16, u16))
    requires
        iph.len() == 10,
        iph[0] / 0x100 == 0x45,
        iph[5] == ip_csum,
        iph[6] == hi16(old_src),
        iph[7] == lo16(old_src),
        ocsum(iph) == 0xFFFF,
        seg.len() >= 16,
        seg[0] == hi16(old_src),
        seg[1] == lo16(old_src),
        seg[4] == 6,
        seg[14] == tcp_csum,
        ocsum(seg) == 0xFFFF,
    ensures
        ocsum(iph.update(6, hi16(new_src)).update(7, lo16(new_src)).update(5, r.0)) == 0xFFFF,
        ocsum(seg.update(0, hi16(new_src)).update(1, lo16(new_src)).update(14, r.1)) == 0xFFFF,
// END SPEC
{
    let oh = (old_src / 0x1_0000) as u16;
    let ol = (old_src % 0x1_0000) as u16;
    let nh = (new_src / 0x1_0000) as u16;
    let nl = (new_src % 0x1_0000) as u16;
    let ip = incr_update_pair(ip_csum, oh, ol, nh, nl, Ghost(iph), Ghost(5), Ghost(6), Ghost(0));
    let tcp = incr_update_pair(tcp_csum, oh, ol, nh, nl, Ghost(seg), Ghost(14), Ghost(0), Ghost(4));
    (ip, tcp)
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The words are ghost, so nothing can be recomputed: the checksum can only be updated. Three
    jobs. The algebra, once, as the milestones lemma_valid_iff and lemma_one_word (W1 is the
    same proof for a byte total mod 7). eqn 3 in exec code with `!` bridged (R4). The rewrite of
    a 32-bit address as two chained calls (W2 is that chain on bytes).
H2. lemma_valid_iff: one lemma_ocsum_facts call. lemma_one_word: lemma_valid_iff(s); the two
    lemma_sum_update calls (R5); choose the promised word j, assert u[j] != 0, then
    lemma_valid_iff(u) (R2). incr_update: three `!x == 0xFFFFu16 - x` asserts by bit_vector,
    two u32 additions with the carry fold, and proof { lemma_one_word(s, c, k, m2, r); }.
    incr_update_pair: a witness assert before each call (R3), `let ghost` for the intermediate,
    one =~= at the end (R6). snat: two incr_update_pair calls, witnesses 0 and 4.
H3. lemma_valid_iff: lemma_ocsum_facts(s);
    lemma_one_word: lemma_valid_iff(s); lemma_sum_update(s, k, m2);
        lemma_sum_update(s.update(k, m2), c, r);
        let j = choose|j: int| 0 <= j < s.len() && j != c && s.update(k, m2)[j] != 0;
        assert(s.update(k, m2).update(c, r)[j] != 0); lemma_valid_iff(s.update(k, m2).update(c, r));
    incr_update: assert(!hc == 0xFFFFu16 - hc) by (bit_vector); (the same for m)
        let mut x: u32 = (!hc) as u32 + (!m) as u32; x = if x > 0xFFFF { x - 0xFFFF } else { x };
        x = x + m2 as u32; (fold again) let a = x as u16;
        assert(!a == 0xFFFFu16 - a) by (bit_vector); let r = !a;
        proof { lemma_one_word(s, c, k, m2, r); } r
    incr_update_pair: assert(s.update(k, n_hi)[w] != 0);
        let r1 = incr_update(hc, m_hi, n_hi, Ghost(s), Ghost(c), Ghost(k));
        let ghost s1 = s.update(k, n_hi).update(c, r1); assert(s1.update(k + 1, n_lo)[w] != 0);
        let r2 = incr_update(r1, m_lo, n_lo, Ghost(s1), Ghost(c), Ghost(k + 1));
        assert(s1.update(k + 1, n_lo).update(c, r2) =~= s.update(k, n_hi).update(k + 1, n_lo).update(c, r2)); r2
    snat: let oh = (old_src / 0x1_0000) as u16; (ol with %, nh and nl from new_src)
        (incr_update_pair(ip_csum, oh, ol, nh, nl, Ghost(iph), Ghost(5), Ghost(6), Ghost(0)),
         incr_update_pair(tcp_csum, oh, ol, nh, nl, Ghost(seg), Ghost(14), Ghost(0), Ghost(4)))
*/
