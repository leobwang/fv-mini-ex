// E131 | Tree-PLRU protects the two most recent ways | 2-3 min | tree-PLRU bits, by (bit_vector) over nested spec fns, exists with a concrete witness
// GOAL
//   A 4-way cache set chooses its victim (the way, 0 to 3, to evict on a miss) by tree pseudo-LRU
//   (PLRU), a cheap stand-in for true LRU (evict the least recently used way).
//   Bits 0-2 of a u8 state s form a tree of pointers: bit 0, the root, picks a pair (0: ways 0-1,
//   1: ways 2-3); bit 1 picks in the left pair (0: way 0, 1: way 1), bit 2 in the right pair
//   (0: way 2, 1: way 3). victim(s) follows the pointers from the root. touch(s, w), an access to
//   way w < 4, points the root and w's pair bit away from w; bits 3-7 are unused and unchanged.
//   Prove (a) after accesses to two different ways w1 then w2 the victim is neither of them, and
//   (b) PLRU is not true LRU: for some s and three different ways w1, w2, w3 accessed in that
//   order, the victim is w1, where true LRU would evict the fourth, untouched way.
//
// GUIDE
//   Entries R1–R2 and worked combination W1, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The two lemmas below have SKELETONs: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · plru_protects_two
  1. One bit-vector assert whose fact is both postconditions joined with &&. The bit-vector
     solver unfolds victim and touch (nested three deep) by itself and checks every state s and
     every w1, w2 at once.                                                                       R1
  Checkpoints. With an empty body: "postcondition not satisfied" on both clauses. With a plain
  assert (no `by (bit_vector)`): "assertion failed".
*/
// BEGIN SPEC
spec fn victim(s: u8) -> u8 {
    if s & 1 == 0 {
        if s & 2 == 0 { 0 } else { 1 }
    } else {
        if s & 4 == 0 { 2 } else { 3 }
    }
}

spec fn touch(s: u8, w: u8) -> u8 {
    if w == 0 {
        s | 3
    } else if w == 1 {
        (s | 1) & !2u8
    } else if w == 2 {
        (s & !1u8) | 4
    } else {
        s & !5u8
    }
}

proof fn plru_protects_two(s: u8, w1: u8, w2: u8)
    requires w1 < 4, w2 < 4, w1 != w2,
    ensures
        victim(touch(touch(s, w1), w2)) != w1,
        victim(touch(touch(s, w1), w2)) != w2,
// END SPEC
{
    // WHY: the ordinary solver does not know what `&` and `|` compute; the bit-vector solver does,
    // and it unfolds victim and touch by itself.
    assert(victim(touch(touch(s, w1), w2)) != w1 && victim(touch(touch(s, w1), w2)) != w2)
        by (bit_vector);
}

/* SKELETON · plru_is_not_lru
  1. Pick a witness: a state and three different ways for which the victim is the first way
     accessed. Work it out by hand from the bit rules (any state works; s = 0 is simplest).
  2. Assert the exists body's last conjunct at the witness, written with the same nested
     victim(touch(touch(touch(…)))) term, with `by (bit_vector)`. The verifier proves the
     comparisons between the literal ways itself.                                               R2 W1
  Checkpoints. With an empty body: "postcondition not satisfied" on the exists. Without
  `by (bit_vector)`: "assertion failed". With the witness's final state worked out by hand
  (victim(<state>) == <way>) instead of the nested term: still "postcondition not satisfied",
  though the assert itself verifies.
*/
// BEGIN SPEC
proof fn plru_is_not_lru()
    ensures
        exists|s: u8, w1: u8, w2: u8, w3: u8|
            w1 < 4 && w2 < 4 && w3 < 4 && w1 != w2 && w1 != w3 && w2 != w3
                && #[trigger] victim(touch(touch(touch(s, w1), w2), w3)) == w1,
// END SPEC
{
    // s = 0: touch 0 gives 0b011, touch 1 gives 0b001, touch 2 gives 0b100, whose victim is way 0.
    // WHY: write the witness with the exists body's own nested term, so the verifier can match it.
    assert(victim(touch(touch(touch(0u8, 0u8), 1u8), 2u8)) == 0u8) by (bit_vector);
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Both facts are about bits, so the ordinary solver cannot evaluate victim or touch: each
    lemma needs one `by (bit_vector)` assert (R1). The exists needs a witness (R2).
H2. plru_protects_two: assert both ensures clauses joined with && by (bit_vector); no
    hypotheses needed, the solver sees the spec fns (R1, W1). plru_is_not_lru: from s = 0,
    touch ways 0, 1, 2 in turn and follow the pointers: the victim is way 0 (R2, W1).
H3. assert(victim(touch(touch(s, w1), w2)) != w1 && victim(touch(touch(s, w1), w2)) != w2)
        by (bit_vector);
    assert(victim(touch(touch(touch(0u8, 0u8), 1u8), 2u8)) == 0u8) by (bit_vector);
*/
