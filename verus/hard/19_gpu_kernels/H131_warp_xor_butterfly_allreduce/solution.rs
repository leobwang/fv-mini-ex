// H131 | XOR butterfly all-reduce | 1-2 h | __shfl_xor_sync butterfly as a lockstep Seq spec, by (bit_vector) with requires on int-to-u32 lane casts, residue-class invariant, induction stepping an index by a stride, recursion on o / 2 over powers of two, assert forall with lemma calls, unfolding a folded call by mentioning it, drop_first extensionality, milestones
// GOAL
//   Model: the Warp Shuffle Functions of the CUDA C++ Programming Guide, XOR mode only
//   (__shfl_xor_sync with the full mask 0xffffffff and width 32), and the guide's butterfly
//   reduction example. A warp is 32 lanes, 0..31, all active, in lockstep (in a round every lane
//   reads the values from before that round). The warp's values are a Seq<int> v of length 32;
//   v[l] is lane l's register. o is the laneMask argument of __shfl_xor_sync. xor_lane(l, o)
//   is lane l's partner l ^ o (^ is bitwise exclusive or, on u32). shfl_xor(v, o)[l] = v[xor_lane(l, o)] is what lane l receives, and
//   round_xor(v, o)[l] = v[l] + shfl_xor(v, o)[l] is one pass of value += __shfl_xor_sync(...).
//   rounds_from(v, o) runs the passes at o, o / 2, ..., 1 (rounds_from(v, 0) == v), so the
//   kernel's loop, masks 16, 8, 4, 2, 1, is allreduce(v) = rounds_from(v, 16). sum(s) is
//   s[0] + ... + s[s.len() - 1].
//   Prove warp_allreduce: after the five passes EVERY lane l (0 <= l < 32) holds sum(v), not just
//   lane 0 as in the shuffle-down reduction (M239): an all-reduce.
//   Banned: reveal_with_fuel, compute, compute_only. Unfolding all five rounds and all 32
//   additions by brute force is not the exercise; the residue-class induction is.
// BANNED: reveal_with_fuel, compute, compute_only
//
// GUIDE
//   Entries R1–R7 and worked combinations W1–W2, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The proof fn below has a SKELETON: the order in which those entries are used. The work is in
//   the five milestones at the end of the file.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
// MODELS: PTX ISA, shfl.sync, mode .bfly: j = lane ^ b;
pub open spec fn xor_lane(l: int, o: int) -> int {
    ((l as u32) ^ (o as u32)) as int
}

// MODELS: CUDA C++ Programming Guide, Warp Shuffle Functions: T __shfl_xor_sync(unsigned mask, T var, int laneMask, int width=warpSize);
pub open spec fn shfl_xor(v: Seq<int>, o: int) -> Seq<int> {
    Seq::new(32, |l: int| v[xor_lane(l, o)])
}

// MODELS: CUDA C++ Programming Guide, warpReduce example: value += __shfl_xor_sync(0xffffffff, value, i, 32);
pub open spec fn round_xor(v: Seq<int>, o: int) -> Seq<int> {
    Seq::new(32, |l: int| v[l] + shfl_xor(v, o)[l])
}

// MODELS: CUDA C++ Programming Guide, warpReduce example: for (int i=16; i>=1; i/=2)
pub open spec fn rounds_from(v: Seq<int>, o: int) -> Seq<int>
    decreases o,
{
    if o <= 0 { v } else { rounds_from(round_xor(v, o), o / 2) }
}

// MODELS: CUDA C++ Programming Guide, warpReduce example: the loop starts at i = 16
pub open spec fn allreduce(v: Seq<int>) -> Seq<int> {
    rounds_from(v, 16)
}

pub open spec fn sum(s: Seq<int>) -> int
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { s[0] + sum(s.drop_first()) }
}
// END SPEC

/* SKELETON · warp_allreduce
  Why it holds: after the passes down to o, lane l holds the sum of v over its residue class
  mod o, the lanes j with j % o == l % o. Below the spec, strided(v, r, p) is that sum for the
  class that starts at r (v[r] + v[r + p] + ... below 32), and class_sums(v, w, p) says every
  lane of w holds its class sum mod p. Before any pass each lane is its own class mod 32; after
  the pass at o == 1 there is one class mod 1, the whole warp. One pass at o merges the two
  classes mod 2o that a lane and its partner sit in into one class mod o.
  1. lemma_xor_lane: lane l and its partner, as residues mod 2o. One bit-vector fact on u32
     copies of l, o and 2 * o. That solver sees only its own requires, so pass it the lane
     range, the five values of o, and how the copy of 2 * o is made from the copy of o. Its
     u32 % facts are then the int facts of the ensures, with nothing more to add.          R1 R2
  2. lemma_strided_split: the class mod o from r is the class mod 2o from r plus the class
     mod 2o from r + o. Induction on the start index, stepping it by o (the decreases is
     in the signature).                                                                     R3
  3. lemma_round_inv: prove the class_sums forall for an arbitrary lane l. Milestone 1 says
     which of l and its partner starts its class mod 2o at l % o and which at l % o + o;
     milestone 2, at the right start, adds the two halves. round_xor reads w at the partner,
     and that read alone instantiates the requires there.                                 R4 W1
  4. lemma_rounds_from: recursion on o, stepping to o / 2 (lane_bit(o / 2) holds by itself
     when o > 1). Milestone 3 first. At o == 1 the result is rounds_from(·, 0), which stays
     folded until a line mentions it.                                                    R5 W2
  5. lemma_strided_total: induction on the start index up to 32, against sum of a subrange.
     sum peels the FRONT, so it needs drop_first of the longer subrange to be the shorter.     R6
  6. warp_allreduce: first class_sums(v, v, 32). Each class mod 32 is one lane, but
     strided(v, k, 32) unfolds one level only: mention the next call so it unfolds too.
     Then milestone 4 from o = 16, milestone 5 from index 0, and the whole subrange is v.  R7 R6
  Checkpoints. lemma_xor_lane without the requires tu == ou + ou, or without the five values
  of ou: "bitvector assertion not satisfied". lemma_strided_split without its recursive call: "postcondition not satisfied" on
  its ensures. lemma_round_inv without milestone 1, or without milestone 2: "assertion failed" on
  the assert forall. lemma_rounds_from without milestone 3: "postcondition not satisfied" on its
  ensures, plus "precondition not satisfied" at the recursive call; without the mention at
  o == 1: "Resource limit (rlimit) exceeded" (the verifier keeps unfolding, never closing).
  lemma_strided_total without the drop_first assert: "postcondition not satisfied".
  warp_allreduce without the R7 mention: "assertion failed" on the assert forall; without the
  last =~=: "postcondition not satisfied"; without milestone 4, or without milestone 5:
  "Resource limit (rlimit) exceeded" (the search through sum and strided never finds the fact).
  Try a checkpoint on a copy: `tools/check-file <copy>`.
*/
// BEGIN SPEC
proof fn warp_allreduce(v: Seq<int>, l: int)
    requires
        v.len() == 32,
        0 <= l < 32,
    ensures
        allreduce(v)[l] == sum(v),
// END SPEC
{
    assert forall|k: int| 0 <= k < 32 implies #[trigger] v[k] == strided(v, k % 32, 32) by {
        assert(strided(v, k + 32, 32) == 0);
    }
    lemma_rounds_from(v, v, 16);
    lemma_strided_total(v, 0);
    assert(v.subrange(0, 32) =~= v);
}

// ---- given: used by the milestones (change them together with the milestones) ----------------

/// The masks of the five passes.
pub open spec fn lane_bit(o: int) -> bool {
    o == 1 || o == 2 || o == 4 || o == 8 || o == 16
}

/// v[r] + v[r + p] + v[r + 2p] + ..., over the indices below 32: the sum of the residue class
/// that starts at r. The measure 32 + p - r stays >= 0 at the call (r < 32 there), and drops by p.
pub open spec fn strided(v: Seq<int>, r: int, p: int) -> int
    decreases 32 + p - r,
{
    if r >= 32 || p <= 0 { 0 } else { v[r] + strided(v, r + p, p) }
}

/// Every lane l of w holds the sum of v over l's residue class mod p.
pub open spec fn class_sums(v: Seq<int>, w: Seq<int>, p: int) -> bool {
    forall|l: int| 0 <= l < 32 ==> #[trigger] w[l] == strided(v, l % p, p)
}

// MILESTONE (optional: change or delete)
proof fn lemma_xor_lane(l: int, o: int)
    requires
        0 <= l < 32,
        lane_bit(o),
    ensures
        0 <= xor_lane(l, o) < 32,
        l % (2 * o) < o ==> l % (2 * o) == l % o && xor_lane(l, o) % (2 * o) == l % o + o,
        l % (2 * o) >= o ==> l % (2 * o) == l % o + o && xor_lane(l, o) % (2 * o) == l % o,
{
    let lu = l as u32;
    let ou = o as u32;
    let tu = (2 * o) as u32;
    // WHY: the bit-vector solver sees only these requires, not the fn's lane_bit(o).
    assert(lu ^ ou < 32
        && (lu % tu < ou ==> lu % tu == lu % ou && (lu ^ ou) % tu == lu % ou + ou)
        && (lu % tu >= ou ==> lu % tu == lu % ou + ou && (lu ^ ou) % tu == lu % ou)) by (bit_vector)
        requires
            lu < 32,
            ou == 1 || ou == 2 || ou == 4 || ou == 8 || ou == 16,
            tu == ou + ou;
}

// MILESTONE (optional: change or delete)
proof fn lemma_strided_split(v: Seq<int>, r: int, o: int)
    requires
        o > 0,
    ensures
        strided(v, r, o) == strided(v, r, 2 * o) + strided(v, r + o, 2 * o),
    decreases 32 + o - r,
{
    if r < 32 {
        lemma_strided_split(v, r + o, o);
    }
}

// MILESTONE (optional: change or delete)
proof fn lemma_round_inv(v: Seq<int>, w: Seq<int>, o: int)
    requires
        lane_bit(o),
        class_sums(v, w, 2 * o),
    ensures
        class_sums(v, round_xor(w, o), o),
{
    assert forall|l: int| 0 <= l < 32 implies #[trigger] round_xor(w, o)[l] == strided(v, l % o, o) by {
        lemma_xor_lane(l, o);
        lemma_strided_split(v, l % o, o);
    }
}

// MILESTONE (optional: change or delete)
proof fn lemma_rounds_from(v: Seq<int>, w: Seq<int>, o: int)
    requires
        lane_bit(o),
        class_sums(v, w, 2 * o),
    ensures
        class_sums(v, rounds_from(w, o), 1),
    decreases o,
{
    lemma_round_inv(v, w, o);
    if o > 1 {
        lemma_rounds_from(v, round_xor(w, o), o / 2);
    } else {
        // WHY: rounds_from(round_xor(w, 1), 0) stays folded until a line mentions it.
        assert(rounds_from(round_xor(w, o), 0) == round_xor(w, o));
    }
}

// MILESTONE (optional: change or delete)
proof fn lemma_strided_total(v: Seq<int>, r: int)
    requires
        v.len() == 32,
        0 <= r <= 32,
    ensures
        strided(v, r, 1) == sum(v.subrange(r, 32)),
    decreases 32 - r,
{
    if r < 32 {
        lemma_strided_total(v, r + 1);
        assert(v.subrange(r, 32).drop_first() =~= v.subrange(r + 1, 32));
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Do the milestones in order; each is a few lines. The invariant is class_sums: after the
    passes down to o, lane l holds the sum of its residue class mod o. Bit facts (R1, R2), a
    class splits in two (R3), one pass halves the period (R4, W1), the recursion down to o == 1
    (R5, W2), period 1 is the whole sum (R6), and the start at period 32 (R7).
H2. Milestone 1: one assert by (bit_vector) whose requires carry lu < 32, the five values of
    ou, and tu == ou + ou. Milestone 2: recurse at r + o when r < 32. Milestone 3: assert forall
    over l, calling milestone 1 at (l, o) and milestone 2 at the class start l % o. Milestone 4:
    milestone 3, then recurse at o / 2 when o > 1, else mention rounds_from(round_xor(w, o), 0).
    Milestone 5: recurse at r + 1, plus the drop_first =~= assert. Main: the period-32 start by
    an assert forall that mentions strided(v, k + 32, 32), then milestones 4 and 5, then
    v.subrange(0, 32) =~= v.
H3. lemma_xor_lane:
        let lu = l as u32; let ou = o as u32; let tu = (2 * o) as u32;
        assert(lu ^ ou < 32
            && (lu % tu < ou ==> lu % tu == lu % ou && (lu ^ ou) % tu == lu % ou + ou)
            && (lu % tu >= ou ==> lu % tu == lu % ou + ou && (lu ^ ou) % tu == lu % ou)) by (bit_vector)
            requires lu < 32, ou == 1 || ou == 2 || ou == 4 || ou == 8 || ou == 16, tu == ou + ou;
    lemma_strided_split: if r < 32 { lemma_strided_split(v, r + o, o); }
    lemma_round_inv: assert forall|l: int| 0 <= l < 32 implies
            #[trigger] round_xor(w, o)[l] == strided(v, l % o, o) by {
        lemma_xor_lane(l, o); lemma_strided_split(v, l % o, o); }
    lemma_rounds_from: lemma_round_inv(v, w, o);
        if o > 1 { lemma_rounds_from(v, round_xor(w, o), o / 2); }
        else { assert(rounds_from(round_xor(w, o), 0) == round_xor(w, o)); }
    lemma_strided_total: if r < 32 { lemma_strided_total(v, r + 1);
        assert(v.subrange(r, 32).drop_first() =~= v.subrange(r + 1, 32)); }
    warp_allreduce:
        assert forall|k: int| 0 <= k < 32 implies #[trigger] v[k] == strided(v, k % 32, 32) by {
            assert(strided(v, k + 32, 32) == 0); }
        lemma_rounds_from(v, v, 16); lemma_strided_total(v, 0); assert(v.subrange(0, 32) =~= v);
*/
