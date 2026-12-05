// M239 | Warp shuffle-down reduction | 15-20 min | =~= on subranges, lemma with a forall requires, generalized helper, induction over powers of two (decreases o, recursion on o / 2), one-element base case
// GOAL
//   Model: warpReduceSum from NVIDIA's blog 'Faster Parallel Reductions on Kepler', reduced to
//   __shfl_down_sync(0xffffffff, val, offset) on one full warp: 32 lanes, all active, in lockstep
//   (in a round every lane reads the values from before that round). The warp's values are a
//   Seq<int> v of length 32; v[l] is lane l's val. shfl_down(v, o)[l] is what lane l receives at
//   offset o: v[l + o] when lane l + o exists (l + o < 32), else lane l's own v[l].
//   round(v, o) is one pass of the loop body val += __shfl_down_sync(..., val, o): lane l ends with
//   v[l] + shfl_down(v, o)[l]. reduce(v, o) runs the passes at offsets o, o / 2, ..., 1
//   (reduce(v, 0) == v), so the kernel's loop, offsets 16, 8, 4, 2, 1, is reduce(v, 16). sum(s) is
//   the sum of the entries of s. lemma_sum_concat and lemma_sum_add are given, already proved.
//   (1) lemma_round_halves: for 1 <= o <= 16, the first o lanes after round(v, o) hold the same
//   total as the first 2 * o lanes before it.
//   (2) warp_reduce: after reduce(v, 16), lane 0 holds sum(v).
//   Banned: reveal_with_fuel, and reveal_hide_, the call it expands to. With fuel 6 for reduce and
//   33 for sum the verifier unfolds all five rounds and all 32 additions and proves warp_reduce by
//   brute force. The SKELETON proves it by induction over the offsets; stepping through the five
//   rounds by hand, one lemma_round_halves call per round, is also accepted.
// BANNED: reveal_with_fuel, reveal_hide_
//
// GUIDE
//   Entries R1–R4 and worked combinations W1–W2, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   Each proof fn below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
// MODELS: NVIDIA blog 'Faster Parallel Reductions on Kepler', warpReduceSum: __shfl_down_sync(0xffffffff, val, offset)
pub open spec fn shfl_down(v: Seq<int>, o: int) -> Seq<int> {
    Seq::new(32, |l: int| if l + o < 32 { v[l + o] } else { v[l] })
}

// MODELS: NVIDIA blog 'Faster Parallel Reductions on Kepler', warpReduceSum: val += __shfl_down_sync(0xffffffff, val, offset);
pub open spec fn round(v: Seq<int>, o: int) -> Seq<int> {
    Seq::new(32, |l: int| v[l] + shfl_down(v, o)[l])
}

// MODELS: NVIDIA blog 'Faster Parallel Reductions on Kepler', warpReduceSum: for (int offset = warpSize/2; offset > 0; offset /= 2)
pub open spec fn reduce(v: Seq<int>, o: nat) -> Seq<int>
    decreases o,
{
    if o == 0 { v } else { reduce(round(v, o as int), o / 2) }
}

// MODELS: NVIDIA blog 'Faster Parallel Reductions on Kepler', warpReduceSum: return val; (lane 0 holds the warp's sum)
pub open spec fn sum(s: Seq<int>) -> int
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { sum(s.drop_last()) + s.last() }
}

// Given, already proved: the sum of a concatenation is the sum of the parts.
proof fn lemma_sum_concat(a: Seq<int>, b: Seq<int>)
    ensures
        sum(a + b) == sum(a) + sum(b),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
    } else {
        lemma_sum_concat(a, b.drop_last());
        assert((a + b).drop_last() =~= a + b.drop_last());
    }
}

// Given, already proved: if c is a and b added entry by entry, sum(c) is sum(a) + sum(b).
proof fn lemma_sum_add(c: Seq<int>, a: Seq<int>, b: Seq<int>)
    requires
        a.len() == c.len(),
        b.len() == c.len(),
        forall|i: int| 0 <= i < c.len() ==> #[trigger] c[i] == a[i] + b[i],
    ensures
        sum(c) == sum(a) + sum(b),
    decreases c.len(),
{
    if c.len() > 0 {
        lemma_sum_add(c.drop_last(), a.drop_last(), b.drop_last());
    }
}
// END SPEC

/* SKELETON · lemma_round_halves
  For a lane l < o, lane l + o < 2 * o <= 32 exists, so after the round lane l holds
  v[l] + v[l + o]: the first o lanes are the low half v[0 .. o) plus the high half v[o .. 2 * o),
  entry by entry.
  1. Turn that into sums with lemma_sum_add: it gives sum of the first o lanes after the round
     as sum(low half) + sum(high half). Its forall requires holds by itself, once you pick the
     three sequences that make it true.                                                       R2
  2. lemma_sum_concat on the two halves gives sum(low + high) == sum(low) + sum(high).        R1
  3. Show low + high is the 2 * o prefix of v, with =~=.                                      R1
  Checkpoints. Without step 1, step 2 or step 3: "postcondition not satisfied" on the ensures.
  With step 1 given three sequences that do not make its forall true (the low half twice, for
  example): "precondition not satisfied" on the lemma_sum_add call, as well. Try a checkpoint
  on a copy of this file: `tools/check-file <copy>` verifies it as it stands.
*/
// BEGIN SPEC
proof fn lemma_round_halves(v: Seq<int>, o: int)
    requires
        v.len() == 32,
        1 <= o <= 16,
    ensures
        sum(round(v, o).subrange(0, o)) == sum(v.subrange(0, 2 * o)),
// END SPEC
{
    lemma_sum_add(round(v, o).subrange(0, o), v.subrange(0, o), v.subrange(o, 2 * o));
    lemma_sum_concat(v.subrange(0, o), v.subrange(o, 2 * o));
    assert(v.subrange(0, o) + v.subrange(o, 2 * o) =~= v.subrange(0, 2 * o));
}

/* SKELETON · warp_reduce
  reduce(v, 16) is reduce(round(v, 16), 8): after one round the warp holds a different sequence,
  and its lanes 16..31 hold leftovers that later rounds still read but lane 0 never needs. So
  prove a general fact about any warp by induction, and use it once at o = 16. Only a prefix
  matters:
  0. Your own proof fn (W2): for every length-32 w and o in {1, 2, 4, 8, 16} (a disjunction in
     `requires`), lane 0 of reduce(w, o) holds the sum of the first 2 * o entries of w, with
     `decreases o`. Its body, by cases:                                                       R4
     o > 1:  lemma_round_halves for this round: the first o lanes of round(w, o) carry that
             sum (W1). Then the recursive call on the next warp, round(w, o), at o / 2: lane 0
             of reduce(w, o) holds the sum of its first 2 * (o / 2) == o lanes.               R4
     o == 1: lemma_round_halves again. reduce(w, 1) unfolds by itself one level, to reduce at
             (round(w, 1), 0), and stops there: mention that term. The sum of the one-lane
             prefix also unfolds only one level: mention sum at its empty rest.               R3
  1. Call it at o = 16: lane 0 holds the sum of the first 32 entries of v.                    W2
  2. The first 32 entries of v are v (=~=).                                                   R1
  Checkpoints. In the helper, without any one of its five steps (either lemma_round_halves
  call, the recursive call, either mention): "postcondition not satisfied" on the helper's
  ensures. In warp_reduce, without step 1 or without step 2: "postcondition not satisfied" on
  reduce(v, 16)[0] == sum(v).
*/
// BEGIN SPEC
proof fn warp_reduce(v: Seq<int>)
    requires
        v.len() == 32,
    ensures
        reduce(v, 16)[0] == sum(v),
// END SPEC
{
    lemma_reduce_prefix(v, 16);
    assert(v.subrange(0, 32) =~= v);
}

// WHY: the helper is about any length-32 w, because each round changes the sequence; and only
// lanes [0, 2 * o) feed lane 0 in the rounds still to come.
proof fn lemma_reduce_prefix(w: Seq<int>, o: nat)
    requires
        w.len() == 32,
        o == 1 || o == 2 || o == 4 || o == 8 || o == 16,
    ensures
        reduce(w, o)[0] == sum(w.subrange(0, 2 * o as int)),
    decreases o,
{
    if o == 1 {
        lemma_round_halves(w, 1);
        assert(reduce(round(w, 1), 0) == round(w, 1));
        assert(sum(round(w, 1).subrange(0, 1).drop_last()) == 0);
    } else {
        lemma_round_halves(w, o as int);
        lemma_reduce_prefix(round(w, o as int), o / 2);
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. (1) The first o lanes after the round are two halves of v's 2 * o prefix added entry by
    entry: lemma_sum_add turns that into a sum of sums (R2), lemma_sum_concat glues the halves
    (R1). (2) Induct on o over the powers of two with a helper of your own, about any length-32
    w and only the prefix that lane 0 still depends on (R4, W2).
H2. (1) lemma_sum_add with c the round's first o lanes, a = v.subrange(0, o),
    b = v.subrange(o, 2 * o); then lemma_sum_concat(a, b) and a + b =~= v.subrange(0, 2 * o).
    (2) Helper: reduce(w, o)[0] == sum(w.subrange(0, 2 * o)) for o in {1, 2, 4, 8, 16}. Both
    cases call lemma_round_halves(w, o). For o > 1, recurse on round(w, o) and o / 2. For
    o == 1, assert reduce(round(w, 1), 0) == round(w, 1) and the sum of the empty rest (R3).
    warp_reduce: the helper at 16, then v.subrange(0, 32) =~= v.
H3. (1) lemma_sum_add(round(v, o).subrange(0, o), v.subrange(0, o), v.subrange(o, 2 * o));
        lemma_sum_concat(v.subrange(0, o), v.subrange(o, 2 * o));
        assert(v.subrange(0, o) + v.subrange(o, 2 * o) =~= v.subrange(0, 2 * o));
    (2) proof fn lemma_reduce_prefix(w: Seq<int>, o: nat)
            requires w.len() == 32, o == 1 || o == 2 || o == 4 || o == 8 || o == 16,
            ensures reduce(w, o)[0] == sum(w.subrange(0, 2 * o as int)),
            decreases o,
        { if o == 1 { lemma_round_halves(w, 1);
                      assert(reduce(round(w, 1), 0) == round(w, 1));
                      assert(sum(round(w, 1).subrange(0, 1).drop_last()) == 0); }
          else { lemma_round_halves(w, o as int);
                 lemma_reduce_prefix(round(w, o as int), o / 2); } }
        warp_reduce: lemma_reduce_prefix(v, 16); assert(v.subrange(0, 32) =~= v);
*/
