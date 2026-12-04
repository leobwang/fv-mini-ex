// M135 | Carry-save accumulation | 15-20 min | 3:2 compressor, by (bit_vector) on let names, wrap congruence, loop refining a spec fold, proof block in exec
// GOAL
//   Words are u32. wrap(x) = x mod 2^32 as a u32, the meaning of a 32-bit result. csa(x, y, z) is
//   a carry-save adder (a 3:2 compressor): 32 full adders side by side with no carry chain, giving
//   a sum word x ^ y ^ z and a carry word: the bitwise majority of x, y, z (bit i set when at least
//   two of them have bit i set), then shifted left one place, so the carry out of bit i lands in
//   bit i + 1 and the carry out of bit 31 is dropped. csa_fold(v) feeds the words of v into a
//   carry-save accumulator (sum register, carry register), both starting at 0; sum(v) is the
//   integer total. Prove csa_fold_correct: the two registers add up to the total mod 2^32. Then
//   implement accumulate with a loop: it returns exactly the registers csa_fold describes, and
//   (by the lemma) their wrapped sum is the wrapped total.
//
// GUIDE
//   Entries R1–R6 and worked combinations W1–W2, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   Each function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · csa_fold_correct
  An induction on v that follows csa_fold's own recursion, which peels the LAST word.
  1. Split as csa_fold does: if v.len() == 0 { base } else { step }. The base needs nothing.      R1
  2. Step. Name the prefix's pair and the last word with lets (tuple lets as in M132), so the
     next steps can mention them as plain u32 words.
  3. Step. The induction hypothesis: the lemma on the prefix v.drop_last().                       R1
  4. Step. The compressor's identity: one bit_vector assert about the three named words, with
     no `requires`, since it holds for all words. State it with wrap on both sides.            R2 R3
  5. Step. Joining 4 to the hypothesis is congruence mod 2^32: nothing to write.                  R4
  Checkpoints. Without step 3, or without step 4: "postcondition not satisfied" on the ensures.
  With the identity stated exactly (no wrap): "bitvector assertion not satisfied", since the
  shifted carry word dropped its top bit. With `(e) as u32` for each wrap(e): the assert
  verifies, then "postcondition not satisfied". With v.last() inside the bit_vector assert in
  place of a let name: Verus stops before verifying, "unsupported for bit-vector". Try a
  checkpoint on a copy of this file: `tools/check-file <copy>` verifies it as it stands.
*/
// BEGIN SPEC
spec fn wrap(x: int) -> u32 {
    (x % 0x1_0000_0000) as u32
}

spec fn csa(x: u32, y: u32, z: u32) -> (u32, u32) {
    (x ^ y ^ z, ((x & y) | (x & z) | (y & z)) << 1u32)
}

spec fn csa_fold(v: Seq<u32>) -> (u32, u32)
    decreases v.len(),
{
    if v.len() == 0 {
        (0, 0)
    } else {
        let (s, c) = csa_fold(v.drop_last());
        csa(s, c, v.last())
    }
}

spec fn sum(v: Seq<u32>) -> int
    decreases v.len(),
{
    if v.len() == 0 { 0 } else { sum(v.drop_last()) + v.last() }
}

proof fn csa_fold_correct(v: Seq<u32>)
    ensures
        wrap(csa_fold(v).0 + csa_fold(v).1) == wrap(sum(v)),
    decreases v.len(),
// END SPEC
{
    if v.len() == 0 {
        // base: both registers are 0 and the total is 0
    } else {
        let (s, c) = csa_fold(v.drop_last());
        let z = v.last();
        csa_fold_correct(v.drop_last());
        // WHY: the carry word dropped its top bit, so the identity holds only mod 2^32: state it
        // with wrap, the form the ensures uses. The names are plain words to the bv solver.
        assert(wrap((s ^ c ^ z) + (((s & c) | (s & z) | (c & z)) << 1u32)) == wrap(s + c + z))
            by (bit_vector);
    }
}

/* SKELETON · accumulate
  1. Two u32 registers, both 0, and one loop: for i in 0..v.len().                                R5
  2. Invariant: the registers hold csa_fold of the prefix read so far, as one pair equality.      R5
  3. Body: unfold csa_fold one word on the longer prefix (an =~= on drop_last, as in M037), then
     compute the new pair with exec ^, &, | and << 1u32: they mean what spec code means.          R5
  4. After the loop: turn the prefix v@.subrange(0, v.len() as int) into v@ (=~=).                R5
  5. The second ensures is the lemma's: call it on v@ inside a proof block.                       R6
  Checkpoints. Without the invariant, or without step 4: "postcondition not satisfied" on the
  first clause and on the second. Without the unfold in step 3: "invariant not satisfied at end
  of loop body". Without step 5: "postcondition not satisfied" on the second clause only.
*/
// BEGIN SPEC
fn accumulate(v: &Vec<u32>) -> (r: (u32, u32))
    ensures
        r == csa_fold(v@),
        wrap(r.0 + r.1) == wrap(sum(v@)),
// END SPEC
{
    let mut s: u32 = 0;
    let mut c: u32 = 0;
    for i in 0..v.len()
        invariant
            (s, c) == csa_fold(v@.subrange(0, i as int)),
    {
        // WHY: csa_fold peels the last word; without this it does not unfold on the longer prefix.
        assert(v@.subrange(0, i + 1).drop_last() =~= v@.subrange(0, i as int));
        let z = v[i];
        let s2 = s ^ c ^ z;
        let c2 = ((s & c) | (s & z) | (c & z)) << 1u32;
        s = s2;
        c = c2;
    }
    assert(v@.subrange(0, v.len() as int) =~= v@);
    proof {
        csa_fold_correct(v@);
    }
    (s, c)
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Both holes follow csa_fold, which peels the last word: the lemma by induction on
    v.drop_last() (R1, W1), the loop by keeping the pair equal to the fold of the prefix (R5, W2).
H2. Lemma step: name the prefix's pair and v.last() with lets, call the lemma on the prefix, and
    prove the compressor identity for the three names in one bit_vector assert with no requires,
    wrap on both sides (R2, R3). The rest is congruence (R4). Loop: invariant on the pair, the
    drop_last =~= in the body, the full-prefix =~= after the loop, then the lemma in a proof
    block (R6).
H3. Lemma step, after `let (s, c) = csa_fold(v.drop_last()); let z = v.last();` and the call:
        assert(wrap((s ^ c ^ z) + (((s & c) | (s & z) | (c & z)) << 1u32)) == wrap(s + c + z))
            by (bit_vector);
    Loop: invariant (s, c) == csa_fold(v@.subrange(0, i as int)),
          body: assert(v@.subrange(0, i + 1).drop_last() =~= v@.subrange(0, i as int));
          after: assert(v@.subrange(0, v.len() as int) =~= v@);  proof { csa_fold_correct(v@); }
*/
