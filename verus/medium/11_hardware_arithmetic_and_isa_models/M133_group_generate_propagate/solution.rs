// M133 | Group generate and propagate | 15-20 min | structs in spec code, induction with a changing argument, Seq concatenation, =~=, lemmas called at chosen arguments
// GOAL
//   Bits are a Seq<bool>, least significant bit first. full_add(a, b, c) = (sum bit a xor b xor c,
//   carry: at least two of a, b, c true). ripple(a, b, cin) chains a.len() full adders from bit 0
//   up, each carry feeding the next, and returns (sum bits, carry out); ripple_cout(a, b, cin) is
//   that carry out. A block of bit positions generates (g) when it sends out a carry even with
//   carry-in false, and propagates (p) when its carry out equals its carry-in, whichever that is (so
//   a block that generates does not propagate); GP { g, p } is the pair.
//   Position i alone has g = a[i] && b[i], p = a[i] xor b[i]. comb(hi, lo) is the pair of block lo
//   with block hi above it: g = hi.g || (hi.p && lo.g), p = hi.p && lo.p. group(a, b) combines all
//   positions, bit 0 lowest; the empty block has g = false, p = true. For a.len() == b.len()
//   (a1, b1 and a2, b2 likewise), prove:
//   (1) cout_lookahead: the carry out is group(a, b).g || (group(a, b).p && cin);
//   (2) group_concat: the block a1 + a2 (a2's bits above a1's) has the pair
//       comb(group(a2, b2), group(a1, b1));
//   (3) cout_concat: the carry out of a1 + a2 is the carry out of a2 with, as its carry-in, the
//       carry out of a1.
//
// GUIDE
//   Entries R1–R4 and worked combinations W1–W2, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   Each proof fn below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · cout_lookahead
  An induction on the width that follows ripple's recursion.
  1. Split as ripple does: if a.len() == 0 { base } else { step }.
  2. Base. Both sides reduce to cin. Nothing to add.
  3. Step. ripple feeds bit 0's carry, full_add(a[0], b[0], cin).1, into the tails. The
     hypothesis you need is the lemma for the tails with THAT carry in place of cin: call the
     lemma at the new value, written as a spec expression.                                     R1
  4. Step. What is left is boolean algebra on the fields of comb's result: automatic.          R2
  Checkpoints. Without the step-3 call, or with cin passed in place of bit 0's carry:
  "postcondition not satisfied" on the ensures. Try a checkpoint on a copy of this file:
  `tools/check-file <copy>` verifies it as it stands.
*/
// BEGIN SPEC
spec fn full_add(a: bool, b: bool, c: bool) -> (bool, bool) {
    (a ^ b ^ c, (a && b) || (c && (a ^ b)))
}

spec fn ripple(a: Seq<bool>, b: Seq<bool>, cin: bool) -> (Seq<bool>, bool)
    decreases a.len(),
{
    if a.len() == 0 {
        (Seq::empty(), cin)
    } else {
        let (s, c) = full_add(a[0], b[0], cin);
        let (rest, cout) = ripple(a.drop_first(), b.drop_first(), c);
        (seq![s] + rest, cout)
    }
}

spec fn ripple_cout(a: Seq<bool>, b: Seq<bool>, cin: bool) -> bool {
    ripple(a, b, cin).1
}

struct GP {
    g: bool,
    p: bool,
}

spec fn comb(hi: GP, lo: GP) -> GP {
    GP { g: hi.g || (hi.p && lo.g), p: hi.p && lo.p }
}

spec fn group(a: Seq<bool>, b: Seq<bool>) -> GP
    decreases a.len(),
{
    if a.len() == 0 {
        GP { g: false, p: true }
    } else {
        comb(group(a.drop_first(), b.drop_first()), GP { g: a[0] && b[0], p: a[0] ^ b[0] })
    }
}

proof fn cout_lookahead(a: Seq<bool>, b: Seq<bool>, cin: bool)
    requires
        a.len() == b.len(),
    ensures
        ripple_cout(a, b, cin) == (group(a, b).g || (group(a, b).p && cin)),
    decreases a.len(),
// END SPEC
{
    if a.len() > 0 {
        // WHY: ripple passes bit 0's carry to the tails, not cin; the hypothesis must be at that carry.
        cout_lookahead(a.drop_first(), b.drop_first(), full_add(a[0], b[0], cin).1);
    }
}

/* SKELETON · group_concat
  An induction on the low block a1 (with b1), keeping a2 and b2 fixed.                    R1, W1
  1. Base, a1.len() == 0. Then b1 is empty too, a1 + a2 is a2, and comb with the empty block's
     pair changes nothing. Nothing to add.                                                     R2
  2. Step. The hypothesis for the tails of a1 and b1, with the same a2 and b2.                 R1
  3. Step. group peels off the first bit. It unfolds on a1 + a2 only once the verifier knows
     what dropping the first bit of a1 + a2 leaves; say so for a1 + a2 and for b1 + b2.        R3
  4. Step. Regrouping comb(comb(x, y), z) into comb(x, comb(y, z)) is automatic.              R2
  Checkpoints. Without step 2, or without either step-3 fact: "postcondition not satisfied" on
  the ensures; the ✔/✘ tree marks both fields, .g and .p.
*/
// BEGIN SPEC
proof fn group_concat(a1: Seq<bool>, a2: Seq<bool>, b1: Seq<bool>, b2: Seq<bool>)
    requires
        a1.len() == b1.len(),
        a2.len() == b2.len(),
    ensures
        group(a1 + a2, b1 + b2) == comb(group(a2, b2), group(a1, b1)),
    decreases a1.len(),
// END SPEC
{
    if a1.len() > 0 {
        group_concat(a1.drop_first(), a2, b1.drop_first(), b2);
        // WHY: group peels the first bit; without these, group(a1 + a2, ..) does not reach the tails.
        assert((a1 + a2).drop_first() =~= a1.drop_first() + a2);
        assert((b1 + b2).drop_first() =~= b1.drop_first() + b2);
    }
}

/* SKELETON · cout_concat
  No induction: the two lemmas above are tools, each called at arguments you choose.      R4, W2
  1. Turn every carry out in the ensures into its pair formula: one call of cout_lookahead per
     ripple_cout, at that ripple_cout's own arguments. One of them has a spec value (a carry
     out) as its carry-in.                                                                      R4
  2. Relate the whole block's pair to the two blocks' pairs with group_concat.                R4
  3. The boolean algebra that is left is automatic.                                           R2
  Checkpoints. Without any one of the calls: "postcondition not satisfied" on the ensures.
*/
// BEGIN SPEC
proof fn cout_concat(a1: Seq<bool>, a2: Seq<bool>, b1: Seq<bool>, b2: Seq<bool>, cin: bool)
    requires
        a1.len() == b1.len(),
        a2.len() == b2.len(),
    ensures
        ripple_cout(a1 + a2, b1 + b2, cin) == ripple_cout(a2, b2, ripple_cout(a1, b1, cin)),
// END SPEC
{
    cout_lookahead(a1 + a2, b1 + b2, cin);
    group_concat(a1, a2, b1, b2);
    cout_lookahead(a1, b1, cin);
    // WHY: the carry-in here is a spec value, the low block's carry out.
    cout_lookahead(a2, b2, ripple_cout(a1, b1, cin));
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. (1) and (2) are inductions that peel off bit 0, as ripple and group do (R1, W1); (3) needs
    no induction, only calls of (1) and (2) (R4, W2).
H2. (1): in the step, call the lemma on the tails with bit 0's carry as the carry-in. (2): induct
    on a1; in the step, call the lemma on the tails of a1 and b1, and tell the verifier what
    a1 + a2 and b1 + b2 drop to (R3); the base and the comb regrouping are free (R2). (3): call (1)
    once for each of the three ripple_cout terms, and (2) once on the whole block.
H3. (1) if a.len() > 0 { cout_lookahead(a.drop_first(), b.drop_first(), full_add(a[0], b[0], cin).1); }
    (2) else branch:  group_concat(a1.drop_first(), a2, b1.drop_first(), b2);
                      assert((a1 + a2).drop_first() =~= a1.drop_first() + a2);  (and for b1 + b2)
    (3) cout_lookahead(a1 + a2, b1 + b2, cin);  group_concat(a1, a2, b1, b2);
        cout_lookahead(a1, b1, cin);  and cout_lookahead on a2, b2 with carry-in ripple_cout(a1, b1, cin).
*/
