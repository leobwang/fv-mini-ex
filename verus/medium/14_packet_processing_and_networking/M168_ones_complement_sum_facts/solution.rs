// M168 | Why the checksum verifies | 15-20 min | induction on Seq via drop_last, % by a literal, assert forall … implies, Seq::update vs drop_last, combining lemmas, the +0/-0 corner
// GOAL
//   Why does the receiver's check pass? An IPv4 header (RFC 791) is a sequence s of 16-bit
//   words, and word 5 is its checksum (RFC 1071). The sender sets word 5 to 0, adds the words in
//   one's complement, and stores c = 0xFFFF minus that sum; the receiver adds all the words, c
//   included, and accepts when the result is 0xFFFF. oc_add(a, b) is one's-complement addition
//   (a + b, minus 0xFFFF when a + b > 0xFFFF); ocsum(s) folds oc_add over s from the left,
//   starting at 0; sum(s) is the same fold with plain +; s.update(k, v) is s with word k
//   replaced by v. Prove (1) lemma_ocsum_facts: 0 <= ocsum(s) <= 0xFFFF, ocsum(s) and sum(s)
//   leave the same remainder mod 0xFFFF, and ocsum(s) == 0 exactly when every word is 0;
//   (2) lemma_sum_update: writing v at word k changes sum(s) by v - s[k]; (3) lemma_header_verifies:
//   the receiver's sum of the filled header is 0xFFFF. In one's complement both 0 ("+0") and
//   0xFFFF ("-0") stand for zero; the remainder cannot tell them apart, and (3) must show the sum
//   is the second. Subset: a 10-word header (20 bytes; IHL, the Internet Header Length in
//   32-bit words, is 5, so there are no options), checksum at word 5 (the length 10 only makes
//   word 5 exist), words as u16 values (no byte buffer, no `!`). ocsum and sum are this topic's
//   folds over a word sequence; later problems reuse them.
//
// GUIDE
//   Entries R1–R7 and worked combinations W1–W2, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The three lemmas below have SKELETONs: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · lemma_ocsum_facts
  1. The proof is an induction on s that peels off the last word. Add `decreases s.len(),` on
     its own line between `// END SPEC` and `{` (outside the frozen region).                   R1
  2. When s is not empty, the rest needs the three facts for s.drop_last() (the induction
     hypothesis). Given them, the range and the remainder of ocsum(s) follow with nothing more:
     oc_add of a value in 0 ..= 0xFFFF and a u16 word lands in 0 ..= 0xFFFF, and it differs
     from the plain sum by 0 or by 0xFFFF, which keeps the remainder mod 0xFFFF.           R1, R2
  3. The zero clause from left to right, in the case ocsum(s) == 0. oc_add of two values >= 0
     is 0 only when both are 0 (a sum above 0xFFFF minus 0xFFFF is still positive), so the
     hypothesis says every word of s.drop_last() is 0, and s.last() is 0. The goal says the
     same over the indices of s: move the statement across, using the indices where s and
     s.drop_last() agree.                                                                R3, W1
     The direction from right to left needs nothing.
  Checkpoints (try them on a copy with `tools/check-file <copy>`). Without the induction
  hypothesis of step 2: "postcondition not satisfied" on the range clause, "assertion failed" on
  the assert forall of step 3, and the note "function body check: not all errors may have been
  reported; rerun with a higher value for --multiple-errors". Without the link inside that
  assert forall: "assertion failed" on it. Without the `decreases`: "recursive function must
  have a decreases clause" (Verus stops before verifying).
*/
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

proof fn lemma_ocsum_facts(s: Seq<u16>)
    ensures
        0 <= ocsum(s) <= 0xFFFF,
        ocsum(s) % 0xFFFF == sum(s) % 0xFFFF,
        ocsum(s) == 0 <==> (forall|i: int| 0 <= i < s.len() ==> s[i] == 0),
// END SPEC
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_ocsum_facts(s.drop_last());
        if ocsum(s) == 0 {
            // WHY: the hypothesis is about s.drop_last()[i]; the goal mentions only s[i]
            assert forall|i: int| 0 <= i < s.len() implies s[i] == 0 by {
                if i < s.len() - 1 {
                    assert(s.drop_last()[i] == s[i]);
                }
            }
        }
    }
}

/* SKELETON · lemma_sum_update
  1. Induction on s again, with its own `decreases` between `// END SPEC` and `{`.              R1
  2. sum unfolds one level by itself: sum(s.update(k, v)) is the sum of s.update(k, v) without
     its last word, plus its last word. The work is to say what that shorter sequence is, and
     the answer depends on where k sits: split into two cases.                           R4, W2
  3. k is the last index: the last word is v, and the shorter sequence has the same entries as
     one whose sum the ensures already mentions. Tell the verifier so.                       R4
  4. k is earlier: the last word is the one s has, and the shorter sequence has the same entries
     as an update of a shorter sequence, the kind the induction hypothesis is about. Tell the
     verifier so, and bring in that hypothesis.                                          R1, R4
  Checkpoints. Without the link of either case, or without the induction hypothesis in step 4:
  "postcondition not satisfied" on the ensures.
*/
// BEGIN SPEC
proof fn lemma_sum_update(s: Seq<u16>, k: int, v: u16)
    requires
        0 <= k < s.len(),
    ensures
        sum(s.update(k, v)) == sum(s) - s[k] + v,
// END SPEC
    decreases s.len(),
{
    if k == s.len() - 1 {
        assert(s.update(k, v).drop_last() =~= s.drop_last());
    } else {
        // WHY: update and drop_last do not commute by themselves; =~= compares the entries
        assert(s.update(k, v).drop_last() =~= s.drop_last().update(k, v));
        lemma_sum_update(s.drop_last(), k, v);
    }
}

/* SKELETON · lemma_header_verifies
  Write t for s.update(5, 0), the header the sender adds up, and u for s.update(5, c), the
  header as sent. Spec fns treat t, u and every other spelling as separate terms. The ensures
  needs the four facts below, and none of them is known until you supply it.
  1. The remainder of ocsum(t) mod 0xFFFF is that of sum(t). (The range of ocsum(t) already
     follows from the requires, since c is a u16; this step is for the remainder.)            R5
  2. sum(u) == sum(t) - t[5] + c, where t[5] == 0. The update lemma states this for a
     sequence that is spelled differently from u but has the same entries.              R5, R6
  3. ocsum(u) lies in 0 ..= 0xFFFF and has the remainder of sum(u). With 1 and 2,
     sum(u) == sum(t) + 0xFFFF - ocsum(t), whose remainder mod 0xFFFF is 0; so ocsum(u) is
     0 or 0xFFFF.                                                                       R2, R5
  4. ocsum(u) is not 0 ("+0"). If it were, every word of u would be 0 (the zero clause for u),
     word 5, which is c, included; but c == 0 makes u the same sequence as t, and then
     ocsum(u) == ocsum(t) == 0xFFFF - c == 0xFFFF, not 0. The verifier does this case by itself
     once word 5 of u is in front of it.                                                     R7
  Checkpoints. Without any one of these (fact 1, fact 2 or its link, fact 3, or word 5 of u in
  step 4): "postcondition not satisfied" on the ensures.
*/
// BEGIN SPEC
proof fn lemma_header_verifies(s: Seq<u16>, c: u16)
    requires
        s.len() == 10,
        c == 0xFFFF - ocsum(s.update(5, 0)),
    ensures
        ocsum(s.update(5, c)) == 0xFFFF,
// END SPEC
{
    lemma_ocsum_facts(s.update(5, 0));
    lemma_ocsum_facts(s.update(5, c));
    lemma_sum_update(s.update(5, 0), 5, c);
    assert(s.update(5, 0).update(5, c) =~= s.update(5, c));
    // WHY: remainder 0 and the range leave 0 or 0xFFFF; word 5 rules out 0 ("+0")
    assert(s.update(5, c)[5] == c);
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Two inductions on s that peel off the last word (R1; W1 and W2 show the move on other
    shapes), then a theorem that only calls the two lemmas on the right sequences (R5, R6). Its
    last step is a remainder plus a range (R2), and one word of u that is visibly nonzero or not
    (R7).
H2. lemma_ocsum_facts: decreases s.len(); if s is not empty, the recursive call on
    s.drop_last(); under `if ocsum(s) == 0`, an assert forall over the indices of s, linking
    s[i] and s.drop_last()[i] for i < s.len() - 1 (R3). lemma_sum_update: k == s.len() - 1 or
    not; one `=~=` per case, and the recursive call in the second (R4, W2).
    lemma_header_verifies: lemma_ocsum_facts on t and on u, lemma_sum_update on t at 5 with c,
    the `=~=` between t.update(5, c) and u (R6), and an assert about u[5] (R7).
H3. lemma_ocsum_facts: if s.len() > 0 { lemma_ocsum_facts(s.drop_last()); if ocsum(s) == 0 {
        assert forall|i: int| 0 <= i < s.len() implies s[i] == 0 by {
            if i < s.len() - 1 { assert(s.drop_last()[i] == s[i]); } } } }
    lemma_sum_update: if k == s.len() - 1 { assert(s.update(k, v).drop_last() =~= s.drop_last()); }
        else { assert(s.update(k, v).drop_last() =~= s.drop_last().update(k, v));
               lemma_sum_update(s.drop_last(), k, v); }
    lemma_header_verifies: lemma_ocsum_facts(s.update(5, 0)); lemma_ocsum_facts(s.update(5, c));
        lemma_sum_update(s.update(5, 0), 5, c);
        assert(s.update(5, 0).update(5, c) =~= s.update(5, c)); assert(s.update(5, c)[5] == c);
*/
