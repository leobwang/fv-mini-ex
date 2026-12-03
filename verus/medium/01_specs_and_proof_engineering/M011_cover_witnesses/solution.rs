// M011 | Cover relations: witnesses for ∀∃ | 10-15 min | exists, choose, assert forall, triggers, Seq concatenation
// GOAL
//   has_ge(x, b): some entry of b is >= x. covers(a, b): every entry of a has such an entry in
//   b, a "for all i, there exists j" (∀∃) relation. The exists is wrapped in the named
//   predicate has_ge, and covers triggers on has_ge(a[i], b). Prove that covers is transitive,
//   and that appending the same sequence c to both sides keeps it: covers(a + c, b + c).
// BANNED: rlimit
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The two proof fns below have SKELETONs: the order in which those entries are used.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
spec fn has_ge(x: int, b: Seq<int>) -> bool {
    exists|j: int| 0 <= j < b.len() && x <= #[trigger] b[j]
}

spec fn covers(a: Seq<int>, b: Seq<int>) -> bool {
    forall|i: int| 0 <= i < a.len() ==> #[trigger] has_ge(a[i], b)
}
// END SPEC

/* SKELETON · lemma_covers_trans
  covers(a, c) is a forall over i whose every instance has_ge(a[i], c) is an exists.
  1. assert forall over the indices i of a, with has_ge(a[i], c) after implies (and as its
     trigger): the block proves one instance, for an arbitrary i in range.                      R4
  2. In the block, assert has_ge(a[i], b). The term has_ge(a[i], b) is the trigger of the
     hypothesis covers(a, b): writing it fires the hypothesis at i, so the exists "some j in
     range with a[i] <= b[j]" becomes known.                                                    R1
  3. Name that witness: let j = choose|j: int| <the body of has_ge(a[i], b)>;. choose promises
     its condition for j because step 2 made the exists known.                                  R3
  4. Fire covers(b, c) at j the same way: assert has_ge(b[j], c). Nothing more is needed: the
     unnamed witness k of that exists has b[j] <= c[k], and its term c[k] is the trigger of
     the goal's exists, so has_ge(a[i], c) follows (R2 without writing the term yourself).      R1
  Checkpoints. Without step 2: "assertion failed" on step 4's has_ge(b[j], c) and on the
  assert forall's has_ge(a[i], c). Without step 4: "assertion failed" on has_ge(a[i], c) in
  the assert forall. With an empty body: "postcondition not satisfied" on covers(a, c).
*/
// BEGIN SPEC
proof fn lemma_covers_trans(a: Seq<int>, b: Seq<int>, c: Seq<int>)
    requires
        covers(a, b),
        covers(b, c),
    ensures
        covers(a, c),
// END SPEC
{
    assert forall|i: int| 0 <= i < a.len() implies #[trigger] has_ge(a[i], c) by {
        // WHY: covers(a, b) is instantiated only at a term has_ge(_, b); the goal mentions c.
        assert(has_ge(a[i], b));
        let j = choose|j: int| 0 <= j < b.len() && a[i] <= #[trigger] b[j];
        assert(has_ge(b[j], c));
    }
}

/* SKELETON · lemma_covers_append
  1. assert forall over the indices of a + c, with the goal has_ge((a + c)[i], b + c).          R4
  2. Split on where i falls: if i < a.len() { … } else { … }. Verus knows the entries of a
     concatenation: (a + c)[i] is a[i] in the first case, c[i - a.len()] in the second.
  3. i < a.len(): fire covers(a, b) at i (R1) and choose its witness j (R3). Then write the
     goal's trigger term at j: assert (b + c)[j] == b[j]. That term is what the goal's exists
     needs; b[j] alone is not a term of b + c.                                                  R2
  4. i >= a.len(): no hypothesis is needed. The witness is the same entry c[i - a.len()],
     inside the c part of b + c: compute its index there and assert that (b + c) at that
     index equals c[i - a.len()].                                                               R2
  Checkpoints. Without step 3's (b + c)[j] == b[j] assert, or without step 4's assert:
  "assertion failed" on has_ge((a + c)[i], b + c) in the assert forall. Without step 3's
  has_ge(a[i], b) assert: "assertion failed" on the same clause and on (b + c)[j] == b[j].
*/
// BEGIN SPEC
proof fn lemma_covers_append(a: Seq<int>, b: Seq<int>, c: Seq<int>)
    requires
        covers(a, b),
    ensures
        covers(a + c, b + c),
// END SPEC
{
    assert forall|i: int| 0 <= i < (a + c).len() implies #[trigger] has_ge((a + c)[i], b + c) by {
        if i < a.len() {
            assert(has_ge(a[i], b));
            let j = choose|j: int| 0 <= j < b.len() && a[i] <= #[trigger] b[j];
            // WHY: the goal's exists triggers on (b + c)[_]; b[j] is a different term.
            assert((b + c)[j] == b[j]);
        } else {
            assert((b + c)[i - a.len() + b.len()] == c[i - a.len()]);
        }
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Both ensures are foralls over i, each instance an exists: prove them with assert forall
    (R4). A covers hypothesis says nothing until its trigger term has_ge(_, b) appears (R1).
H2. Transitivity: in the assert forall block, fire covers(a, b) at i (R1), choose the witness
    j (R3), and fire covers(b, c) at j (R1 again). Append: split on i < a.len() as W2 does; the
    first case fires, chooses and writes the term (b + c)[j] (W1); the second case writes the
    term at the witness index i - a.len() + b.len() directly (R2).
H3. Transitivity, in the block:
      assert(has_ge(a[i], b));
      let j = choose|j: int| 0 <= j < b.len() && a[i] <= #[trigger] b[j];
      assert(has_ge(b[j], c));
    Append, i < a.len(): the same two first lines, then assert((b + c)[j] == b[j]);
    otherwise: assert((b + c)[i - a.len() + b.len()] == c[i - a.len()]);
*/
