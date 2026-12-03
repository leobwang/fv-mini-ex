// H005 | A broadcast lemma library behind a closed count | 45-90 min | pub closed spec fn, pub broadcast proof fn, pub broadcast group, trigger choice, split spec regions, induction behind an abstraction barrier
// GOAL
//   count(s, x) is the number of times the integer x occurs in the sequence s. Module bag
//   exports it as a closed spec fn: outside bag its body is invisible, and only bag's exported
//   lemmas say anything about it. Four broadcast lemmas, collected in the frozen group_bag, form
//   that library; their parameter lists (and update's requires) are frozen. Write each one's
//   ensures, with a #[trigger], and prove it inside bag. Then the four frozen clients in module
//   clients, whose bodies are only `broadcast use group_bag;`, must verify: a push chain from
//   the empty sequence, a reordered concatenation, one update, and a swap. Last, prove
//   count(s, x) <= s.len() outside bag. The name bag is banned outside the spec regions: code
//   outside bag reaches it only through the frozen `use bag::{count, group_bag};`, so a lemma
//   you add inside bag can help only inside bag. Notation: s.push(y) appends y; a + b
//   concatenates a and b; s.update(i, v) is s with entry i replaced by v; Seq::<int>::empty() is
//   the empty sequence.
// BANNED: rlimit, bag
//
// GUIDE
//   Entries R1–R4 and worked combination W1, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The four library lemmas and lemma_count_le_len below have SKELETONs: the order in which those
//   entries are used.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
mod bag {
    use vstd::prelude::*;

    pub closed spec fn count(s: Seq<int>, x: int) -> nat
        decreases s.len(),
    {
        if s.len() == 0 { 0 } else { count(s.drop_last(), x) + if s.last() == x { 1nat } else { 0nat } }
    }
// END SPEC

    /* SKELETON · lemma_count_empty
      1. The statement: the value of count on the empty sequence, for every x. The stub's
         #[trigger] term, count(Seq::<int>::empty(), x), already mentions the one parameter x.   R1
      2. The proof: inside bag the body of count is visible, and Verus unfolds it once by
         itself: the empty body {} suffices.
      Checkpoints. With the stub's placeholder ensures: "postcondition not satisfied" on
      client_push's ensures (and, once you have written it, in lemma_count_le_len).
    */
    // BEGIN SPEC
    pub broadcast proof fn lemma_count_empty(x: int)
    // END SPEC
        ensures
            #[trigger] count(Seq::<int>::empty(), x) == 0,
    {
    }

    /* SKELETON · lemma_count_push
      1. The statement: count(s.push(y), x) in terms of count(s, x). Pushing y adds one
         occurrence of x exactly when y == x; both cases go in one equation (E078).            R1
      2. The proof: E078's one-line step.                                                   E078
      Checkpoints. With the placeholder ensures: "postcondition not satisfied" on client_push's
      ensures and on both milestones' ensures (lemma_count_split, lemma_count_drop_last).
      Without the proof step: "postcondition not satisfied" on this lemma's ensures only
      (everything else trusts the statement).
    */
    // BEGIN SPEC
    pub broadcast proof fn lemma_count_push(s: Seq<int>, y: int, x: int)
    // END SPEC
        ensures
            #[trigger] count(s.push(y), x) == count(s, x) + if y == x { 1nat } else { 0nat },
    {
        assert(s.push(y).drop_last() =~= s);
    }

    /* SKELETON · lemma_count_concat
      1. The statement: count(a + b, x) in terms of count(a, x) and count(b, x). Keep the
         trigger on the concatenation alone: it mentions a, b and x. A two-term trigger
         #![trigger count(a, x), count(b, x)] is accepted, but each firing creates a new count
         term that pairs with every other one (a matching loop).                              R1
      2. After the ensures, before `{`: a decreases clause on the operand you induct on.
         Choose it with count's definition in mind: count peels the LAST element.            R2
      3. The inductive case: R2's two lines (an =~= step that moves drop_last inside the
         operation, then the induction hypothesis). The base case needs nothing.              R2
      Checkpoints. With the placeholder ensures: "postcondition not satisfied" on client_concat's
      ensures and on lemma_count_split's ensures. Without the recursive call, or without the
      =~= step: "postcondition not satisfied" on this lemma's ensures. Without the decreases
      line: "recursive function must have a decreases clause" (nothing is verified). With the
      two-term trigger: "Resource limit (rlimit) exceeded" on all seven functions that use these
      lemmas (the four clients, both milestones, lemma_count_le_len), and the run takes about
      a minute.
    */
    // BEGIN SPEC
    pub broadcast proof fn lemma_count_concat(a: Seq<int>, b: Seq<int>, x: int)
    // END SPEC
        ensures
            // WHY: not #![trigger count(a, x), count(b, x)]: every firing would make a new count
            // term to pair with the others, a matching loop that exhausts the rlimit.
            #[trigger] count(a + b, x) == count(a, x) + count(b, x),
        decreases b.len(),
    {
        if b.len() > 0 {
            assert((a + b).drop_last() =~= a + b.drop_last());
            lemma_count_concat(a, b.drop_last(), x);
        }
    }

    /* SKELETON · lemma_count_split
      A helper for lemma_count_update, private to bag: s is (the part before i), then s[i],
      then (the part after i). Prove it from your own push and concat lemmas, switched on with
      `broadcast use lemma_count_push, lemma_count_concat;` in the body (R1), plus one =~= assert
      that writes s as the three pieces of this lemma's ensures, put back together with push and
      + so that both lemmas fire on count(s, x) (R4).
      Checkpoints. Without the =~= assert, or without the broadcast use: "postcondition not
      satisfied" on this lemma's ensures.
    */
    // MILESTONE (optional: change or delete)
    proof fn lemma_count_split(s: Seq<int>, i: int, x: int)
        requires
            0 <= i < s.len(),
        ensures
            count(s, x) == count(s.subrange(0, i), x) + (if s[i] == x { 1nat } else { 0nat })
                + count(s.subrange(i + 1, s.len() as int), x),
    {
        broadcast use lemma_count_push, lemma_count_concat;
        // WHY: count(s, x) matches no trigger as it stands; written as (before).push(s[i]) + (after)
        // it matches concat's, and the left operand then matches push's.
        assert(s =~= s.subrange(0, i).push(s[i]) + s.subrange(i + 1, s.len() as int));
    }

    /* SKELETON · lemma_count_update
      1. The statement: count(s.update(i, v), x) related to count(s, x), as one equation that
         holds for every s, i, v and x (work out the cases from the clients). Watch the types:
         count is a nat, and a subtraction makes an int.                                      R1
      2. Read the clients before you add a condition: client_update replaces a 7 by a 9 and
         asks about both 7 and 9, and client_swap applies the lemma twice with arbitrary
         entries. The frozen requires is a filter: the lemma fires only where 0 <= i < s.len()
         is provable at the matched term.                                                      R3
      3. The proof: the milestone lemma_count_split, used on both sides of the equation; then
         tell the verifier which of its pieces the update does not change (R4's =~=).         R4
      Checkpoints. With the placeholder ensures: "postcondition not satisfied" on client_update's
      two ensures and on client_swap's. Stated only under `s[i] != x ==>`: "postcondition not
      satisfied" on client_update's first ensures and on client_swap's. Without any one line of
      the proof: "postcondition not satisfied" on this lemma's ensures.
    */
    // BEGIN SPEC
    pub broadcast proof fn lemma_count_update(s: Seq<int>, i: int, v: int, x: int)
        requires
            0 <= i < s.len(),
    // END SPEC
        ensures
            // WHY: both corrections, unconditionally, and in int: client_swap uses it twice with
            // arbitrary entries, and count(..) - 1 would be an int anyway.
            #[trigger] count(s.update(i, v), x) + (if s[i] == x { 1int } else { 0int })
                == count(s, x) + (if v == x { 1int } else { 0int }),
    {
        lemma_count_split(s, i, x);
        lemma_count_split(s.update(i, v), i, x);
        assert(s.update(i, v).subrange(0, i) =~= s.subrange(0, i));
        assert(s.update(i, v).subrange(i + 1, s.len() as int) =~= s.subrange(i + 1, s.len() as int));
    }

    // BEGIN SPEC
    pub broadcast group group_bag {
        lemma_count_empty,
        lemma_count_push,
        lemma_count_concat,
        lemma_count_update,
    }
}

mod clients {
    use vstd::prelude::*;
    use super::bag::{count, group_bag};

    proof fn client_push()
        ensures
            count(Seq::<int>::empty().push(1).push(2).push(1), 1) == 2,
    {
        broadcast use group_bag;
    }

    proof fn client_concat(a: Seq<int>, b: Seq<int>, c: Seq<int>, x: int)
        ensures
            count(a + b + c, x) == count(c + b + a, x),
    {
        broadcast use group_bag;
    }

    proof fn client_update(s: Seq<int>, i: int)
        requires
            0 <= i < s.len(),
            s[i] == 7,
        ensures
            count(s.update(i, 9), 7) + 1 == count(s, 7),
            count(s.update(i, 9), 9) == count(s, 9) + 1,
    {
        broadcast use group_bag;
    }

    proof fn client_swap(s: Seq<int>, i: int, j: int, x: int)
        requires
            0 <= i < s.len(),
            0 <= j < s.len(),
        ensures
            count(s.update(i, s[j]).update(j, s[i]), x) == count(s, x),
    {
        broadcast use group_bag;
    }
}

use bag::{count, group_bag};
// END SPEC

/* SKELETON · lemma_count_drop_last
  Outside bag, count(s, x) does not unfold, and no group lemma has a trigger that matches it
  directly. Switch the group on (R1), then rewrite s into a shape that one of its triggers
  matches (R4): a trigger matches up to equality.
  Checkpoints. Without the =~= assert, or without the broadcast use: "postcondition not
  satisfied" on this lemma's ensures.
*/
// MILESTONE (optional: change or delete)
proof fn lemma_count_drop_last(s: Seq<int>, x: int)
    requires
        s.len() > 0,
    ensures
        count(s, x) == count(s.drop_last(), x) + if s.last() == x { 1nat } else { 0nat },
{
    broadcast use group_bag;
    assert(s =~= s.drop_last().push(s.last()));
}

/* SKELETON · lemma_count_le_len
  An induction on s.len() outside bag, where only the group says anything about count.
  1. After END SPEC, before `{`: decreases s.len(),                                            R2
  2. Switch the group on: broadcast use group_bag; (reveal is rejected: count is closed).     R1
  3. s.len() == 0: the goal mentions count(s, x), which is not the empty lemma's trigger term
     as it stands.                                                                              R4
  4. Otherwise: the milestone lemma_count_drop_last, then the induction hypothesis.             W1
  Checkpoints. Without the broadcast use: "postcondition not satisfied" on the ensures. Without
  the base case's step: the same. Without the lemma_count_drop_last call, or without the
  recursive call: the same. Without the decreases line: "recursive function must have a
  decreases clause". With reveal(count): "reveal/fuel statement is not allowed here because
  the function ... is marked 'closed'".
*/
// BEGIN SPEC
proof fn lemma_count_le_len(s: Seq<int>, x: int)
    ensures
        count(s, x) <= s.len(),
// END SPEC
    decreases s.len(),
{
    // WHY: count is closed here: no unfolding and no reveal; the group is the only source of facts.
    broadcast use group_bag;
    if s.len() == 0 {
        assert(s =~= Seq::<int>::empty());
    } else {
        lemma_count_drop_last(s, x);
        lemma_count_le_len(s.drop_last(), x);
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Every fact a client uses must come from a trigger firing on a term in its goal (R1). Look at
    the terms: count(Seq::<int>::empty().push(1).push(2).push(1), 1), count(a + b + c, x),
    count(s.update(i, 9), 7), count(s.update(i, s[j]).update(j, s[i]), x). Each lemma's trigger
    is one of those shapes, and its statement must let the chain of firings reach count of
    something plain.
H2. empty: count(Seq::<int>::empty(), x) == 0. push: the old count plus 1 if y == x, else plus 0
    (E078). concat: the sum of the two counts, by induction on b (R2, like the guide's
    r2_total_neg). update: the old count, minus (1 if s[i] == x, else 0), plus (1 if v == x,
    else 0), unconditionally (R3). Prove update with lemma_count_split (pieces of s around i,
    R4). le_len: induction outside bag; each count term is first rewritten by =~= into a shape a
    group trigger matches (R4, W1).
H3. ensures #[trigger] count(Seq::<int>::empty(), x) == 0,
            #[trigger] count(s.push(y), x) == count(s, x) + if y == x { 1nat } else { 0nat },
            #[trigger] count(a + b, x) == count(a, x) + count(b, x),
            #[trigger] count(s.update(i, v), x) + (if s[i] == x { 1int } else { 0int })
                == count(s, x) + (if v == x { 1int } else { 0int }),
    concat step: assert((a + b).drop_last() =~= a + b.drop_last()); lemma_count_concat(a, b.drop_last(), x);
    split:       assert(s =~= s.subrange(0, i).push(s[i]) + s.subrange(i + 1, s.len() as int));
    le_len:      if s.len() == 0 { assert(s =~= Seq::<int>::empty()); }
                 else { lemma_count_drop_last(s, x); lemma_count_le_len(s.drop_last(), x); }
*/
