// E078 | Your first broadcast lemma | 2-3 min | broadcast proof fn, #[trigger] choice, broadcast use of one lemma, trigger chaining
// GOAL
//   count(s, x) is the number of times the integer x occurs in the sequence s. client's body is
//   frozen as `broadcast use lemma_count_push;`, so every fact it needs comes from that one lemma.
//   Its signature is frozen too: write its ensures (what count does when one element y is pushed),
//   pick the #[trigger], and prove it. E068 listed a lemma in a group; here the lemma is used
//   alone, you choose its statement and trigger, and it must fire three times in a chain. client
//   pushes a, b, a for arbitrary a != b, so the lemma must hold for every x and y.
// BANNED: rlimit
//
// GUIDE
//   Entries R1–R2 and worked combination W1, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The lemma below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · lemma_count_push
  1. The statement: count(s.push(y), x) in terms of count(s, x). Pushing y adds one occurrence
     of x exactly when y == x; both cases go in one equation (an `if` on the right side).
  2. The trigger: mark count(s.push(y), x) with #[trigger]. A trigger must mention every
     parameter (s, y and x), and client's goal contains terms of this shape.                R2
  3. The proof: count(s.push(y), x) unfolds one level to count(s.push(y).drop_last(), x) + …,
     and one =~= assert turns s.push(y).drop_last() into s.                                 R1
  4. Nothing to add in client: `broadcast use` fires the lemma on the longest count term, the
     result contains a shorter one, which fires it again, down to count(s, a).              W1
  Checkpoints. With the stub's placeholder ensures: "postcondition not satisfied" on client's
  ensures. Without the step-3 assert: "postcondition not satisfied" on the lemma's ensures
  (client still verifies: it trusts the statement). With the equation for y == x only:
  "postcondition not satisfied" on client's ensures, and the same with an equation for one fixed
  x only (`x == 1 ==> …`): a and b are arbitrary. With #[trigger] on count(s, x) instead:
  "trigger does not cover variable y".
*/
// BEGIN SPEC
spec fn count(s: Seq<int>, x: int) -> nat
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { count(s.drop_last(), x) + if s.last() == x { 1nat } else { 0nat } }
}

proof fn client(s: Seq<int>, a: int, b: int)
    requires a != b,
    ensures count(s.push(a).push(b).push(a), a) == count(s, a) + 2,
{
    broadcast use lemma_count_push;
}

broadcast proof fn lemma_count_push(s: Seq<int>, y: int, x: int)
// END SPEC
    ensures
        #[trigger] count(s.push(y), x) == count(s, x) + if y == x { 1nat } else { 0nat },
{
    assert(s.push(y).drop_last() =~= s);
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. client cannot call the lemma with arguments: the facts come from its trigger firing on the
    count terms in client's goal (R2, W1). Which equation, used three times, turns the left side
    into count(s, a) + 2?
H2. count(s.push(y), x) == count(s, x) plus one when y == x, plus zero otherwise. The pushes in
    client are a, b, a with x == a and b != a, so the y != x case is needed too. Trigger on the push term
    (R2); prove it by unfolding count once and identifying s.push(y).drop_last() with s (R1).
H3. ensures #[trigger] count(s.push(y), x) == count(s, x) + if y == x { 1nat } else { 0nat },
    body: assert(s.push(y).drop_last() =~= s);
*/
