/* Guide for M107 (Sense-reversing barrier: nobody leaves early).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment. Verus checks saved files: keep the
  "Watch Verus" task running (or press Cmd+Shift+B) and errors show in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/) and save:
    the error that the step fixes appears. cheatsheet.md lists, for every step, the error you
    should see.
  - A line starting `// ? ` is a probe: uncomment it and save. A probe `assert(F);` asks "do you know
    F here?" (it verifies: yes; it fails: not yet). Other probes are broken alternatives that show
    an error on purpose.
  - When a postcondition or precondition check fails, the ✔/✘ tree under the error (--expand-errors)
    shows which part the verifier could not prove.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file verus/medium/08_concurrency/M107_sense_reversing_barrier_model/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M107` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a sum and a pool of tokens, no
barrier and no count of flags).
Assumed: Verus basics (spec fn, proof fn, requires/ensures, structs), forall and exists, Seq (len,
indexing, update, drop_last, last), recursive spec fns and recursive proof fns with decreases.
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// total(s) = the sum of the entries of s. Like most recursive spec fns on sequences it peels off
// the LAST element.
spec fn total(s: Seq<nat>) -> nat
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { total(s.drop_last()) + s.last() }
}

// A small transition system: a pool of `cap` tokens shared by some workers. held[i] is the number
// of tokens that worker i holds, free the number still in the pool. In one step a worker takes one
// token, or gives back all of its tokens. The pool closes when the last token comes back, and no
// worker can take from a closed pool.
struct Pool {
    cap: nat,
    free: nat,
    held: Seq<nat>,
    closed: bool,
}

spec fn take(p: Pool, q: Pool, i: int) -> bool {
    &&& !p.closed && p.free > 0
    &&& q == Pool { free: (p.free - 1) as nat, held: p.held.update(i, p.held[i] + 1), ..p }
}

spec fn give(p: Pool, q: Pool, i: int) -> bool {
    let free1 = p.free + p.held[i];
    q == Pool { cap: p.cap, free: free1, held: p.held.update(i, 0), closed: free1 == p.cap }
}

// worker i takes the pool from p to q in one step
spec fn moves(p: Pool, q: Pool, i: int) -> bool {
    0 <= i < p.held.len() && (take(p, q, i) || give(p, q, i))
}

// the pool's invariant: no token is lost, and a closed pool has all of them back
spec fn good(p: Pool) -> bool {
    &&& p.free + total(p.held) == p.cap
    &&& p.closed ==> forall|k: int| 0 <= k < p.held.len() ==> #[trigger] p.held[k] == 0
}

// ==== Part R ==================================================================================

// R1 · a recursive call `l(s.drop_last());` in a proof fn changes the CONTEXT: it is the induction
// hypothesis, the lemma's own ensures for the shorter sequence. The verifier unfolds total(s) one
// level by itself, so total(s.drop_last()) is what is left. The call has two goals of its own: the
// lemma's requires for s.drop_last(), and a smaller `decreases`. For an empty s nothing is shorter,
// so the call sits under `if s.len() > 0`.
proof fn r1_all_zero(s: Seq<nat>)
    requires
        forall|k: int| 0 <= k < s.len() ==> #[trigger] s[k] == 0,
    ensures
        total(s) == 0,
    decreases s.len(),
{
    // ? r1_all_zero(s.drop_last());
    if s.len() > 0 {
        // ? assert(total(s) == total(s.drop_last()) + s.last());
        // ? assert(total(s.drop_last()) == 0);
        r1_all_zero(s.drop_last());  // ◀ R1
    }
}

// R2 · `assert(s.update(i, x).drop_last() =~= …);` changes the CONTEXT. Unfolding total on an
// updated sequence leaves total(s.update(i, x).drop_last()), and the verifier does not see by itself
// which sequence that is. There are two cases: at the last index the update is dropped again; at an
// earlier index update and drop_last can be swapped. `=~=` compares the two sequences entry by entry.
proof fn r2_update_then_drop(s: Seq<nat>, i: int, x: nat)
    requires
        0 <= i < s.len(),
    ensures
        i == s.len() - 1 ==> total(s.update(i, x).drop_last()) == total(s.drop_last()),
        i < s.len() - 1 ==> total(s.update(i, x).drop_last()) == total(s.drop_last().update(i, x)),
{
    // ? assert(s.update(i, x).drop_last() =~= s.drop_last());
    if i == s.len() - 1 {
        assert(s.update(i, x).drop_last() =~= s.drop_last());  // ◀ R2
    } else {
        assert(s.update(i, x).drop_last() =~= s.drop_last().update(i, x));  // ◀ R2
    }
}

// R3 · `assert forall|k| A(k) implies B(k) by { … }` changes the GOAL: prove B(k) for one arbitrary
// k with A(k) known. It is needed when the induction hypothesis is itself a forall. That forall is
// about s.drop_last()[k], and a goal about s[k] does not mention that term, so the hypothesis is not
// used. Naming the term makes it fire; it covers k < s.len() - 1, and the last entry comes from
// unfolding total(s).
proof fn r3_zero_total(s: Seq<nat>)
    requires
        total(s) == 0,
    ensures
        forall|k: int| 0 <= k < s.len() ==> #[trigger] s[k] == 0,
    decreases s.len(),
{
    if s.len() > 0 {
        r3_zero_total(s.drop_last());
        assert forall|k: int| 0 <= k < s.len() implies #[trigger] s[k] == 0 by {
            // ? assert(s[k] == 0);
            if k < s.len() - 1 {
                assert(s.drop_last()[k] == 0);  // ◀ R3
            }
        }
    }
}

// R4 · an extra `ensures` clause changes the GOAL LIST (one more thing to prove) and, through the
// recursive call, the CONTEXT (one more thing known about the shorter sequence). "The total is the
// largest possible" says something about the last entry only if the other entries cannot make up
// for it: the bound on total(s.drop_last()) is what rules that out.
proof fn r4_full(s: Seq<nat>)
    requires
        forall|k: int| 0 <= k < s.len() ==> #[trigger] s[k] <= 3,
    ensures
        total(s) <= 3 * s.len(),  // ◀ R4
        s.len() > 0 && total(s) == 3 * s.len() ==> s.last() == 3,
    decreases s.len(),
{
    if s.len() > 0 {
        r4_full(s.drop_last());
        // ? assert(total(s.drop_last()) <= 3 * (s.len() - 1));
    }
}

// R5 · a step `q == Pool { … , ..p }` in the CONTEXT gives every field of q by itself, and the
// entries of an updated Seq too: q.held[i] is the new value, every other q.held[k] the old one.
// It gives nothing about a recursive spec fn of the updated Seq: that needs a lemma (R1, R2).
proof fn r5_after_a_step(p: Pool, q: Pool, i: int, k: int)
    requires
        0 <= i < p.held.len(),
        0 <= k < p.held.len(),
        k != i,
        take(p, q, i),
    ensures
        q.cap == p.cap,
        q.held[k] == p.held[k],
{
    // ? assert(q.free == p.free - 1);
    // ? assert(q.held[i] == p.held[i] + 1);
    // ? assert(total(q.held) == total(p.held) + 1);
}

// R6 · `if c { l(x); }` changes the CONTEXT in one case only. A lemma call adds the goal that l's
// requires hold at that point. When they hold only in some case, put the call under that case;
// afterwards the verifier knows c ==> (l's ensures).
proof fn r6_lemma_in_a_case(s: Seq<nat>, done: bool)
    requires
        done ==> total(s) == 0,
    ensures
        done ==> forall|k: int| 0 <= k < s.len() ==> #[trigger] s[k] == 0,
{
    // ? r3_zero_total(s);
    if done {
        r3_zero_total(s);  // ◀ R6
    }
}

// ==== Part W ==================================================================================

// W1 · R1 + R2: the total after changing one entry. Two cases for i (R2); at an earlier index the
// change is inside s.drop_last(), so the induction hypothesis is about the same i there (R1).
proof fn w1_total_after_update(s: Seq<nat>, i: int, x: nat)
    requires
        0 <= i < s.len(),
    ensures
        total(s.update(i, x)) == total(s) - s[i] + x,
    decreases s.len(),
{
    if i == s.len() - 1 {
        assert(s.update(i, x).drop_last() =~= s.drop_last());  // ◀ W1
    } else {
        assert(s.update(i, x).drop_last() =~= s.drop_last().update(i, x));  // ◀ W1
        w1_total_after_update(s.drop_last(), i, x);  // ◀ W1
    }
}

// W2 · R3 + R5 + R6 + W1: every step keeps the pool's invariant. W1 gives the first clause for both
// kinds of step. When the pool closes, total(q.held) is 0, and R3 turns that number into a fact
// about every entry.
proof fn w2_good_kept(p: Pool, q: Pool, i: int)
    requires
        good(p),
        moves(p, q, i),
    ensures
        good(q),
{
    w1_total_after_update(p.held, i, q.held[i]);  // ◀ W2
    if q.closed {
        r3_zero_total(q.held);  // ◀ W2
    }
}

// W3 · a fact about the state AFTER a step. good(p) is about the state before it. Calling the
// lemma "every step keeps good" puts good(q) into the context, and the claim is one of its clauses.
proof fn w3_closed_means_empty(p: Pool, q: Pool, i: int, k: int)
    requires
        good(p),
        moves(p, q, i),
        q.closed,
        0 <= k < q.held.len(),
    ensures
        q.held[k] == 0,
{
    // ? assert(good(q));
    w2_good_kept(p, q, i);  // ◀ W3
}

} // verus!
