/* Guide for M226 (Data before flag on one RC queue pair).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment. Verus checks saved files: keep the
  "Watch Verus" task running (or press Cmd+Shift+B) and errors show in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/) and save:
    the error that the step fixes appears. cheatsheet.md lists, for every step, the error you
    should see.
  - A line starting `// ? ` is a probe: uncomment it and save. A probe `assert(F);` asks "do you know
    F here?" (it verifies: yes; it fails: not yet). Other probes are broken alternatives that show
    an error on purpose.
  - When a postcondition fails, the ✔/✘ tree under the error (--expand-errors) shows which part the
    verifier could not prove.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file verus/medium/18_rdma_and_interconnects/M226_write_then_flag/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M226` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a lift's log of floors and a
walker's steps, instead of memory writes).
Assumed: Verus basics (proof fn, requires/ensures, assert, spec fn, Seq, int/nat), and unfolding a
recursive spec fn on a prefix with drop_last and =~= (M037 R6).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A lift's log: s[t] is the floor where the lift stops at step t (t = 0, 1, 2, ...).
// last_stop(s) maps every floor the lift has stopped at to the LAST step at which it stopped
// there. Like most recursive spec fns on sequences it peels off the last step.
pub open spec fn last_stop(s: Seq<int>) -> Map<int, int>
    decreases s.len(),
{
    if s.len() == 0 {
        Map::empty()
    } else {
        last_stop(s.drop_last()).insert(s.last(), s.len() - 1)
    }
}

// shuttle(n): n trips out of the lobby (floor 0) and back. The lift stops at the lobby at every
// even step and at floor t / 2 + 1 at the odd step t: lobby, 1, lobby, 2, lobby, 3, ...
pub open spec fn shuttle(n: nat) -> Seq<int> {
    Seq::new(2 * n, |t: int| if t % 2 == 0 { 0 } else { t / 2 + 1 })
}

// steps(k) = (l, r): a walker who starts on the left foot has made l steps with the left foot
// and r with the right after k steps. Steps alternate: step t (t = 0, 1, ...) is a left step when
// t is even. Like last_stop it peels off the last step.
pub open spec fn steps(k: nat) -> (nat, nat)
    decreases k,
{
    if k == 0 {
        (0, 0)
    } else if (k - 1) % 2 == 0 {
        (steps((k - 1) as nat).0 + 1, steps((k - 1) as nat).1)
    } else {
        (steps((k - 1) as nat).0, steps((k - 1) as nat).1 + 1)
    }
}

// ==== Part R ==================================================================================

// R1 · `m.insert(a, v)`, `m[x]` and `m.dom().contains(x)` change the CONTEXT: after the insert,
// a is in the domain and m[a] == v; every other key keeps its domain membership and its value.
// For a key the verifier cannot tell apart from a, it knows nothing: an insert at b can hide a.
proof fn r1_insert(m: Map<int, int>, a: int, b: int)
    requires
        a != b,  // ◀ R1
    ensures
        m.insert(a, 1).insert(b, 2).dom().contains(a),
        m.insert(a, 1).insert(b, 2)[a] == 1,
{
    // ? assert(m.insert(a, 1)[a] == 1);
    // ? assert(m.dom().contains(b));
    // ? assert(map![b => 0int].dom().contains(b) && map![b => 0int][b] == 0);
}

// R2 · `assert(s.take(k + 1).drop_last() =~= s.take(k));` changes the CONTEXT. last_stop peels off
// the last element, so unfolding last_stop(s.take(k + 1)) one step needs "the first k + 1 steps
// without the last one are the first k steps". The verifier does not see that by itself; `=~=`
// makes it compare the two sequences element by element. The last element itself it knows.
proof fn r2_unfold(s: Seq<int>, k: int)
    requires
        0 <= k < s.len(),
    ensures
        last_stop(s.take(k + 1)) == last_stop(s.take(k)).insert(s[k], k),
{
    // ? assert(s.take(k + 1).last() == s[k]);
    assert(s.take(k + 1).drop_last() =~= s.take(k));  // ◀ R2
}

// R3 · a proof fn that calls itself on k - 1 (with `decreases k`) is a proof by INDUCTION. The
// call adds the CONTEXT fact "the ensures holds at k - 1" (the induction hypothesis); the body
// proves the ensures at k from it. `if k > 0` keeps the call off the base case, and `decreases`
// is required: without it Verus rejects the fn before verifying.
proof fn r3_steps(k: nat)
    ensures
        steps(k).0 == (k + 1) / 2,
        steps(k).1 == k / 2,
    decreases k,
{
    if k > 0 {
        // ? assert(steps((k - 1) as nat).0 == k / 2);
        r3_steps((k - 1) as nat);  // ◀ R3
    }
}

// R4 · STRENGTHENING changes the GOAL of the induction. "The right foot is never ahead",
// steps(k).1 <= steps(k).0, is true but not inductive: after a right step the hypothesis
// r <= l at k - 1 gives only r + 1 <= l + 1. It cannot tell that the right foot was behind just
// before. Prove an exact statement by induction instead (R3: each count as a formula in k) and
// get the weak one from it.
proof fn r4_weak(k: nat)
    ensures
        steps(k).1 <= steps(k).0,
    decreases k,
{
    if k > 0 {
        // Kept to show that the hypothesis of the weak statement alone is not enough: with R4 off
        // this call is still here and the lemma fails. Once R4 is on, this call is not needed.
        r4_weak((k - 1) as nat);
    }
    r3_steps(k);  // ◀ R4
}

// ==== Part W ==================================================================================

// W1 · R3 + R2 + R1: after the first k steps of the shuttle, every floor f >= 1 with 2f <= k (its
// one stop, step 2f - 1, is among them) is in last_stop, at step 2f - 1. Induction on k (R3);
// in the step, unfold last_stop one step by calling R2's lemma at k - 1 (here the bare =~= assert
// is not enough); the insert at the new step's floor leaves every other floor alone (R1). Two
// foralls, one per fact (see the cheatsheet's Traps).
proof fn w1_shuttle(n: nat, k: int)
    requires
        0 <= k <= 2 * n,
    ensures
        forall|f: int| 1 <= f && 2 * f <= k ==> last_stop(shuttle(n).take(k)).dom().contains(f),
        forall|f: int| 1 <= f && 2 * f <= k ==> last_stop(shuttle(n).take(k))[f] == 2 * f - 1,
    decreases k,
{
    if k > 0 {
        w1_shuttle(n, k - 1);  // ◀ W1
        r2_unfold(shuttle(n), k - 1);  // ◀ W1
    }
}

} // verus!
