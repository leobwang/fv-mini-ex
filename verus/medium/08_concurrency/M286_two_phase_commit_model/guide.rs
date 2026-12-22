/* Guide for M286 (Two-phase commit is atomic).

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
  - From a terminal: `tools/check-file verus/medium/08_concurrency/M286_two_phase_commit_model/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M286` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a bus that leaves when it is full;
no votes, no decisions).
Assumed: Verus basics (spec fn, proof fn, requires/ensures, structs, enums, match), forall, Seq (len,
indexing, update), Set (contains, insert, len), recursive proof fns with decreases.
*/
use vstd::prelude::*;
use vstd::set_lib::lemma_subset_equality;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A small transition system: a bus with the seats 0, 1, 2, 3. taken is the set of taken seats. The
// bus leaves only when it is full, and it finds that out by counting: taken.len() == 4.
struct Bus {
    taken: Set<nat>,
    left: bool,
}

// the kinds of step
enum Act {
    Sit { seat: nat },      // somebody takes a seat (or is told twice to take the same one)
    Stand { seat: nat },    // somebody gets up again
    Leave,                  // the bus is full and leaves
}

// the single step a takes the bus from b to c
spec fn moves(b: Bus, c: Bus, a: Act) -> bool {
    match a {
        Act::Sit { seat } => !b.left && seat < 4 && c == Bus { taken: b.taken.insert(seat), ..b },
        Act::Stand { seat } => !b.left && c == Bus { taken: b.taken.remove(seat), ..b },
        Act::Leave => !b.left && b.taken.len() == 4 && c == Bus { left: true, ..b },
    }
}

// the bus's invariant: only real seats are taken, and a bus that has left has no free seat
spec fn good(b: Bus) -> bool {
    &&& forall|x: nat| #[trigger] b.taken.contains(x) ==> x < 4
    &&& b.left ==> forall|x: nat| x < 4 ==> #[trigger] b.taken.contains(x)
}

// a day: the bus starts empty, and acts[j] takes it from bs[j] to bs[j + 1]
spec fn day(bs: Seq<Bus>, acts: Seq<Act>) -> bool {
    &&& bs.len() == acts.len() + 1
    &&& bs[0] == Bus { taken: Set::empty(), left: false }
    &&& forall|j: int| 0 <= j < acts.len() ==> moves(bs[j], bs[j + 1], #[trigger] acts[j])
}

// ==== Part R ==================================================================================

// R1 · `lemma_subset_equality(a, b);` changes the CONTEXT: when a is a subset of b and both have the
// same size, then a == b, so every member of b is in a. Its two requires are goals at the call. The
// verifier compares members by itself (subset_of), but it never goes from a size to the members.
// Set::range(0, 4) is the set {0, 1, 2, 3}, and its size 4 is known.
proof fn r1_full(a: Set<nat>)
    requires
        forall|x: nat| #[trigger] a.contains(x) ==> x < 4,
        a.len() == 4,
    ensures
        a.contains(2),
{
    // ? assert(a.subset_of(Set::range(0, 4)));
    // ? assert(Set::<nat>::range(0, 4).len() == 4);
    // ? lemma_subset_equality(a, Set::range(0, 5));
    lemma_subset_equality(a, Set::range(0, 4));  // ◀ R1
    // ? assert(a == Set::<nat>::range(0, 4));
}

// R2 · `assert forall|i| A(i) implies B(i) by { … }` changes the GOAL: prove B(i) for one arbitrary
// i with A(i) known. Here the fact that gives B is a forall about members of a set, and the verifier
// uses it only for an x for which a term a.contains(x) appears. A goal about v[i] has no such term.
// An assert that names the term brings it in.
proof fn r2_name_the_member(a: Set<nat>, v: Seq<u8>)
    requires
        a == Set::<nat>::range(0, 4),
        forall|x: nat| #[trigger] a.contains(x) ==> v[x as int] == 7,
    ensures
        forall|i: int| 0 <= i < 4 ==> #[trigger] v[i] == 7,
{
    assert forall|i: int| 0 <= i < 4 implies #[trigger] v[i] == 7 by {
        // ? assert(v[i] == 7);
        assert(a.contains(i as nat));  // ◀ R2
    }
}

// R3 · `if a is Leave { … }` changes the CONTEXT inside the block: a is that variant, so the match in
// moves is reduced to that one arm, and its conditions are known. A lemma whose requires hold for
// one kind of step only is called there. The other kinds need no code when the verifier proves them
// alone.
proof fn r3_one_kind_of_step(b: Bus, c: Bus, a: Act)
    requires
        good(b),
        moves(b, c, a),
    ensures
        a is Leave ==> b.taken.contains(2),
{
    // ? r1_full(b.taken);
    if a is Leave {
        // ? assert(b.taken.len() == 4);
        r1_full(b.taken);  // ◀ R3
    }
}

// R4 · a set that only grows, `t == s.insert(m)`, in the CONTEXT: m is in t, and everything that was
// in s still is. This is how a network of sent messages is modeled: nothing is ever taken out.
// Inserting m again changes nothing, so the size grows by one only if m is new.
proof fn r4_insert(s: Set<nat>, t: Set<nat>, m: nat, old_m: nat)
    requires
        t == s.insert(m),
        s.contains(old_m),
    ensures
        t.contains(m),
        t.contains(old_m),
{
    // ? assert(t.insert(m) == t);
    // ? assert(t.len() == s.len() + 1);
    // ? assert(forall|x: nat| #[trigger] t.contains(x) ==> x == m || s.contains(x));
}

// R5 · a recursive call `l(h, k - 1);` in a proof fn changes the CONTEXT: it is the induction
// hypothesis, the lemma's own ensures one position earlier. It has two goals of its own: the lemma's
// requires at k - 1, and a smaller `decreases`. Position 0 has nothing before it, so the call sits
// under `if k > 0`.
proof fn r5_never_negative(h: Seq<int>, k: int)
    requires
        h[0] == 0,
        forall|j: int| 0 <= j < h.len() - 1 ==> #[trigger] h[j] <= h[j + 1],
        0 <= k < h.len(),
    ensures
        h[k] >= 0,
    decreases k,
{
    // ? r5_never_negative(h, k - 1);
    if k > 0 {
        // ? assert(h[k - 1] >= 0);
        r5_never_negative(h, k - 1);  // ◀ R5
    }
}

// R6 · a fact about every step, `forall|j| … #[trigger] acts[j]`, is used only for a j for which
// acts[j] appears. The step INTO position k has the number k - 1. Naming acts[k - 1], in an assert or
// as an argument of a lemma call, changes the CONTEXT: the fact about that step is known.
proof fn r6_the_step_before(bs: Seq<Bus>, acts: Seq<Act>, k: int)
    requires
        day(bs, acts),
        0 < k < bs.len(),
    ensures
        !bs[k - 1].left,
{
    // ? assert(moves(bs[k - 1], bs[k], acts[k]));
    assert(moves(bs[k - 1], bs[k], acts[k - 1]));  // ◀ R6
}

// ==== Part W ==================================================================================

// W1 · R1 + R3 + R4: every step keeps the bus's invariant. Sit and Stand need nothing. Leave turns
// the number 4 into "no seat is free".
proof fn w1_good_kept(b: Bus, c: Bus, a: Act)
    requires
        good(b),
        moves(b, c, a),
    ensures
        good(c),
{
    if a is Leave {
        lemma_subset_equality(b.taken, Set::range(0, 4));  // ◀ W1
    }
}

// W2 · R5 + R6 + W1: the invariant holds at every moment of every day. At k == 0 the verifier proves
// it alone. Later, the recursive call gives it one step earlier, and W1 carries it over that step.
proof fn w2_good_always(bs: Seq<Bus>, acts: Seq<Act>, k: int)
    requires
        day(bs, acts),
        0 <= k < bs.len(),
    ensures
        good(bs[k]),
    decreases k,
{
    if k > 0 {
        w2_good_always(bs, acts, k - 1);  // ◀ W2
        w1_good_kept(bs[k - 1], bs[k], acts[k - 1]);  // ◀ W2
    }
}

// W3 · a claim about the last state of a run. The invariant is known nowhere until W2 is called, and
// W2 speaks about one position: the last one is bs.len() - 1.
proof fn w3_at_the_end(bs: Seq<Bus>, acts: Seq<Act>)
    requires
        day(bs, acts),
        bs.last().left,
    ensures
        bs.last().taken.contains(3),
{
    // ? assert(good(bs.last()));
    // ? w2_good_always(bs, acts, bs.len() as int);
    w2_good_always(bs, acts, bs.len() - 1);  // ◀ W3
}

} // verus!
