/* Guide for M288 (Seqlock: accepted reads are published, and why the even check matters).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment. Verus checks saved files: keep the
  "Watch Verus" task running (or press Cmd+Shift+B) and errors show in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/) and save:
    the error that the step fixes appears. cheatsheet.md lists, for every step, the error you
    should see.
  - A line starting `// ? ` is a probe: uncomment it and save. A probe `assert(F);` asks "do you know
    F here?" (it verifies: yes; it fails: not yet). Other probes are broken alternatives that show
    an error on purpose.
  - When a postcondition or assertion fails, the ✔/✘ tree under the error (--expand-errors)
    shows which part the verifier could not prove.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file verus/medium/08_concurrency/M288_seqlock_reader_model/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M288` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (tickets for a concert hall, no
counter and no torn data).
Assumed: Verus basics (requires/ensures, structs, enums, match, int and nat, spec fn, proof fn, &&&
lists), Seq (s[i], len, push, last), reading a forall and an exists, recursive proof fns with
decreases.
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A small transition system: the door of a concert hall. sold lists the numbers of the tickets sold,
// used lists the numbers of the tickets that were let in. One visitor at a time stands at the door:
// waiting says whether somebody is there, and hand is the number on the ticket shown.
struct Hall {
    sold: Seq<int>,
    used: Seq<int>,
    waiting: bool,
    hand: int,
}

enum Act {
    Sell { n: int },    // the office sells ticket n
    Arrive { n: int },  // a visitor shows a ticket with number n; it may be forged
    Enter,              // the visitor is let in
}

// The action a takes the hall from p to q. With check, only a sold number is let in.
spec fn act(check: bool, p: Hall, q: Hall, a: Act) -> bool {
    match a {
        Act::Sell { n } => q == Hall { sold: p.sold.push(n), ..p },
        Act::Arrive { n } => !p.waiting && q == Hall { waiting: true, hand: n, ..p },
        Act::Enter => p.waiting && (check ==> p.sold.contains(p.hand))
            && q == Hall { used: p.used.push(p.hand), waiting: false, ..p },
    }
}

// h is the hall at each moment of a day, and acts[n] is what happened between h[n] and h[n + 1]
spec fn day(check: bool, h: Seq<Hall>, acts: Seq<Act>) -> bool {
    &&& h.len() == acts.len() + 1
    &&& h[0].used.len() == 0 && !h[0].waiting
    &&& forall|n: int| 0 <= n < acts.len() ==> act(check, h[n], h[n + 1], #[trigger] acts[n])
}

// every ticket that was let in had been sold
spec fn honest(p: Hall) -> bool {
    forall|j: int| 0 <= j < p.used.len() ==> p.sold.contains(#[trigger] p.used[j])
}

// ==== Part R ==================================================================================

// R1 · `s.contains(y)` means `exists|i| 0 <= i < s.len() && s[i] == y`. As a GOAL it is met by naming
// the index: an assert about s[i] at that i. Here the sequence is s.push(x). The verifier knows that
// push keeps the old entries, but it does not go and look at index i of the longer sequence.
proof fn r1_name_the_index(s: Seq<int>, x: int, i: int)
    requires
        0 <= i < s.len(),
    ensures
        s.push(x).contains(s[i]),
{
    // ? assert(s.contains(s[i]));
    // ? assert(s.push(x).last() == x && s.push(x).contains(x));
    assert(s.push(x)[i] == s[i]);  // ◀ R1
}

// R2 · `let i = choose|i: int| P(i);` changes the CONTEXT: when `exists|i| P(i)` is known, i is a value
// with P(i). So a known s.contains(y) gives an index to work with, and R1 can use it for the longer
// sequence. When no such value is known to exist, choose still gives an i, but nothing about it.
proof fn r2_take_the_index(s: Seq<int>, x: int, y: int)
    requires
        s.contains(y),
    ensures
        s.push(x).contains(y),
{
    // ? assert(s.push(x).contains(y));
    // ? let j = choose|j: int| 0 <= j < s.len() && s[j] == x; assert(s[j] == x);
    let i = choose|i: int| 0 <= i < s.len() && s[i] == y;
    // ? assert(0 <= i < s.len() && s[i] == y);
    assert(s.push(x)[i] == y);  // ◀ R2
}

// R3 · `assert forall|j| A(j) implies B(j) by { … }` changes the GOAL: prove B(j) for one arbitrary j,
// with A(j) known in the block. Use it when each j needs a step of its own. Here every u[j] sits
// at an index of s that depends on j, so there is no single index to name.
proof fn r3_for_each(s: Seq<int>, u: Seq<int>, x: int)
    requires
        forall|j: int| 0 <= j < u.len() ==> s.contains(#[trigger] u[j]),
    ensures
        forall|j: int| 0 <= j < u.len() ==> s.push(x).contains(#[trigger] u[j]),
{
    assert forall|j: int| 0 <= j < u.len() implies s.push(x).contains(#[trigger] u[j]) by {
        // ? assert(s.contains(u[j]));
        r2_take_the_index(s, x, u[j]);  // ◀ R3
    }
}

// R4 · `match a { … }` in a proof changes the CONTEXT: each arm knows which action it was, so `act`
// says what q is. Fields that the action does not mention are unchanged, and such arms need no text.
// The first probe asks for the goal in every arm: only the arm that needs a step fails.
proof fn r4_by_action(check: bool, p: Hall, q: Hall, a: Act, y: int)
    requires
        act(check, p, q, a),
        p.sold.contains(y),
    ensures
        q.sold.contains(y),
{
    // ? match a { Act::Sell { n } => assert(q.sold.contains(y)), Act::Arrive { n } => assert(q.sold.contains(y)), Act::Enter => assert(q.sold.contains(y)) }
    match a {
        Act::Sell { n } => {
            // ? assert(q.sold == p.sold.push(n));
            r2_take_the_index(p.sold, n, y);  // ◀ R4
        },
        _ => {
            // ? assert(q.sold == p.sold);
        },
    }
}

// R5 · induction along a run. "It holds in state k" follows from "it holds in state k - 1" and the
// action between them. The recursive call puts the first into the CONTEXT, the lemma about one
// action does the rest. The call has goals of its own: a smaller k that is still a state of the
// run. State 0 has no state before it, so both lines sit under `if k > 0`.
proof fn r5_along_the_run(check: bool, h: Seq<Hall>, acts: Seq<Act>, y: int, k: int)
    requires
        day(check, h, acts),
        h[0].sold.contains(y),
        0 <= k < h.len(),
    ensures
        h[k].sold.contains(y),
    decreases k,
{
    // ? r5_along_the_run(check, h, acts, y, k - 1);
    if k > 0 {
        r5_along_the_run(check, h, acts, y, k - 1);  // ◀ R5
        // ? assert(act(check, h[k - 1], h[k], acts[k - 1]));
        r4_by_action(check, h[k - 1], h[k], acts[k - 1], y);  // ◀ R5
    }
}

// R6 · `h.last()` is h[h.len() - 1]. A lemma about every state k gives the last state when it is called
// at that index: the call puts its ensures at this k into the CONTEXT.
proof fn r6_last_state(check: bool, h: Seq<Hall>, acts: Seq<Act>, y: int)
    requires
        day(check, h, acts),
        h[0].sold.contains(y),
    ensures
        h.last().sold.contains(y),
{
    // ? assert(h.last() == h[h.len() - 1]);
    // ? r5_along_the_run(check, h, acts, y, h.len() as int);
    r5_along_the_run(check, h, acts, y, h.len() - 1);  // ◀ R6
}

// R7 · "there is a run that ends like this" is an exists over two sequences, the states and the actions.
// The GOAL is met by naming both: `assert(day(true, seq![..], seq![..]));`. Each state is built from the
// one before it in the form the action uses, `Hall { changed fields, ..s0 }`. The verifier then checks
// the forall inside day action by action, and reads the end off the last state. A wrong state or a
// wrong action makes this assert fail; the ✘ lines of its tree name the condition or the field.
proof fn r7_a_whole_run()
    ensures
        exists|h: Seq<Hall>, acts: Seq<Act>| #[trigger] day(true, h, acts) && h.last().waiting && h.last().hand == 7,
{
    let s0 = Hall { sold: seq![5], used: Seq::empty(), waiting: false, hand: 0 };
    let s1 = Hall { sold: s0.sold.push(7), ..s0 };
    let s2 = Hall { waiting: true, hand: 7, ..s1 };
    // ? assert(day(true, seq![s0, s1], seq![Act::Sell { n: 7 }]));
    // ? assert(day(true, seq![s0, s1, s2], seq![Act::Sell { n: 7 }, Act::Arrive { n: 8 }]));
    assert(day(true, seq![s0, s1, s2], seq![Act::Sell { n: 7 }, Act::Arrive { n: 7 }]));  // ◀ R7
}

// ==== Part W ==================================================================================

// W1 · R2 + R3 + R4: every action of a hall with a check keeps `honest`. Sell makes sold longer, so
// "sold contains it" must be proved again for every entry of used, each by its old index. Enter
// makes used longer; its new entry is a sold number because of the check, and that needs no text.
proof fn w1_honest_kept(p: Hall, q: Hall, a: Act)
    requires
        honest(p),
        act(true, p, q, a),
    ensures
        honest(q),
{
    match a {
        Act::Sell { n } => {
            // ? assert(forall|i: int| 0 <= i < p.sold.len() ==> q.sold[i] == p.sold[i]); assert(honest(q));
            assert forall|j: int| 0 <= j < q.used.len() implies q.sold.contains(#[trigger] q.used[j]) by {
                // ? assert(q.used[j] == p.used[j] && p.sold.contains(p.used[j]));
                let i = choose|i: int| 0 <= i < p.sold.len() && p.sold[i] == p.used[j];
                assert(q.sold[i] == q.used[j]);  // ◀ W1
            }
        },
        _ => {
            // ? assert(honest(q));
        },
    }
}

// W2 · R7, for a door without the check: a run that lets in a forged ticket. To find such a run, ask
// which action the missing test would have stopped: Enter, with a number in hand that is not in
// sold. Then write the actions that lead there.
proof fn w2_forged_ticket()
    ensures
        exists|h: Seq<Hall>, acts: Seq<Act>| #[trigger] day(false, h, acts)
            && h.last().used.len() > 0 && !h.last().sold.contains(h.last().used.last()),
{
    let s0 = Hall { sold: Seq::empty(), used: Seq::empty(), waiting: false, hand: 0 };
    let s1 = Hall { sold: s0.sold.push(7), ..s0 };
    let s2 = Hall { waiting: true, hand: 8, ..s1 };
    let s3 = Hall { used: s2.used.push(8), waiting: false, ..s2 };
    // ? assert(act(false, s2, s3, Act::Enter));
    // ? assert(act(true, s2, s3, Act::Enter));
    assert(day(false, seq![s0, s1, s2, s3], seq![Act::Sell { n: 7 }, Act::Arrive { n: 8 }, Act::Enter]));  // ◀ W2
}

} // verus!
