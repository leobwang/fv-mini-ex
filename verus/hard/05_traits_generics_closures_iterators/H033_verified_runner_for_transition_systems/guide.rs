/* Guide for H033 (A generic runner for transition systems).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment. Verus checks saved files: keep the
  "Watch Verus" task running (or press Cmd+Shift+B) and errors show in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/) and save:
    the error that the step fixes appears. cheatsheet.md lists, for every step, the error you
    should see.
  - A line starting `// ? ` is a probe: uncomment it and save. A probe `assert(F);` asks "do you know
    F here?" (it verifies: yes; it fails: not yet). Other probes are broken alternatives that show
    an error on purpose.
  - When a postcondition fails, the ✔/✘ tree under the error (--expand-errors) shows which part
    the verifier could not prove.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file verus/hard/05_traits_generics_closures_iterators/H033_verified_runner_for_transition_systems/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus H033` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no ring, no commit protocol, no
trace of states).
Assumed: Verus basics (fn, requires/ensures, loops with invariants, Vec and v@, spec fn, proof fn),
traits with spec fns and contracts (M061, M062), `r is Some` / `r->0` on an Option.
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A Machine moves between positions (the associated type Pos). start(p): p is a starting position.
// mv(p, q): one move may go from p to q. good(p): p is a good position. keep(p): a property that
// every impl chooses, with three laws (proof fn members) that every impl must prove.
trait Machine {
    type Pos;

    spec fn start(p: Self::Pos) -> bool;

    spec fn mv(p: Self::Pos, q: Self::Pos) -> bool;

    spec fn good(p: Self::Pos) -> bool;

    spec fn keep(p: Self::Pos) -> bool;

    proof fn keep_start(p: Self::Pos)
        requires
            Self::start(p),
        ensures
            Self::keep(p),
    ;

    proof fn keep_mv(p: Self::Pos, q: Self::Pos)
        requires
            Self::keep(p),
            Self::mv(p, q),
        ensures
            Self::keep(q),
    ;

    proof fn keep_good(p: Self::Pos)
        requires
            Self::keep(p),
        ensures
            Self::good(p),
    ;

    fn first(&self) -> (p: Self::Pos)
        ensures
            Self::start(p),
    ;

    fn go(&self, p: &Self::Pos) -> (q: Self::Pos)
        ensures
            Self::mv(*p, q),
    ;

    fn test(&self, p: &Self::Pos) -> (b: bool)
        ensures
            b == Self::good(*p),
    ;
}

// Slots: a counter n and three switches on[0..3). A struct with an array field; Copy, so `*s`
// copies it.
#[derive(Clone, Copy)]
struct Slots {
    n: u8,
    on: [bool; 3],
}

// One hop of size 2 * k, for k = 1 or 2; reach(p, q): q == p, or q is one hop from p.
spec fn hop(p: u8, q: u8, k: int) -> bool {
    1 <= k <= 2 && q == p + 2 * k
}

spec fn reach(p: u8, q: u8) -> bool {
    q == p || exists|k: int| #[trigger] hop(p, q, k)
}

// Switch i goes from off to on; flip(s, t): t == s, or one switch went on.
spec fn turn_on(s: Slots, t: Slots, i: int) -> bool {
    &&& !s.on@[i]
    &&& t.n == s.n
    &&& t.on@ == s.on@.update(i, true)
}

spec fn flip(s: Slots, t: Slots) -> bool {
    t == s || exists|i: int| 0 <= i < 3 && #[trigger] turn_on(s, t, i)
}

// What byte c does: it names switch i = c % 3; t turns it on if it is off, else t == s.
spec fn pick(s: Slots, c: u8, t: Slots) -> bool {
    let i = (c % 3) as int;
    if !s.on@[i] {
        turn_on(s, t, i)
    } else {
        t == s
    }
}

// ==== Part R ==================================================================================

// R1 · in a fn generic over M: Machine, M's spec fns have no body: the only facts about them are
// the contracts of what you call. A law call `M::keep_mv(p, q);` inside `proof { }` changes the
// CONTEXT: its requires become a goal, its ensures known.
fn r1_law<M: Machine>(m: &M, p: &M::Pos) -> (q: M::Pos)
    requires
        M::keep(*p),
    ensures
        M::keep(q),
{
    let q = m.go(p);
    // ? assert(M::keep(q));
    proof {
        M::keep_mv(*p, q);  // ◀ R1
    }
    q
}

// R2 · `impl Machine for Hop2` changes the GOAL LIST: each proof fn member becomes a goal, proved
// with Hop2's spec fn bodies. Hop2 hops by 2 from 0 and good is "not 7". keep == good is not
// enough: 5 is good and hops to 7. A keep that is kept by every move (inductive) must say more:
// the second conjunct below. With it, all three bodies stay empty.
struct Hop2;

impl Machine for Hop2 {
    type Pos = u8;

    spec fn start(p: u8) -> bool {
        p == 0
    }

    spec fn mv(p: u8, q: u8) -> bool {
        q == p || (p < 200 && q == p + 2)
    }

    spec fn good(p: u8) -> bool {
        p != 7
    }

    spec fn keep(p: u8) -> bool {
        &&& p != 7
        &&& p % 2 == 0  // ◀ R2
    }

    proof fn keep_start(p: u8) {
    }

    proof fn keep_mv(p: u8, q: u8) {
    }

    proof fn keep_good(p: u8) {
    }

    fn first(&self) -> (p: u8) {
        0
    }

    fn go(&self, p: &u8) -> (q: u8) {
        if *p < 200 {
            *p + 2
        } else {
            *p
        }
    }

    fn test(&self, p: &u8) -> (b: bool) {
        *p != 7
    }
}

// R3 · a goal `exists|k| P(k)` changes nothing by itself: the verifier does not search for k. The
// step `assert(hop(p, q, 2));` puts the trigger term hop(p, q, 2) in the CONTEXT, and the exists
// inside reach is proved with k = 2.
fn r3_witness(p: u8) -> (q: u8)
    requires
        p < 100,
    ensures
        reach(p, q),
        q != p,
{
    let q = p + 4;
    // ? assert(exists|k: int| hop(p, q, k));
    assert(hop(p, q, 2));  // ◀ R3
    q
}

// R4 · `let mut t = *s;` copies a Copy struct, and `t.on[i] = x;` changes the CONTEXT:
// t.on@ == s.on@.update(i, x), every other field unchanged: what an action's spec says about t.
fn r4_write(s: &Slots, i: usize) -> (t: Slots)
    requires
        i < 3,
        !s.on@[i as int],
    ensures
        t.on@ == s.on@.update(i as int, true),
        t.n == s.n,
{
    let mut t = *s;
    t.on[i] = true;  // ◀ R4
    // ? assert(t.on@[i as int] != s.on@[i as int]);
    t
}

// R5 · a Vec of generic positions: `m.go(&w[i])` borrows entry i (Pos need not be Copy) and
// `w.push(q)` moves q in. The invariant "each entry moves to the next" is a forall over
// neighbours, with the length saying where the next push lands.
fn r5_chain<M: Machine>(m: &M, n: usize) -> (w: Vec<M::Pos>)
    ensures
        w.len() == n + 1,
        forall|k: int| 0 <= k < n ==> M::mv(#[trigger] w[k], w[k + 1]),
{
    let mut w: Vec<M::Pos> = Vec::new();
    w.push(m.first());
    for i in 0..n
        invariant
            w.len() == i + 1,
            forall|k: int| 0 <= k < i ==> M::mv(#[trigger] w[k], w[k + 1]),  // ◀ R5
    {
        let q = m.go(&w[i]);
        w.push(q);
    }
    w
}

// R6 · a run-time check whose result the proof already knows: test returns good(*p), and the law
// call makes good(*p) known, so the `return None` branch is dead (the verifier proves anything
// there, even false). Without the step the branch is live and `r is Some` fails at its exit.
fn r6_dead<M: Machine>(m: &M, p: &M::Pos) -> (r: Option<M::Pos>)
    requires
        M::keep(*p),
    ensures
        r is Some,
{
    proof {
        M::keep_good(*p);  // ◀ R6
    }
    if !m.test(p) {
        // ? assert(false);
        return None;
    }
    Some(m.go(p))
}

// ==== Part W ==================================================================================

// W1 · R1 + R6 in a loop: walk n moves from a start, testing every position, and return the last
// one. The current position changes, so the invariant carries keep for it; each move re-proves
// keep (R1) and good (R6) for the new position.
fn w1_walk<M: Machine>(m: &M, n: usize) -> (r: Option<M::Pos>)
    ensures
        r is Some,
        M::good(r->0),
{
    let mut cur = m.first();
    proof {
        M::keep_start(cur);
    }
    for i in 0..n
        invariant
            M::keep(cur),  // ◀ W1
    {
        let q = m.go(&cur);
        proof {
            M::keep_mv(cur, q);  // ◀ W1
            M::keep_good(q);
        }
        if !m.test(&q) {
            return None;
        }
        cur = q;
    }
    proof {
        M::keep_good(cur);  // ◀ W1
    }
    Some(cur)
}

// W2 · R3 + R4: the step byte c names. Decode switch i = c % 3; if it is off, turn it on (a real
// move, with its witness), else stutter (return the copy unchanged). pick holds by itself.
fn w2_step(s: &Slots, c: u8) -> (t: Slots)
    ensures
        flip(*s, t),
        pick(*s, c, t),
{
    let i = (c % 3) as usize;
    let mut t = *s;
    if !s.on[i] {
        t.on[i] = true;
        assert(turn_on(*s, t, i as int));  // ◀ W2
    }
    t
}

} // verus!
