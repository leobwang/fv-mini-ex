/* Guide for H059 (Edit distance with an edit script).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment. Verus checks saved files: keep the
  "Watch Verus" task running (or press Cmd+Shift+B) and errors show in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/) and save:
    the error that the step fixes appears. cheatsheet.md lists, for every step, the error you
    should see.
  - A line starting `// ? ` is a probe: uncomment it and save. A probe `assert(F);` asks "do you know
    F here?" (it verifies: yes; it fails: not yet). Other probes are broken alternatives that show
    an error on purpose.
  - When a postcondition or overflow check fails, the ✔/✘ tree under the error (--expand-errors)
    shows which part the verifier could not prove.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file verus/hard/09_graphs_and_dynamic_programming/H059_edit_distance_with_script/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus H059` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no edit ops, no ed table).
Assumed: Verus basics (fn, requires/ensures, while loops with invariants, u32/u64, Vec and v@,
spec fn, proof fn), the M037 constructs (Vec::new/push, for loops, loop isolation, widening) and
the H057 ones (a row built by push, a bound lemma by induction, a lemma call in a proof block).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A walk on the number line: Rest stays, Hop(x) moves x to the right, Back moves 1 to the left.
pub enum Mv {
    Rest,
    Hop(u8),
    Back,
}

// pos(ms) is where the moves ms end, starting at 0; fare(ms) counts the moves that are not Rest.
// Both read ms from the FRONT: ms[0], then ms.drop_first() (ms without ms[0]).
pub open spec fn pos(ms: Seq<Mv>) -> int
    decreases ms.len(),
{
    if ms.len() == 0 {
        0
    } else {
        match ms[0] {
            Mv::Rest => pos(ms.drop_first()),
            Mv::Hop(x) => x + pos(ms.drop_first()),
            Mv::Back => pos(ms.drop_first()) - 1,
        }
    }
}

pub open spec fn fare(ms: Seq<Mv>) -> nat
    decreases ms.len(),
{
    if ms.len() == 0 { 0 } else { (if ms[0] is Rest { 0nat } else { 1nat }) + fare(ms.drop_first()) }
}

// A pen prints bytes: Ink(x) prints x, Blot ruins the page. print(ps) is Some(the bytes) or None.
// front(x, o) puts x in front of a Some page and keeps None.
pub enum Pen {
    Ink(u8),
    Blot,
}

pub open spec fn front(x: u8, o: Option<Seq<u8>>) -> Option<Seq<u8>> {
    match o {
        Some(p) => Some(seq![x] + p),
        None => None,
    }
}

pub open spec fn print(ps: Seq<Pen>) -> Option<Seq<u8>>
    decreases ps.len(),
{
    if ps.len() == 0 {
        Some(Seq::empty())
    } else {
        match ps[0] {
            Pen::Ink(x) => front(x, print(ps.drop_first())),
            Pen::Blot => None,
        }
    }
}

// last_n(s, i) is the last i elements of s; ones(s) counts the 1s in s, from the front.
pub open spec fn last_n(s: Seq<u8>, i: int) -> Seq<u8> {
    s.subrange(s.len() - i, s.len() as int)
}

pub open spec fn ones(s: Seq<u8>) -> nat
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { (if s[0] == 1 { 1nat } else { 0nat }) + ones(s.drop_first()) }
}

// meet(i, j): j when i is 0, i when j is 0, otherwise the smaller of meet(i - 1, j - 1) and
// 1 + meet(i - 1, j).
pub open spec fn meet(i: nat, j: nat) -> nat
    decreases i + j,
{
    if i == 0 {
        j
    } else if j == 0 {
        i
    } else {
        let p = meet((i - 1) as nat, (j - 1) as nat);
        let q = 1 + meet((i - 1) as nat, j);
        if p <= q { p } else { q }
    }
}

// ==== Part R ==================================================================================

// R1 · a bound on a min-recurrence needs only ONE recursive call: the min is at most its first
// branch, so the hypothesis at (i - 1, j - 1) bounds meet(i, j). The call adds that hypothesis
// to the CONTEXT. The second function calls the lemma in a proof block, so its bound discharges
// the overflow goal of `x + 1`.
proof fn r1_meet_le(i: nat, j: nat)
    ensures
        meet(i, j) <= i + j,
    decreases i + j,
{
    if i > 0 && j > 0 {
        // ? assert(meet((i - 1) as nat, (j - 1) as nat) <= i + j - 2);
        r1_meet_le((i - 1) as nat, (j - 1) as nat);  // ◀ R1
    }
}

fn r1_next(x: u64, i: u32, j: u32) -> (y: u64)
    requires
        x == meet(i as nat, j as nat),
    ensures
        y == x + 1,
{
    proof { r1_meet_le(i as nat, j as nat); }  // ◀ R1
    x + 1
}

// R2 · `match ms[0] { Mv::Rest => …, Mv::Hop(x) => …, Mv::Back => … }` in a proof fn, with
// `decreases ms.len()`: induction on a sequence of enum values. Each arm knows which variant
// ms[0] is (and names its payload x), so the verifier unfolds pos and fare there by that arm.
// Each arm needs its own recursive call on ms.drop_first(), with what that move leaves of k
// (k for Rest, k - x for Hop(x), k + 1 for Back): the call adds the lemma's `ensures` for the
// rest to the CONTEXT of that arm only.
proof fn r2_pos_le(ms: Seq<Mv>, k: int)
    requires
        pos(ms) == k,
    ensures
        k <= 255 * fare(ms),
    decreases ms.len(),
{
    if ms.len() > 0 {
        match ms[0] {
            Mv::Rest => {
                r2_pos_le(ms.drop_first(), k);  // ◀ R2
            },
            Mv::Hop(x) => {
                // ? assert(pos(ms.drop_first()) == k - x);
                r2_pos_le(ms.drop_first(), k - x);  // ◀ R2
            },
            Mv::Back => {
                r2_pos_le(ms.drop_first(), k + 1);  // ◀ R2
            },
        }
    }
}

// R3 · `o->0` names the payload of an Option, and `assert(r =~= y.drop_first());` changes the
// CONTEXT. From front(x, o) == Some(y) the verifier knows o is Some(r) with seq![x] + r == y, but
// it does not see that r is the term y.drop_first(), which unfolding ones(y) produces: =~=
// compares the two element by element, and afterwards they are equal.
proof fn r3_peel(x: u8, o: Option<Seq<u8>>, y: Seq<u8>)
    requires
        front(x, o) == Some(y),
    ensures
        ones(y) == (if x == 1 { 1nat } else { 0nat }) + ones(o->0),
{
    // ? assert(o is Some);
    let r = o->0;
    // ? assert(y[0] == x);
    // ? assert(Some(seq![x] + y.drop_first()) == Some(y));
    assert(r =~= y.drop_first());  // ◀ R3
}

// R4 · `assert(last_n(s, i).drop_first() =~= last_n(s, i - 1));` changes the CONTEXT. ones peels
// the FIRST element, and the last i elements without their first one are the last i - 1, but the
// verifier does not see that by itself: =~= makes it compare them element by element. After the
// assert, ones(last_n(s, i)) unfolds one step.
proof fn r4_unfold(s: Seq<u8>, i: int)
    requires
        0 < i <= s.len(),
    ensures
        ones(last_n(s, i)) == (if s[s.len() - i] == 1 { 1nat } else { 0nat }) + ones(last_n(s, i - 1)),
{
    // ? assert(last_n(s, i)[0] == s[s.len() - i]);
    assert(last_n(s, i).drop_first() =~= last_n(s, i - 1));  // ◀ R4
}

// R5 · `w.insert(0, x)` puts x in front of w: afterwards w@ is the old w@ with x inserted at 0.
// A spec fn that reads from the front (ones) unfolds on w@ to ones(w@.drop_first()), and the
// verifier must be told that w@.drop_first() is the old w@: name it first with `let ghost`, then
// compare with =~=. The assert changes the CONTEXT.
fn r5_front(v: Vec<u8>, x: u8) -> (w: Vec<u8>)
    ensures
        ones(w@) == (if x == 1 { 1nat } else { 0nat }) + ones(v@),
{
    let mut w = v;
    let ghost old_w = w@;
    w.insert(0, x);
    // ? assert(w@ == seq![x] + old_w);
    assert(w@.drop_first() =~= old_w);  // ◀ R5
    w
}

// R6 · `decreases k` on a recursive exec fn adds a GOAL at each recursive call: the measure at
// the call's arguments is smaller (and stays >= 0). It is part of the fn's statement; without it
// Verus rejects the recursive call. The call adds its `ensures` to the CONTEXT.
fn r6_hops(k: u8) -> (ms: Vec<Mv>)
    ensures
        fare(ms@) == k,
    decreases k,  // ◀ R6
{
    if k == 0 {
        return Vec::new();
    }
    let mut ms = r6_hops(k - 1);
    let ghost rest = ms@;
    ms.insert(0, Mv::Hop(1));
    assert(ms@.drop_first() =~= rest);
    ms
}

// R7 · the length of row x of a table t: Vec<Vec<u64>> is written t[x]@.len() in a trigger. An
// exec read t[i][j] needs j < t[i]@.len(), so a forall triggered on t[x]@.len() fires there and
// gives it. t[x].len() is another term (spec_vec_len(t[x])): a forall triggered on it does not
// fire at the read (the u parameter shows it).
fn r7_read(t: &Vec<Vec<u64>>, u: &Vec<Vec<u64>>, i: usize, j: usize, m: usize) -> (r: u64)
    requires
        i < t.len(),
        i < u.len(),
        j < m,
        forall|x: int| 0 <= x < t.len() ==> #[trigger] t[x]@.len() == m,  // ◀ R7
        forall|x: int| 0 <= x < u.len() ==> #[trigger] u[x].len() == m,
    ensures
        r == t[i as int][j as int],
{
    // ? let bad = u[i][j];
    t[i][j]
}

// R8 · `assert forall|ms| P(ms) implies Q(ms) by { lemma(ms); }` proves a statement about EVERY
// value ms: inside the block ms is arbitrary and P(ms) is known, and the block proves Q(ms). The
// lemma call there gives the lemma's `ensures` for that ms. Afterwards the forall is in the
// CONTEXT, which here is the postcondition.
proof fn r8_all()
    ensures
        forall|ms: Seq<Mv>| #[trigger] pos(ms) >= 510 ==> fare(ms) >= 2,
{
    assert forall|ms: Seq<Mv>| #[trigger] pos(ms) >= 510 implies fare(ms) >= 2 by {
        r2_pos_le(ms, pos(ms));  // ◀ R8
    }
}

// ==== Part W ==================================================================================

// W1 · R2 + R3 + R8: no pen script prints y with fewer than y.len() pens. Induction on the
// script with a match on ps[0]: in the Ink arm, peel the payload (R3) and call the lemma on the
// rest; the Blot arm prints None, which contradicts the `requires`. Then R8 states it for every
// script.
proof fn w1_len_le(ps: Seq<Pen>, y: Seq<u8>)
    requires
        print(ps) == Some(y),
    ensures
        y.len() <= ps.len(),
    decreases ps.len(),
{
    if ps.len() > 0 {
        match ps[0] {
            Pen::Ink(x) => {
                let r = print(ps.drop_first())->0;
                assert(r =~= y.drop_first());  // ◀ W1
                w1_len_le(ps.drop_first(), y.drop_first());  // ◀ W1
            },
            Pen::Blot => {},
        }
    }
}

proof fn w1_all(y: Seq<u8>)
    ensures
        forall|ps: Seq<Pen>| #[trigger] print(ps) == Some(y) ==> y.len() <= ps.len(),
{
    assert forall|ps: Seq<Pen>| #[trigger] print(ps) == Some(y) implies y.len() <= ps.len() by {
        w1_len_le(ps, y);  // ◀ W1
    }
}

// W2 · R4 + R5 + R6: a script of moves read off the last i elements of s, built by recursion
// toward i == 0 and insert(0, ..): Hop(1) for a 1, Rest for anything else. Both sides are
// unfolded one step: the script (R5) and the suffix (R4).
fn w2_hops(s: &Vec<u8>, i: usize) -> (ms: Vec<Mv>)
    requires
        i <= s.len(),
    ensures
        pos(ms@) == ones(last_n(s@, i as int)),
        fare(ms@) == ones(last_n(s@, i as int)),
    decreases i,
{
    if i == 0 {
        return Vec::new();
    }
    let mut ms = w2_hops(s, i - 1);
    let ghost rest = ms@;
    let mv = if s[s.len() - i] == 1 { Mv::Hop(1) } else { Mv::Rest };
    ms.insert(0, mv);
    assert(ms@.drop_first() =~= rest);  // ◀ W2
    assert(last_n(s@, i as int).drop_first() =~= last_n(s@, i - 1));  // ◀ W2
    ms
}

} // verus!
