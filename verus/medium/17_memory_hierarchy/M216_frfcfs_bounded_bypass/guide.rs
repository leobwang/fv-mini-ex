/* Guide for M216 (FR-FCFS with a row-hit cap).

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
  - From a terminal: `tools/check-file verus/medium/17_memory_hierarchy/M216_frfcfs_bounded_bypass/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus M216` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no DRAM, no request queue).
Assumed: Verus basics (fn, proof fn, requires/ensures, while loops with invariants and
`decreases`, assert, enums and match, structs with spec fns, &mut self with old/final, Vec and
v@, Seq, tuples).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A network link sees a trace of events: a packet is sent, or an acknowledgement arrives.
pub enum Net {
    Send,
    Ack,
}

// outstanding(p, evs) = the packets still unacknowledged after the trace evs, starting from p.
// Like every trace spec here it peels off the FIRST event and recurses on the rest.
pub open spec fn outstanding(p: nat, evs: Seq<Net>) -> nat
    decreases evs.len(),
{
    if evs.len() == 0 {
        p
    } else {
        match evs[0] {
            Net::Send => outstanding(p + 1, evs.drop_first()),
            Net::Ack => outstanding(if p > 0 { (p - 1) as nat } else { 0 }, evs.drop_first()),
        }
    }
}

// first_at(s, x, i) = the first index k >= i with s[k] == x, or s.len() when there is none.
// A shelf of item codes s: where is the next item of kind x, from slot i on?
pub open spec fn first_at(s: Seq<u8>, x: u8, i: nat) -> nat
    decreases s.len() - i,
{
    if i >= s.len() {
        s.len()
    } else if s[i as int] == x {
        i
    } else {
        first_at(s, x, i + 1)
    }
}

// A library hold shelf: slot k holds book titles[k], reserved for patron holders[k]. Its spec
// state is one sequence of (title, holder) pairs plus a running count of loans.
pub struct ShelfState {
    pub slots: Seq<(u64, u64)>,
    pub loans: nat,
}

pub struct Shelf {
    pub titles: Vec<u64>,
    pub holders: Vec<u64>,
    pub loans: u64,
}

impl Shelf {
    pub open spec fn state(&self) -> ShelfState {
        ShelfState {
            slots: Seq::new(self.titles.len() as nat, |k: int| (self.titles[k], self.holders[k])),
            loans: self.loans as nat,
        }
    }
}

// A retry budget: a link resends a packet on each timeout, at most 3 times in a row.
pub struct Link {
    pub tries: nat,
    pub sent: nat,
}

pub enum Wire {
    Timeout,
    Data,
}

// retries(l, evs) = the resends before the link gives up (tries reached 3) or the trace ends.
pub open spec fn retries(l: Link, evs: Seq<Wire>) -> nat
    decreases evs.len(),
{
    if evs.len() == 0 {
        0
    } else {
        match evs[0] {
            Wire::Data => retries(Link { tries: l.tries, sent: l.sent + 1 }, evs.drop_first()),
            Wire::Timeout => if l.tries >= 3 {
                0
            } else {
                1 + retries(Link { tries: l.tries + 1, sent: l.sent + 1 }, evs.drop_first())
            },
        }
    }
}

// ==== Part R ==================================================================================

// R1 · induction over an event trace changes the CONTEXT: a recursive call of the lemma on the
// rest of the trace, evs.drop_first(), at the state the spec fn recurses on, adds the lemma's
// ensures for that smaller trace. A trace spec matches on evs[0], so the proof matches too, with
// one call per arm: each arm moves the state differently.
proof fn r1_outstanding(p: nat, evs: Seq<Net>)
    ensures
        outstanding(p, evs) <= p + evs.len(),
    decreases evs.len(),
{
    if evs.len() > 0 {
        match evs[0] {
            Net::Send => {
                r1_outstanding(p + 1, evs.drop_first());  // ◀ R1
            },
            Net::Ack => {
                r1_outstanding(if p > 0 { (p - 1) as nat } else { 0 }, evs.drop_first());  // ◀ R1
            },
        }
    }
}

// R2 · a recursive spec fn with an index parameter changes the CONTEXT one level at a time: each
// call that a line mentions unfolds once, and the call that unfolding produces stays folded until
// a line mentions it. first_at(s, x, 0) unfolds to first_at(s, x, 1), and that needs its own
// mention.
proof fn r2_unfold(s: Seq<u8>, x: u8)
    requires
        s.len() == 3,
        s[0] != x,
        s[1] == x,
    ensures
        first_at(s, x, 0) == 1,
{
    // ? assert(first_at(s, x, 0) == first_at(s, x, 1));
    assert(first_at(s, x, 1) == 1);  // ◀ R2
}

// R3 · a search loop for a recursive first-index spec fn keeps the invariant "the answer from i is
// the answer from 0", f(i) == f(0). It holds at i == 0 by itself. A pass that moves on from a
// non-match keeps it, because the body's mention of f(i) unfolds to f(i + 1) (R2). A match at i
// returns i == f(i). At the exit, i <= len and the failed guard give i == len, and f(len) == len.
fn r3_scan(v: &Vec<u8>, x: u8) -> (r: usize)
    ensures
        r == first_at(v@, x, 0),
{
    let mut i: usize = 0;
    while i < v.len()
        invariant
            i <= v.len(),  // ◀ R3
            first_at(v@, x, i as nat) == first_at(v@, x, 0),  // ◀ R3
        decreases v.len() - i,
    {
        if v[i] == x {
            return i;
        }
        // ? assert(first_at(v@, x, i as nat) == first_at(v@, x, (i + 1) as nat));
        i = i + 1;
    }
    i
}

// R4 · `Seq::new(n, |k: int| (a[k], b[k]))` changes the CONTEXT: it is the spec view of two
// parallel Vecs as one sequence of pairs. Its length n and every entry, (a[k], b[k]) for
// 0 <= k < n, are known with no step. An entry beyond n is unknown.
proof fn r4_pairs(sh: Shelf)
    requires
        sh.titles.len() == 3,
{
    // ? assert(sh.state().slots.len() == 3);
    // ? assert(sh.state().slots[1] == (sh.titles[1], sh.holders[1]));
    // ? assert(sh.state().slots[1].1 == sh.holders[1]);
    // ? assert(sh.state().slots[3] == (sh.titles[3], sh.holders[3]));
}

// R5 · `v.remove(i)` changes the GOAL, then the CONTEXT: it adds the goal i < v.len() ("precondition
// not satisfied", pointing into std_specs/vec.rs). Afterwards it has returned old v[i], and v@ is
// old v@.remove(i): the entries after i moved down one place, and the length is one less.
fn r5_remove(v: &mut Vec<u64>) -> (r: u64)
    requires
        old(v).len() == 4,
    ensures
        r == old(v)[1],
        final(v)@ == old(v)@.remove(1),
{
    let mut r: u64 = 0;
    r = v.remove(1);  // ◀ R5
    // ? let bad = v.remove(3);
    r
}

// R6 · `==` between two structs that hold a Seq changes the GOAL only field by field, and the
// solver compares the Seq fields as whole values: the element-by-element comparison that `==`
// between two Seqs gets in an assert or ensures (=~=) is not applied inside a struct. So assert
// the field with =~= first; afterwards the struct == follows.
proof fn r6_struct_eq(s: Seq<(u64, u64)>)
    ensures
        (ShelfState { slots: s.push((7, 7)).drop_last(), loans: 0 }) == (ShelfState { slots: s, loans: 0 }),
{
    assert(s.push((7, 7)).drop_last() =~= s);  // ◀ R6
}

// ==== Part W ==================================================================================

// W1 · R1 with a capped counter: the retry budget never exceeds 3 - tries. The two arms are R1's;
// the Timeout arm calls the lemma only where retries recurses (tries < 3), and there tries + 1 is
// still <= 3, so the call's requires holds.
proof fn w1_retry_budget(l: Link, evs: Seq<Wire>)
    requires
        l.tries <= 3,
    ensures
        retries(l, evs) <= 3 - l.tries,
    decreases evs.len(),
{
    if evs.len() > 0 {
        match evs[0] {
            Wire::Data => {
                w1_retry_budget(Link { tries: l.tries, sent: l.sent + 1 }, evs.drop_first());  // ◀ W1
            },
            Wire::Timeout => {
                if l.tries < 3 {
                    w1_retry_budget(Link { tries: l.tries + 1, sent: l.sent + 1 }, evs.drop_first());  // ◀ W1
                }
            },
        }
    }
}

impl Shelf {
    // W2 · R4 + R5 + R6: lend the book in slot k. Remove slot k from BOTH parallel Vecs (R5), so
    // the pair sequence (R4) loses entry k; then assert the pair sequence with =~= (R6) so the
    // struct == in the ensures follows.
    fn w2_lend(&mut self, k: usize) -> (t: u64)
        requires
            old(self).titles.len() == old(self).holders.len(),
            k < old(self).titles.len(),
            old(self).loans < 1000,
        ensures
            final(self).titles.len() == final(self).holders.len(),
            t == old(self).titles[k as int],
            final(self).state() == (ShelfState {
                slots: old(self).state().slots.remove(k as int),
                loans: old(self).state().loans + 1,
            }),
    {
        let t = self.titles.remove(k);
        self.holders.remove(k);  // ◀ W2
        self.loans = self.loans + 1;
        assert(self.state().slots =~= old(self).state().slots.remove(k as int));  // ◀ W2
        t
    }
}

} // verus!
