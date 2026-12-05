/* Guide for H115 (Age-counter LRU refines the recency list).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment. Verus checks saved files: keep the
  "Watch Verus" task running (or press Cmd+Shift+B) and errors show in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/) and save:
    the error that the step fixes appears. cheatsheet.md lists, for every step, the error you
    should see.
  - A line starting `// ? ` is a probe: uncomment it and save. A probe `assert(F);` asks "do you know
    F here?" (it verifies: yes; it fails: not yet). Other probes are broken alternatives that show
    an error on purpose.
  - When a postcondition or an assertion fails, the ✔/✘ tree under the error (--expand-errors)
    shows which part the verifier could not prove.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file verus/hard/17_memory_hierarchy/H115_lru_age_counters/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus H115` runs every experiment and
    prints what it says. To try a step of the exercise, copy problem.rs, edit the copy and run
    `tools/check-file <copy>`.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no ages, no ways, no recency list).
Assumed: Verus basics (fn, requires/ensures, for loops with invariants, Vec and v@, v.set,
spec fn, proof fn, structs and impl blocks, &mut self with old(self)/final(self), forall in specs).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A round-robin arbiter for 8 request lines. pri[l] is line l's priority: 0 is served first, 7
// last. line_at(pri, k) is "the line whose priority is k", picked with choose. After each round
// every priority moves up one place and the line just served (priority 0) goes to the back (7):
// that is rot. ok() says pri is a permutation of 0..8: every priority is below 8, no two lines
// share one, and every priority 0..7 is held by some line.
pub open spec fn line_at(pri: Seq<u8>, k: int) -> int {
    choose|l: int| 0 <= l < 8 && pri[l] == k
}

pub open spec fn rot(a: u8) -> u8 {
    if a == 0 { 7 } else { (a - 1) as u8 }
}

pub struct Arb {
    pub pri: Vec<u8>,
}

impl Arb {
    pub open spec fn ok(&self) -> bool {
        &&& self.pri.len() == 8
        &&& forall|l: int| 0 <= l < 8 ==> #[trigger] self.pri[l] < 8
        &&& forall|l: int, m: int| 0 <= l < 8 && 0 <= m < 8 && #[trigger] self.pri[l] == #[trigger] self.pri[m] ==> l == m
        &&& forall|k: int| 0 <= k < 8 ==> 0 <= #[trigger] line_at(self.pri@, k) < 8 && self.pri[line_at(self.pri@, k)] == k
    }
}

// ==== Part R ==================================================================================

// R1 · `choose|l| P(l)` in a spec fn changes the CONTEXT only once a witness is known: the chosen
// value satisfies P when some value does, and the verifier does not search for that value. An
// `assert(P(w));` at a concrete w (here the line whose priority is 2) puts it in the context, and
// then P(line_at(pri, 2)) is known. Without a witness the chosen value is an arbitrary int.
proof fn r1_choose(pri: Seq<u8>)
    requires
        pri.len() == 8,
        forall|l: int| 0 <= l < 8 ==> #[trigger] pri[l] == 7 - l,
    ensures
        0 <= line_at(pri, 2) < 8,
        pri[line_at(pri, 2)] == 2,
{
    // ? assert(pri[line_at(pri, 2)] == 2);
    assert(pri[5] == 2);  // ◀ R1
}

// R2 · `assert forall|k| R(k) implies Q(k) by { … }` changes the CONTEXT for every k at once. Inside
// the block k is arbitrary with R(k) known; when Q(k) needs a witness that depends on k, name it
// with a `let` that splits the cases, and assert P at it. Here pri[l] == (l + 3) % 8, so the line
// holding k is k - 3 for k >= 3 and k + 5 otherwise.
proof fn r2_witness(pri: Seq<u8>)
    requires
        pri.len() == 8,
        forall|l: int| 0 <= l < 8 ==> #[trigger] pri[l] == (l + 3) % 8,
    ensures
        forall|k: int| 0 <= k < 8 ==> 0 <= #[trigger] line_at(pri, k) < 8 && pri[line_at(pri, k)] == k,
{
    assert forall|k: int| 0 <= k < 8 implies 0 <= #[trigger] line_at(pri, k) < 8 && pri[line_at(pri, k)] == k by {
        let u = if k >= 3 { k - 3 } else { k + 5 };
        // ? assert(pri[k - 3] == k);
        assert(pri[u] == k);  // ◀ R2
    }
}

// R3 · injectivity changes the CONTEXT: with "no two lines share a priority" known, a line u with
// pri[u] == k IS line_at(pri, k). The chosen line holds k (u is the witness), u holds k, so the
// injectivity forall, triggered by the two reads pri[line_at(pri, k)] and pri[u], makes them equal.
proof fn r3_unique(pri: Seq<u8>, u: int, k: int)
    requires
        pri.len() == 8,
        0 <= u < 8,
        pri[u] == k,
        forall|l: int, m: int| 0 <= l < 8 && 0 <= m < 8 && #[trigger] pri[l] == #[trigger] pri[m] ==> l == m,  // ◀ R3
    ensures
        line_at(pri, k) == u,
{
    // ? assert(pri[line_at(pri, k)] == k);
}

// R4 · a `for` loop that rewrites a `&mut Vec` in place changes the GOAL LIST: it needs the length
// and two ranges in its invariant, written against old(pri), the Vec at the start of the function.
// Entries before i are done (new value, a spec fn of the old one), entries from i on are untouched.
// At i == n the "done" range is everything: the ensures.
fn r4_rotate(pri: &mut Vec<u8>)
    ensures
        final(pri).len() == old(pri).len(),
        forall|l: int| 0 <= l < final(pri).len() ==> #[trigger] final(pri)[l] == rot(old(pri)[l]),
{
    let n = pri.len();
    for i in 0..n
        invariant
            pri.len() == n,  // ◀ R4
            forall|l: int| 0 <= l < i ==> #[trigger] pri[l] == rot(old(pri)[l]),  // ◀ R4
            forall|l: int| i <= l < n ==> #[trigger] pri[l] == old(pri)[l],  // ◀ R4
    {
        let a = pri[i];
        if a == 0 {
            pri.set(i, 7);
        } else {
            pri.set(i, a - 1);
        }
    }
}

// R5 · a guard changes the GOAL of an exec `+ 1`: on u8, a + 1 must stay below 256. Under
// `if a < c` with c: u8, a < c <= 255 gives a + 1 <= 255, so the guarded increment needs no
// bound of its own. An unguarded one does.
fn r5_guarded(a: u8, c: u8) -> (b: u8)
    ensures
        b == if a < c { a + 1 } else { a as int },
{
    // ? let bad: u8 = a + 1;
    if a < c { a + 1 } else { a }
}

impl Arb {
    // R6 · a lemma about two states of a struct, called with `*old(self)` and `*self`, changes the
    // CONTEXT of a `&mut self` method: `*old(self)` is the whole struct at entry and `*self` the
    // struct now, as spec values. The lemma's own proof can use the OLD state's chosen value as a
    // witness for the NEW state: the line that held priority 0 holds 7 after a rotation.
    fn r6_rotate(&mut self)
        requires
            old(self).ok(),
        ensures
            0 <= line_at(final(self).pri@, 7) < 8,
            final(self).pri[line_at(final(self).pri@, 7)] == 7,
    {
        r4_rotate(&mut self.pri);
        proof {
            r6_back_of_queue(*old(self), *self);  // ◀ R6
        }
    }
}

proof fn r6_back_of_queue(a: Arb, b: Arb)
    requires
        a.ok(),
        b.pri.len() == 8,
        forall|l: int| 0 <= l < 8 ==> #[trigger] b.pri[l] == rot(a.pri[l]),
    ensures
        0 <= line_at(b.pri@, 7) < 8,
        b.pri[line_at(b.pri@, 7)] == 7,
{
    assert(b.pri[line_at(a.pri@, 0)] == 7);  // ◀ R6
}

// R7 · `seq![x] + s.remove(i)` changes nothing that needs a step: remove is an open spec fn (two
// subranges added), so the index shift is known (entries before i stay, entries after i move down
// one), and `==` between two Seqs written in an ensures or assert is checked entry by entry.
proof fn r7_remove(s: Seq<int>)
    requires
        s.len() == 6,
{
    // ? assert((seq![9int] + s.remove(2))[2] == s[1]);
    // ? assert((seq![9int] + s.remove(2))[4] == s[4]);
    // ? assert(s.remove(5) == s.drop_last());
    // ? assert(seq![9int] + s.remove(2) == seq![9int, s[0], s[1], s[3], s[4], s[5]]);
}

impl Arb {
    // R8 · a search loop over `&self` changes the GOAL LIST like any loop: inside it the requires are
    // not known (loop isolation), so restate self.ok() in the invariant. With "no line before i has
    // priority 0", the return inside the loop proves the ensures by injectivity (R3), and the
    // code after the loop is unreachable: ok() says line_at(pri, 0) holds 0, and the invariant at
    // i == 8 says no line does.
    fn r8_first_served(&self) -> (l: usize)
        requires
            self.ok(),
        ensures
            l == line_at(self.pri@, 0),
    {
        for i in 0..8
            invariant
                self.ok(),  // ◀ R8
                forall|m: int| 0 <= m < i ==> #[trigger] self.pri[m] != 0,  // ◀ R8
        {
            if self.pri[i] == 0 {
                return i;
            }
        }
        0
    }
}

// ==== Part W ==================================================================================

impl Arb {
    // W1 · R2 + R4 + R6: a full rotation keeps ok(). The loop is R4's; the two-state lemma
    // proves the "every priority is held" clause with one witness per k (R2), each an OLD chosen
    // line (R6): k is now held by the line that held k + 1, and 7 by the line that held 0. The
    // bound and the injectivity clauses need no step: rot keeps priorities below 8 and is
    // one-to-one on them.
    fn w1_round(&mut self)
        requires
            old(self).ok(),
        ensures
            final(self).ok(),
    {
        r4_rotate(&mut self.pri);
        proof {
            w1_rotated_ok(*old(self), *self);  // ◀ W1
        }
    }
}

proof fn w1_rotated_ok(a: Arb, b: Arb)
    requires
        a.ok(),
        b.pri.len() == 8,
        forall|l: int| 0 <= l < 8 ==> #[trigger] b.pri[l] == rot(a.pri[l]),
    ensures
        b.ok(),
{
    assert forall|k: int| 0 <= k < 8 implies 0 <= #[trigger] line_at(b.pri@, k) < 8 && b.pri[line_at(b.pri@, k)] == k by {
        let u = if k == 7 { line_at(a.pri@, 0) } else { line_at(a.pri@, k + 1) };
        assert(b.pri[u] == k);  // ◀ W1
    }
}

} // verus!
