/* Guide for M159 (Index range scan returns the table-scan rows).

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
  - From a terminal: `tools/check-file verus/medium/13_storage_engines/M159_index_range_scan_matches_table_scan/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M159` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a sensor log and a library
card catalog; no heap file, no index).
Assumed: Verus basics (fn, proof fn, requires/ensures, for loops with invariants, Vec and v@,
Vec::new/push, spec fn, forall/exists, Seq drop_last/subrange), and the M037 unfolding step.
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A sensor log s: Seq<(u32, u8)> of readings (timestamp, sensor id), oldest first.
// early(s, t) = the sensor ids of the readings with timestamp < t, in log order. Like most
// recursive spec fns on sequences it peels off the LAST reading.
spec fn early(s: Seq<(u32, u8)>, t: u32) -> Seq<u8>
    decreases s.len(),
{
    if s.len() == 0 {
        Seq::empty()
    } else if s.last().0 < t {
        early(s.drop_last(), t).push(s.last().1)
    } else {
        early(s.drop_last(), t)
    }
}

// in_time_order(s): timestamps never go down along the log.
spec fn in_time_order(s: Seq<(u32, u8)>) -> bool {
    forall|a: int, b: int| #![trigger s[a], s[b]] 0 <= a < b < s.len() ==> s[a].0 <= s[b].0
}

// A library: shelf[sl] is Some(isbn) when shelf slot sl holds a book, None when it is empty. The
// card catalog cards lists (isbn, slot) pairs. agree(cards, shelf): a card (b, sl) exists exactly
// when slot sl holds book b.
spec fn agree(cards: Seq<(u64, u32)>, shelf: Seq<Option<u64>>) -> bool {
    forall|b: u64, sl: u32| #[trigger] cards.contains((b, sl)) <==> (sl < shelf.len() && shelf[sl as int] == Some(b))
}

// listed_below(cards, lim, sl): some card for slot sl has an isbn below lim.
spec fn listed_below(cards: Seq<(u64, u32)>, lim: u64, sl: u32) -> bool {
    exists|b: u64| b < lim && cards.contains((b, sl))
}

// ==== Part R ==================================================================================

// R1 · a recursive call of the lemma itself, on s.drop_last(), changes the CONTEXT: the lemma's
// ensures at s.drop_last() is known after the call. That is the induction hypothesis. The
// verifier unfolds early(s, t) one level by itself (into early(s.drop_last(), t) and maybe a push),
// but it never does induction: the fact about early(s.drop_last(), t) must come from the call.
// `decreases s.len()` makes the call legal: s.drop_last() is shorter.
proof fn r1_len(s: Seq<(u32, u8)>, t: u32)
    ensures
        early(s, t).len() <= s.len(),
    decreases s.len(),
{
    if s.len() > 0 {
        r1_len(s.drop_last(), t);  // ◀ R1
    }
}

// R2 · `assert(x =~= y);` between two sequences built in different ways changes the CONTEXT: x
// and y are compared element by element, and afterwards x == y is known, so early(x, t) and
// early(y, t) are known equal. Without it the verifier does not see that s.subrange(0, s.len())
// is s, because the equality is needed inside a spec fn argument.
proof fn r2_whole(s: Seq<(u32, u8)>, t: u32)
    ensures
        early(s.subrange(0, s.len() as int), t) == early(s, t),
{
    // ? assert(s.subrange(0, s.len() as int).len() == s.len());
    assert(s.subrange(0, s.len() as int) =~= s);  // ◀ R2
}

// R3 · `while j < v.len() && v[j].0 < t` changes the GOAL LIST and the CONTEXT. `&&` tests the
// right side only when the left one holds, so the read v[j] is in bounds. The loop can stop early,
// at the first late reading. After the loop the guard is false: j == v.len(), or v[j].0 >= t.
// That says nothing about j <= v.len(), so that goes into the invariant. A `while` needs
// `decreases`; v.len() - j shrinks on every pass.
fn r3_first_late(v: &Vec<(u32, u8)>, t: u32) -> (j: usize)
    ensures
        j <= v.len(),
        j < v.len() ==> v[j as int].0 >= t,
{
    let mut j: usize = 0;
    while j < v.len() && v[j].0 < t
        invariant
            j <= v.len(),  // ◀ R3
        decreases v.len() - j,
    {
        // ? assert(v[j as int].0 < t);
        j += 1;
    }
    // ? assert(j == v.len() || v[j as int].0 >= t);
    j
}

// R4 · `w@ == early(v@.subrange(0, j as int), t)` as a loop invariant changes the GOAL LIST: "w is
// the filter of the readings scanned so far". Keeping it needs the M037 unfolding step: the
// longer prefix without its last reading is the shorter prefix. The filter keeps a reading or
// skips it, and the `if` in the body does the same.
fn r4_collect(v: &Vec<(u32, u8)>, t: u32, n: usize) -> (w: Vec<u8>)
    requires
        n <= v.len(),
    ensures
        w@ == early(v@.subrange(0, n as int), t),
{
    let mut w: Vec<u8> = Vec::new();
    for j in 0..n
        invariant
            n <= v.len(),
            w@ == early(v@.subrange(0, j as int), t),  // ◀ R4
    {
        assert(v@.subrange(0, j + 1).drop_last() =~= v@.subrange(0, j as int));  // ◀ R4
        if v[j].0 < t {
            w.push(v[j].1);
        }
    }
    w
}

// R5 · a sortedness forall with trigger `s[a], s[b]` changes the CONTEXT with no step of yours:
// it fires wherever two reads s[x] and s[y] both appear. To prove a `forall|k| … s[k] …` goal the
// verifier takes an arbitrary k, and the terms s[j] (from the requires) and s[k] fire it, giving
// s[j].0 <= s[k].0. So "every reading from j on is late" follows from one late reading.
proof fn r5_later(s: Seq<(u32, u8)>, j: int, t: u32)
    requires
        in_time_order(s),  // ◀ R5
        0 <= j < s.len(),
        s[j].0 >= t,
    ensures
        forall|k: int| j <= k < s.len() ==> (#[trigger] s[k]).0 >= t,
{
    // ? assert(s[s.len() - 1].0 >= t);
}

// R6 · a lemma call inside `assert forall|x| P(x) by { lemma(x); }` changes the CONTEXT: in the
// block x is arbitrary, the call gives the lemma's ensures at that x, and afterwards the forall is
// known. A lemma that is called once gives its fact at one argument only.
proof fn r6_every_t(s: Seq<(u32, u8)>)
    ensures
        forall|t: u32| (#[trigger] early(s, t)).len() <= s.len(),
{
    assert forall|t: u32| (#[trigger] early(s, t)).len() <= s.len() by {
        r1_len(s, t);  // ◀ R6
    }
}

// R7 · `assert(cards.contains((b0, sl)));` changes the CONTEXT and supplies a witness. The goal
// `exists|b| b < lim && cards.contains((b, sl))` is proved only when a term
// cards.contains((x, sl)) is already around for some x; the verifier does not search for b. The
// assert writes that term with x = the book on the shelf, which also fires agree's forall (its
// trigger is cards.contains(..)), so the assert itself verifies.
proof fn r7_witness(shelf: Seq<Option<u64>>, cards: Seq<(u64, u32)>, lim: u64, sl: u32)
    requires
        agree(cards, shelf),
        sl < shelf.len(),
        shelf[sl as int] is Some,
        shelf[sl as int]->0 < lim,
    ensures
        exists|b: u64| b < lim && cards.contains((b, sl)),
{
    // ? assert(exists|b: u64| b < lim && cards.contains((b, sl)));
    assert(cards.contains((shelf[sl as int]->0, sl)));  // ◀ R7
}

// ==== Part W ==================================================================================

// W1 · R1 + R2: readings that are all late, appended to a log, add nothing to early.
//   Induction on u (R1): the hypothesis is about s + u.drop_last(), the goal unfolds
//   (s + u).drop_last(); one =~= says they are the same sequence (R2). The base case (u empty)
//   needs no step: for an empty u the verifier already knows s + u == s, a built-in Seq fact.
//   It does not know s.subrange(0, s.len()) == s that way (R2).
proof fn w1_late_tail(s: Seq<(u32, u8)>, u: Seq<(u32, u8)>, t: u32)
    requires
        forall|k: int| 0 <= k < u.len() ==> (#[trigger] u[k]).0 >= t,
    ensures
        early(s + u, t) == early(s, t),
    decreases u.len(),
{
    if u.len() > 0 {
        w1_late_tail(s, u.drop_last(), t);  // ◀ W1
        assert((s + u).drop_last() =~= s + u.drop_last());  // ◀ W1
    }
}

// W2 · R3 + R4 + R5 + W1: collect the readings before t, stopping at the first late one.
//   loop: the && guard (R3), the filter-so-far invariant and the unfolding step (R4);
//   after the loop: the rest of the log is late (R5, no step), and W1 drops it.
fn w2_before(v: &Vec<(u32, u8)>, t: u32) -> (w: Vec<u8>)
    requires
        in_time_order(v@),
    ensures
        w@ == early(v@, t),
{
    let mut w: Vec<u8> = Vec::new();
    let mut j: usize = 0;
    while j < v.len() && v[j].0 < t
        invariant
            j <= v.len(),
            w@ == early(v@.subrange(0, j as int), t),  // ◀ W2
        decreases v.len() - j,
    {
        assert(v@.subrange(0, j + 1).drop_last() =~= v@.subrange(0, j as int));  // ◀ W2
        w.push(v[j].1);
        j += 1;
    }
    proof {
        let u = v@.subrange(j as int, v.len() as int);
        assert(v@ =~= v@.subrange(0, j as int) + u);  // ◀ W2
        w1_late_tail(v@.subrange(0, j as int), u, t);  // ◀ W2
    }
    w
}

// W3 · R7 inside a `<==>`: under agree, slot sl is listed below lim exactly when it holds a book
//   below lim. The ==> direction needs nothing: the exists gives a card, and agree turns it into
//   the shelf fact. The <== direction needs the witness card (R7).
proof fn w3_join(shelf: Seq<Option<u64>>, cards: Seq<(u64, u32)>, lim: u64)
    requires
        agree(cards, shelf),
    ensures
        forall|sl: u32| #[trigger] listed_below(cards, lim, sl) <==>
            (sl < shelf.len() && shelf[sl as int] is Some && shelf[sl as int]->0 < lim),
{
    assert forall|sl: u32| #[trigger] listed_below(cards, lim, sl) <==>
        (sl < shelf.len() && shelf[sl as int] is Some && shelf[sl as int]->0 < lim) by {
        if sl < shelf.len() && shelf[sl as int] is Some && shelf[sl as int]->0 < lim {
            assert(cards.contains((shelf[sl as int]->0, sl)));  // ◀ W3
        }
    }
}

} // verus!
