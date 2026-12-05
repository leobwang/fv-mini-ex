/* Guide for H120 (MTT translation: DMA touches only registered pages).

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
  - From a terminal: `tools/check-file verus/hard/18_rdma_and_interconnects/H120_mtt_translation/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus H120` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (calendar days, weeks of 7 days
and bookings; no MR, no MTT, no segments, no pages).
Assumed: Verus basics (fn, requires/ensures, while and for loops with invariants and decreases,
loop isolation, u64, Vec and v@, Seq, spec fn, proof fn, structs, Option).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A calendar numbers days from 0. Week w is the days [7w, 7w + 7), so day d is in week d / 7.
pub open spec fn week(d: int) -> int {
    d / 7
}

// A Stay books cnt consecutive days, starting on day first.
pub struct Stay {
    pub first: u64,
    pub cnt: u64,
}

// stay_days(s): the day numbers of one stay, in order.
pub open spec fn stay_days(s: Stay) -> Seq<int> {
    Seq::new(s.cnt as nat, |i: int| s.first + i)
}

// days(ss): the day numbers of all stays, one stay after the other. Like most recursive spec fns
// on sequences it peels off the LAST stay.
pub open spec fn days(ss: Seq<Stay>) -> Seq<int>
    decreases ss.len(),
{
    if ss.len() == 0 { Seq::empty() } else { days(ss.drop_last()) + stay_days(ss.last()) }
}

// nights(ss): how many days all stays book, added up (also peels off the last stay).
pub open spec fn nights(ss: Seq<Stay>) -> int
    decreases ss.len(),
{
    if ss.len() == 0 { 0 } else { nights(ss.drop_last()) + ss.last().cnt }
}

// ==== Part R ==================================================================================

// R1 · `/` and `%` by a LITERAL change the CONTEXT by themselves: for x >= 0 the verifier knows
// x == 7 * (x / 7) + x % 7 and 0 <= x % 7 < 7. So "d + i is in d's week" needs no step when
// d % 7 + i < 7, and 7 - d % 7 (the days left in d's week) reaches the next week start. By a
// VARIABLE m only bounds are known: the same fact for m is unknown without a div_mod lemma.
proof fn r1_same_week(d: int, i: int)
    requires
        0 <= d,
        0 <= i,
        d % 7 + i < 7,
    ensures
        week(d + i) == week(d),
        (d + i) % 7 == d % 7 + i,
{
    // ? assert((d + (7 - d % 7)) % 7 == 0);
}

proof fn r1_variable(d: int, i: int, m: int)
    requires
        0 <= d,
        0 <= i,
        0 < m,
        d % m + i < m,
{
    // ? assert((d + i) / m == d / m);
}

// R2 · `assert(ss.push(s).drop_last() =~= ss);` changes the CONTEXT. days(ss.push(s)) unfolds by
// peeling off the last stay: days(ss.push(s).drop_last()) + stay_days(ss.push(s).last()). The
// verifier knows ss.push(s).last() == s, but it does not see that ss.push(s).drop_last() is ss.
// `=~=` makes it compare the two element by element; afterwards the unfolding is about ss.
proof fn r2_days_push(ss: Seq<Stay>, s: Stay)
    ensures
        days(ss.push(s)) == days(ss) + stay_days(s),
{
    // ? assert(ss.push(s).last() == s);
    assert(ss.push(s).drop_last() =~= ss);  // ◀ R2
}

// R3 · an invariant that holds only after the first pass is GUARDED by an implication,
// `i > 0 ==> J`, which changes the GOAL LIST: before the loop the goal is trivially true, and a
// pass must establish J for the new i, which is > 0. Unguarded, J fails before the loop.
fn r3_last(v: &Vec<u8>) -> (m: u8)
    requires
        v.len() > 0,
    ensures
        m == v[v.len() - 1],
{
    let mut m: u8 = 0;
    for i in 0..v.len()
        invariant
            i > 0 ==> m == v[i - 1],  // ◀ R3
            // ? m == v[i - 1],
    {
        m = v[i];
    }
    m
}

// R4 · a loop that walks [lo, hi) in pieces that end at a week's end or at hi keeps the
// DISJUNCTION `d == lo || d == hi || d % 7 == 0` (d is the start of the next piece). It changes
// the GOAL LIST: one more invariant to keep, and in exchange each pass knows that a piece after
// the first starts a new week, so the count of pieces grows with the week of the last day
// walked. The count is guarded by d > lo (R3): it says nothing before the first piece.
fn r4_weeks(lo: u64, hi: u64) -> (c: u64)
    requires
        lo < hi,
    ensures
        c == week(hi - 1) - week(lo as int) + 1,
{
    let mut d = lo;
    let mut c: u64 = 0;
    while d < hi
        invariant
            lo <= d <= hi,
            c <= d - lo,
            d == lo || d == hi || d % 7 == 0,  // ◀ R4
            d > lo ==> c == week(d - 1) - week(lo as int) + 1,  // ◀ R4
        decreases hi - d,
    {
        let room = 7 - d % 7;
        let step = if hi - d < room { hi - d } else { room };
        d = d + step;
        c = c + 1;
    }
    c
}

// R5 · a recursive call on ss.drop_last() in a proof fn with `decreases ss.len()` changes the
// CONTEXT: it is the induction hypothesis, the lemma's ensures for the shorter sequence. The
// spec fns unfold one level at ss by themselves; the hypothesis supplies the rest.
proof fn r5_count(ss: Seq<Stay>)
    ensures
        days(ss).len() == nights(ss),
    decreases ss.len(),
{
    if ss.len() > 0 {
        r5_count(ss.drop_last());  // ◀ R5
        // ? r5_count(ss);
    }
}

// R6 · an overflow-safe range test (as in M217): exec `d + k <= start + len` adds the goal
// "d + k fits in u64". Leave first when k > len; after that len - k cannot underflow, and
// d - start <= len - k says the same as d + k <= start + len over the integers.
fn r6_inside(start: u64, len: u64, d: u64, k: u64) -> (b: bool)
    requires
        start + len <= u64::MAX,
    ensures
        b <==> (k > 0 && start <= d && d + k <= start + len),
{
    // ? let bad: bool = d + k <= start + len;
    if k == 0 || d < start {
        return false;
    }
    if k > len { return false; }  // ◀ R6
    d - start <= len - k
}

// ==== Part W ==================================================================================

// W1 · R2: if every booked day so far lies before day 365, and a new stay ends by day 365,
// every booked day after pushing it does. After R2's equation, days(ss.push(s)) is days(ss)
// followed by stay_days(s), and the verifier splits the index t into the two parts by itself.
proof fn w1_push_in_year(ss: Seq<Stay>, s: Stay)
    requires
        forall|t: int| 0 <= t < days(ss).len() ==> #[trigger] days(ss)[t] < 365,
        s.first + s.cnt <= 365,
    ensures
        forall|t: int| 0 <= t < days(ss.push(s)).len() ==> #[trigger] days(ss.push(s))[t] < 365,
{
    r2_days_push(ss, s);  // ◀ W1
}

// W2 · R5 + W1: every stay ends by day 365, so every booked day lies before day 365. An
// induction from the back: the hypothesis for d = ss.drop_last() (R5), W1 as the step, and one
// `=~=` that tells the verifier d.push(ss.last()) is ss, so W1's conclusion is about ss.
proof fn w2_all_in_year(ss: Seq<Stay>)
    requires
        forall|j: int| 0 <= j < ss.len() ==> #[trigger] ss[j].first + ss[j].cnt <= 365,
    ensures
        forall|t: int| 0 <= t < days(ss).len() ==> #[trigger] days(ss)[t] < 365,
    decreases ss.len(),
{
    if ss.len() > 0 {
        let d = ss.drop_last();
        w2_all_in_year(d);  // ◀ W2
        w1_push_in_year(d, ss.last());  // ◀ W2
        assert(d.push(ss.last()) =~= ss);  // ◀ W2
    }
}

} // verus!
