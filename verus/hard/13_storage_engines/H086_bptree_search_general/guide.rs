/* Guide for H086 (B+-tree search at any height).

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
  - From a terminal: `tools/check-file verus/hard/13_storage_engines/H086_bptree_search_general/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus H086` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a log archive of timestamp
chunks, no keys, separators or values).
Assumed: Verus basics (fn, requires/ensures, loops with invariants, Vec and v@, Seq, spec fn,
proof fn, forall/exists, assert forall, Option, `r matches Some(v)`), enums and match, induction
with a proof fn that calls itself, and M161's routing loop over separators.
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A log archive: a Chunk holds a run of timestamps; a Dir holds sub-archives, each in a Box.
enum Arch {
    Chunk { ts: Vec<u64> },
    Dir { subs: Vec<Box<Arch>> },
}

// nsubs(a): how many sub-archives a Dir has (0 for a Chunk).
spec fn nsubs(a: Arch) -> int {
    match a {
        Arch::Chunk { .. } => 0,
        Arch::Dir { subs } => subs.len() as int,
    }
}

// stamps(a): every timestamp in a, chunk by chunk from left to right. A Dir's stamps are
// stamps_from(a, 0): sub-archive i's stamps followed by stamps_from(a, i + 1). The two fns call
// each other, so each decreases a tuple compared left to right: stamps(a) has (a, 1) and calls
// stamps_from(a, 0), which has (a, 0, nsubs(a)); stamps_from(a, i) calls stamps_from(a, i + 1)
// (the last entry shrinks) and stamps(*subs[i]) (the first entry shrinks: a part of a).
spec fn stamps(a: Arch) -> Seq<u64>
    decreases a, 1int,
{
    match a {
        Arch::Chunk { ts } => ts@,
        Arch::Dir { .. } => stamps_from(a, 0),
    }
}

spec fn stamps_from(a: Arch, i: int) -> Seq<u64>
    decreases a, 0int, nsubs(a) - i,
{
    match a {
        Arch::Chunk { .. } => Seq::empty(),
        Arch::Dir { subs } =>
            if 0 <= i < subs.len() { stamps(*subs[i]) + stamps_from(a, i + 1) } else { Seq::empty() },
    }
}

// tagged(ts): the timestamps of a chunk, each paired with its position, (position, timestamp).
spec fn tagged(ts: Seq<u64>) -> Seq<(int, u64)> {
    Seq::new(ts.len(), |j: int| (j, ts[j]))
}

// total_from(a, i): how many timestamps sub-archives i, i + 1, ... of a Dir hold together.
spec fn total_from(a: Arch, i: int) -> int
    decreases nsubs(a) - i,
{
    if a is Dir && 0 <= i < nsubs(a) { stamps(*a->subs[i]).len() + total_from(a, i + 1) } else { 0 }
}

// capped(a, m): every timestamp in a is below m (stated chunk by chunk, sub-archive by sub-archive).
spec fn capped(a: Arch, m: int) -> bool
    decreases a,
{
    match a {
        Arch::Chunk { ts } => forall|t: int| 0 <= t < ts.len() ==> #[trigger] ts[t] < m,
        Arch::Dir { subs } => forall|j: int| 0 <= j < subs.len() ==> capped(*#[trigger] subs[j], m),
    }
}

// ==== Part R ==================================================================================

// R1 · `assert(s[j] == x);` changes the CONTEXT: s.contains(x) is an `exists` over positions, and
// the verifier needs a term s[j] to try as the witness. For a sequence built with Seq::new, such
// as tagged(ts), nothing mentions tagged(ts)[j] until you write it; the assert does, and its
// value comes from the Seq::new body.
proof fn r1_witness(ts: Seq<u64>, j: int)
    requires
        0 <= j < ts.len(),
    ensures
        tagged(ts).contains((j, ts[j])),
{
    // ? assert(tagged(ts).contains((j, ts[j])));
    assert(tagged(ts)[j] == (j, ts[j]));  // ◀ R1
}

// R2 · a proof fn with `decreases nsubs(a) - i` that calls itself at i + 1 changes the GOAL LIST:
// induction on the index i, from the end back to i. The verifier unfolds stamps_from(a, i) and
// total_from(a, i) once each; the recursive call supplies the fact about the parts from i + 1 on.
// `a is Dir` tests the variant; `a->subs` is the Dir's field.
proof fn r2_count(a: Arch, i: int)
    requires
        a is Dir,
        0 <= i,
    ensures
        stamps_from(a, i).len() == total_from(a, i),
    decreases nsubs(a) - i,
{
    if i < nsubs(a) {
        r2_count(a, i + 1);  // ◀ R2
    }
}

// R3 · `vstd::seq_lib::lemma_seq_concat_contains_all_elements(x, y, e)` changes the CONTEXT: it
// adds (x + y).contains(e) <==> x.contains(e) || y.contains(e). The verifier does not know it
// by itself: contains is an `exists` over positions, and a position in x + y has to be matched
// with one in x or in y.
proof fn r3_concat(x: Seq<u64>, y: Seq<u64>, e: u64)
    requires
        y.contains(e),
    ensures
        (x + y).contains(e),
{
    // ? assert((x + y).contains(e));
    vstd::seq_lib::lemma_seq_concat_contains_all_elements(x, y, e);  // ◀ R3
}

// R4 · `assert forall|e: u64| Q(e) by { lemma(.., e); }` changes the GOAL LIST: a lemma call gives
// a fact for one value, and Q must hold for every e. Inside `by { }`, e is a fresh value; the
// call there proves Q(e), and the assert forall then adds the forall to the context.
proof fn r4_for_every(x: Seq<u64>, y: Seq<u64>, m: u64)
    requires
        forall|e: u64| e >= m ==> !x.contains(e) && !y.contains(e),
    ensures
        forall|e: u64| e >= m ==> !(x + y).contains(e),
{
    assert forall|e: u64| e >= m implies !(x + y).contains(e) by {
        vstd::seq_lib::lemma_seq_concat_contains_all_elements(x, y, e);  // ◀ R4
    }
}

// R5 · a proof fn with `decreases a` that calls itself on `*subs[j]` changes the GOAL LIST:
// structural induction. A value inside the Vec of Boxes of a is smaller than a, so the call
// terminates. Here the call is needed for every j, so it sits in an assert forall (R4).
proof fn r5_raise(a: Arch, m: int, m2: int)
    requires
        capped(a, m),
        m <= m2,
    ensures
        capped(a, m2),
    decreases a,
{
    match a {
        Arch::Chunk { .. } => {},
        Arch::Dir { subs } => {
            assert forall|j: int| 0 <= j < subs.len() implies capped(*subs[j], m2) by {
                r5_raise(*subs[j], m, m2);  // ◀ R5
            }
        },
    }
}

// R6 · `let j = choose|j: int| P(j);` changes the CONTEXT: when `exists|j| P(j)` is known, it
// names one such j, with P(j) known. With a name, a lemma can be called at that witness (here
// R5's lemma at the sub-archive j). The line `let j: int = 0;` stands for any index you could
// write without choose: comment out the choose and j is 0, an index nothing is known about. The
// second probe chooses at a condition no `exists` backs (capped at m - 1): Verus accepts the
// choose, the assert fails, and a "recommendation not met" note points at the choose.
proof fn r6_witness(a: Arch, m: int)
    requires
        a is Dir,
        exists|j: int| 0 <= j < nsubs(a) && capped(*a->subs[j], m),
    ensures
        exists|j: int| 0 <= j < nsubs(a) && capped(*a->subs[j], m + 1),
{
    let j: int = 0;
    let j = choose|j: int| 0 <= j < nsubs(a) && capped(*a->subs[j], m);  // ◀ R6
    // ? assert(capped(*a->subs[j], m + 1));
    // ? assert(capped(*a->subs[choose|i: int| 0 <= i < nsubs(a) && capped(*a->subs[i], m - 1)], m - 1));
    r5_raise(*a->subs[j], m, m + 1);
}

// R7 · an exec fn that calls itself needs `decreases self` (here a method of Arch) and changes the
// GOAL LIST: each recursive call must be on a smaller value, such as *subs[0]. A ghost parameter
// `Ghost(m): Ghost<int>` exists only for the proof: the caller writes `Ghost(e)` with e any spec
// expression, the requires may mention m, and exec code never reads it.
impl Arch {
    fn first(&self, Ghost(m): Ghost<int>) -> (r: Option<u64>)
        requires
            capped(*self, m),
        ensures
            r matches Some(x) ==> x < m,
        decreases self,  // ◀ R7
    {
        match self {
            Arch::Chunk { ts } => if ts.len() > 0 { Some(ts[0]) } else { None },
            Arch::Dir { subs } => {
                if subs.len() > 0 {
                    // ? let bad = subs[0].first(Ghost(m - 1));
                    // ? let again = self.first(Ghost(m));
                    subs[0].first(Ghost(m))
                } else {
                    None
                }
            },
        }
    }
}

// R8 · a loop invariant `f(c) == f(0)`, for a spec fn f that takes the loop's own step, changes
// the CONTEXT after the loop: skip_from(ts, m, c) moves c on while ts[c] < m, exactly as the loop
// does. Each pass unfolds skip_from once (the loop test is its if test), so the invariant is
// kept; when the loop stops, the test is false and skip_from(ts, m, c) is c itself.
spec fn skip_from(ts: Seq<u64>, m: u64, c: int) -> int
    decreases ts.len() - c,
{
    if 0 <= c < ts.len() && ts[c] < m { skip_from(ts, m, c + 1) } else { c }
}

fn r8_skip(ts: &Vec<u64>, m: u64) -> (c: usize)
    ensures
        c == skip_from(ts@, m, 0),
{
    let mut c: usize = 0;
    while c < ts.len() && ts[c] < m
        invariant
            c <= ts.len(),
            skip_from(ts@, m, c as int) == skip_from(ts@, m, 0),  // ◀ R8
        decreases ts.len() - c,
    {
        c = c + 1;
    }
    // ? assert(skip_from(ts@, m, c as int) == c);
    c
}

// ==== Part W ==================================================================================

// W1 · R7 + R3: the first timestamp, and a proof that it is one of the archive's stamps. After the
// recursive call, a `proof { }` block reasons about its result r: `match r` in proof code is
// fine (r is an exec value; only ghost values may not steer exec code). In a Dir, the stamps are
// stamps(*subs[0]) + stamps_from(self, 1), so R3 carries r's membership from the first part.
impl Arch {
    fn first_stamp(&self) -> (r: Option<u64>)
        ensures
            r matches Some(x) ==> stamps(*self).contains(x),
        decreases self,
    {
        match self {
            Arch::Chunk { ts } => if ts.len() > 0 { Some(ts[0]) } else { None },
            Arch::Dir { subs } => {
                if subs.len() > 0 {
                    let r = subs[0].first_stamp();
                    proof {
                        match r {
                            Some(x) => {
                                vstd::seq_lib::lemma_seq_concat_contains_all_elements(stamps(*subs[0]), stamps_from(*self, 1), x);  // ◀ W1
                            },
                            None => {},
                        }
                    }
                    r
                } else {
                    None
                }
            },
        }
    }
}

} // verus!
