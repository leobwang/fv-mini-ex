/* Guide for M133 (Group generate and propagate).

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
  - From a terminal: `tools/check-file verus/medium/11_hardware_arithmetic_and_isa_models/M133_group_generate_propagate/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M133` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no adders, no carries).
Assumed: Verus basics (spec fn, proof fn, Seq and s[i], s.len(), s.drop_first(), if/else in
proofs), induction by a proof fn that calls itself and `=~=` on `seq![x] + s` (M132's R1, R3).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// parity(s) = true when an odd number of bits of s are true. It peels off the FIRST element.
pub open spec fn parity(s: Seq<bool>) -> bool
    decreases s.len(),
{
    if s.len() == 0 { false } else { s[0] ^ parity(s.drop_first()) }
}

// scan(s, acc) = the same parity computed by a running accumulator: each bit is xor-ed into acc,
// and the tail is scanned with the NEW acc. The answer is the accumulator at the end.
pub open spec fn scan(s: Seq<bool>, acc: bool) -> bool
    decreases s.len(),
{
    if s.len() == 0 { acc } else { scan(s.drop_first(), acc ^ s[0]) }
}

// Tally = a summary of a run of bits: whether any bit is true, and whether all are.
pub struct Tally {
    pub any: bool,
    pub all: bool,
}

// join(x, y) = the summary of a run x followed by a run y.
pub open spec fn join(x: Tally, y: Tally) -> Tally {
    Tally { any: x.any || y.any, all: x.all && y.all }
}

// tally(s) = the summary of s: the first bit's summary joined with the tail's. The empty run's
// summary is Tally { any: false, all: true }, which join leaves unchanged.
pub open spec fn tally(s: Seq<bool>) -> Tally
    decreases s.len(),
{
    if s.len() == 0 {
        Tally { any: false, all: true }
    } else {
        join(Tally { any: s[0], all: s[0] }, tally(s.drop_first()))
    }
}

// ==== Part R ==================================================================================

// R1 · induction where the recursion CHANGES AN ARGUMENT. scan passes a new value, acc ^ s[0], to
// its recursive call, so the induction hypothesis needed is the lemma's ensures at that new value.
// The call `r1_scan(s.drop_first(), acc ^ s[0]);` changes the CONTEXT: the ensures for the tail
// AND the new accumulator is known after it. The ensures holds for every acc, so the call may pass
// any spec expression there.
proof fn r1_scan(s: Seq<bool>, acc: bool)
    ensures
        scan(s, acc) == (acc ^ parity(s)),
    decreases s.len(),
{
    if s.len() > 0 {
        // ? assert(scan(s.drop_first(), acc ^ s[0]) == (acc ^ s[0] ^ parity(s.drop_first())));
        r1_scan(s.drop_first(), acc ^ s[0]);  // ◀ R1
    }
}

// R2 · struct values in spec code. `Tally { any: e1, all: e2 }` builds one, `x.any` reads a field,
// and `x == y` on structs means "every field equal". The verifier knows that last fact by itself,
// both ways: no step is needed to prove two structs equal from their fields. Laws of a join built
// from && and || on the fields (identity, associativity) are known the same way. A false law
// still fails.
proof fn r2_struct(x: Tally, y: Tally, z: Tally) {
    // ? assert(Tally { any: x.any, all: x.all } == x);
    // ? assert(join(x, Tally { any: false, all: true }) == x);
    // ? assert(join(join(x, y), z) == join(x, join(y, z)));
    // ? assert(join(x, y) == x);
}

// R3 · `assert((s1 + s2).drop_first() =~= s1.drop_first() + s2);` changes the CONTEXT. s1 + s2 is
// s1 followed by s2. To unfold a first-element spec fn on it, the verifier needs "drop the first
// element of s1 + s2 and you get s1's tail followed by s2" (true when s1 is not empty). It does
// not see that by itself: state the equality in an assert. `=~=` (equal element by element) is the
// idiomatic form; plain `==` works as well (second probe). Afterwards the unfolding reaches
// parity(s1.drop_first() + s2). The first element itself, (s1 + s2)[0] == s1[0], is known.
proof fn r3_front(s1: Seq<bool>, s2: Seq<bool>)
    requires
        s1.len() > 0,
    ensures
        parity(s1 + s2) == (s1[0] ^ parity(s1.drop_first() + s2)),
{
    // ? assert((s1 + s2)[0] == s1[0]);
    // ? assert((s1 + s2).drop_first() == s1.drop_first() + s2);
    assert((s1 + s2).drop_first() =~= s1.drop_first() + s2);  // ◀ R3
}

// R4 · a lemma call at arguments YOU choose, including a spec value. `r1_scan(s, e)` gives
// scan(s, e) == (e ^ parity(s)) for whatever e is, even e = scan(s, acc). Each call changes the
// CONTEXT by one instance of the ensures; a proof that needs the fact at two points calls the
// lemma twice.
proof fn r4_twice(s: Seq<bool>, acc: bool)
    ensures
        scan(s, scan(s, acc)) == acc,
{
    r1_scan(s, acc);  // ◀ R4
    // ? assert(scan(s, scan(s, acc)) == (scan(s, acc) ^ parity(s)));
    r1_scan(s, scan(s, acc));  // ◀ R4
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 + R3: the summary of s1 + s2 is the join of the two summaries, by induction on s1
//   with s2 fixed.
//   base, s1 empty: s1 + s2 is s2, and join with the empty summary changes nothing: free (R2);
//   step: the hypothesis for s1's tail with the same s2 (R1), and what s1 + s2 drops to (R3).
//   The struct equality and the regrouping of join are then automatic (R2).
proof fn w1_tally_concat(s1: Seq<bool>, s2: Seq<bool>)
    ensures
        tally(s1 + s2) == join(tally(s1), tally(s2)),
    decreases s1.len(),
{
    if s1.len() == 0 {
        // ? assert(tally(s1 + s2) == tally(s2));
    } else {
        w1_tally_concat(s1.drop_first(), s2);  // ◀ W1
        assert((s1 + s2).drop_first() =~= s1.drop_first() + s2);  // ◀ W1
    }
}

// W2 · R4 + W1: three runs, no induction. Use W1 twice, at arguments chosen to match the two
//   joins (one of them at a concatenation, s1 + s2), and let R2's regrouping finish.
proof fn w2_three(s1: Seq<bool>, s2: Seq<bool>, s3: Seq<bool>)
    ensures
        tally(s1 + s2 + s3) == join(tally(s1), join(tally(s2), tally(s3))),
{
    w1_tally_concat(s1 + s2, s3);  // ◀ W2
    w1_tally_concat(s1, s2);  // ◀ W2
}

} // verus!
