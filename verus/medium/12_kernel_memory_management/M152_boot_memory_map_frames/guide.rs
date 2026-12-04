/* Guide for M152 (Usable frames from the E820 map).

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
  - From a terminal: `tools/check-file verus/medium/12_kernel_memory_management/M152_boot_memory_map_frames/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M152` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (shifts on a timeline of minutes,
not memory entries and frames).
Assumed: Verus basics (fn, requires/ensures, while/for loops with invariants, u16/u64, Vec and v@,
structs, spec fn, proof fn, forall and exists).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A Span is a work shift on a timeline of minutes: it covers the minutes [from, from + len).
pub struct Span {
    pub from: u16,
    pub len: u16,
}

// Shift k of v is on duty at minute p. Like the exercise's spec fns, it takes the sequence and
// an index, so the only term an `exists` over k can match is `on_duty(v, k, p)` itself.
pub open spec fn on_duty(v: Seq<Span>, k: int, p: nat) -> bool {
    v[k].from <= p && p < v[k].from + v[k].len
}

// Every event time in v lies before hour h (before minute h * 60).
pub open spec fn all_before(v: Seq<u64>, h: nat) -> bool {
    forall|k: int| 0 <= k < v.len() ==> v[k] < h * 60
}

// ==== Part R ==================================================================================

// R1 · a bound restated in the invariant changes the CONTEXT inside the loop, and with it the
// overflow goal of `h * 60`. A product with a LITERAL is linear, so the verifier proves
// h * 60 < 60_000 from h < n <= 1000 by itself (the probe). Without the bound, h is any u64.
fn r1_starts(n: u64) -> (w: Vec<u64>)
    requires
        n <= 1000,
    ensures
        w.len() == n,
{
    let mut w: Vec<u64> = Vec::new();
    for h in 0..n
        invariant
            n <= 1000,  // ◀ R1
            w.len() == h,
    {
        // ? assert(h * 60 < 60_000);
        w.push(h * 60);
    }
    w
}

// R2 · a `forall` precondition restated in the invariant changes the CONTEXT inside the loop: it
// is a fact about every element, and it fires at the element the body reads (its trigger is
// v[k], and `&v[i]` is v[i]). Then `s.from + s.len` has a bound and cannot overflow.
fn r2_latest(v: &Vec<Span>) -> (t: u16)
    requires
        forall|k: int| #![trigger v[k]] 0 <= k < v.len() ==> v[k].from + v[k].len <= 1440,
    ensures
        t <= 1440,
{
    let mut t: u16 = 0;
    for i in 0..v.len()
        invariant
            forall|k: int| #![trigger v[k]] 0 <= k < v.len() ==> v[k].from + v[k].len <= 1440,  // ◀ R2
            t <= 1440,
    {
        let s = &v[i];
        // ? assert(s.from + s.len <= 1440);
        let end = s.from + s.len;
        if end > t {
            t = end;
        }
    }
    t
}

// R3 · `assert(P(w));` at a witness w changes the CONTEXT: the term P(w) now exists, so an
// `exists|k| … P(k)` goal whose trigger is P(k) can match it. The verifier never invents a
// witness: until some term matches the trigger, the `exists` is unknown even when every fact
// about w is (the probe).
proof fn r3_witness(v: Seq<Span>, i: int, p: nat)
    requires
        0 <= i < v.len(),
        v[i].from <= p,
        p < v[i].from + v[i].len,
    ensures
        exists|k: int| 0 <= k < v.len() && on_duty(v, k, p),
{
    // ? assert(exists|k: int| 0 <= k < v.len() && on_duty(v, k, p));
    assert(on_duty(v, i, p));  // ◀ R3
}

// R4 · a flag kept as `found <==> exists|k| 0 <= k < i && P(k)` changes the GOAL LIST: it says
// what the flag means for the scanned prefix, and at i = v.len() it is the `exists` over all of
// v. Here P(k) is `v[k] == p`, whose trigger v[k] the read v[i] supplies, so no R3 step is needed.
fn r4_flag(v: &Vec<u64>, p: u64) -> (found: bool)
    ensures
        found <==> exists|k: int| 0 <= k < v.len() && v[k] == p,
{
    let mut found = false;
    for i in 0..v.len()
        invariant
            found <==> exists|k: int| 0 <= k < i && v[k] == p,  // ◀ R4
    {
        if v[i] == p {
            found = true;
        }
    }
    found
}

// R5 · a value computed BEFORE a loop (`let lo = h * 60;`) changes nothing inside the loop: there
// the verifier knows only the invariant, so even lo's definition is gone. Restate it. The
// function's `requires` are gone too (the probe: h < 1000 is not known, so neither is lo < 60_000).
fn r5_restate(h: u64, v: &Vec<u64>) -> (c: bool)
    requires
        h < 1000,
    ensures
        c ==> exists|k: int| 0 <= k < v.len() && v[k] == h * 60,
{
    let lo = h * 60;
    let mut c = false;
    for j in 0..v.len()
        invariant
            lo == h * 60,  // ◀ R5
            c ==> exists|k: int| 0 <= k < j && v[k] == h * 60,
    {
        // ? assert(lo < 60_000);
        if v[j] == lo {
            c = true;
        }
    }
    c
}

// R6 · a Vec built by push keeps `w.len() == i` (where the next push lands) and "every entry
// pushed so far is right", `forall|k| 0 <= k < i ==> w[k] == F(k)`. Both change the GOAL LIST.
fn r6_marks(v: &Vec<Span>) -> (w: Vec<bool>)
    ensures
        w.len() == v.len(),
        forall|k: int| 0 <= k < v.len() ==> w[k] == (v[k].from < 60),
{
    let mut w: Vec<bool> = Vec::new();
    for i in 0..v.len()
        invariant
            w.len() == i,  // ◀ R6
            forall|k: int| 0 <= k < i ==> w[k] == (v[k].from < 60),  // ◀ R6
    {
        w.push(v[i].from < 60);
    }
    w
}

// ==== Part W ==================================================================================

// W1 · R2 + R4 + R3: is some shift on duty at minute p? One flag over the shifts. The end of a
// shift is a sum, so the bound on the shifts is restated (R2); the flag means "some shift among
// the first i is on duty" (R4); and its `exists` is over on_duty, so setting the flag needs the
// witness (R3).
fn w1_staffed(v: &Vec<Span>, p: u16) -> (r: bool)
    requires
        forall|k: int| #![trigger v[k]] 0 <= k < v.len() ==> v[k].from + v[k].len <= 1440,
    ensures
        r <==> exists|k: int| 0 <= k < v.len() && on_duty(v@, k, p as nat),
{
    let mut r = false;
    for i in 0..v.len()
        invariant
            forall|k: int| #![trigger v[k]] 0 <= k < v.len() ==> v[k].from + v[k].len <= 1440,  // ◀ W1
            r <==> exists|k: int| 0 <= k < i && on_duty(v@, k, p as nat),  // ◀ W1
    {
        let s = &v[i];
        let end = s.from + s.len;
        if s.from <= p && p < end {
            assert(on_duty(v@, i as int, p as nat));  // ◀ W1
            r = true;
        }
    }
    r
}

// W2 · R1 + R6 + R5: for every hour h < n, is every event before hour h? A loop over the hours
// that pushes one bool each (R6, with the bound for h * 60 restated, R1), and inside it a loop
// over the events with a flag that starts true and is cleared by a late event. The inner loop
// needs lo's definition again (R5). Clearing the flag needs no witness step: the read v[j] is
// the trigger of all_before's `forall`.
fn w2_hours(v: &Vec<u64>, n: u64) -> (w: Vec<bool>)
    requires
        n <= 1000,
    ensures
        w.len() == n,
        forall|h: int| 0 <= h < n ==> w[h] == all_before(v@, h as nat),
{
    let mut w: Vec<bool> = Vec::new();
    for h in 0..n
        invariant
            n <= 1000,  // ◀ W2
            w.len() == h,
            forall|g: int| 0 <= g < h ==> w[g] == all_before(v@, g as nat),  // ◀ W2
    {
        let lo = h * 60;
        let mut ok = true;
        for j in 0..v.len()
            invariant
                lo == h * 60,  // ◀ W2
                ok <==> forall|k: int| 0 <= k < j ==> v[k] < h * 60,  // ◀ W2
        {
            if v[j] >= lo {
                ok = false;
            }
        }
        // ? assert(w.len() == h);
        w.push(ok);
    }
    w
}

} // verus!
