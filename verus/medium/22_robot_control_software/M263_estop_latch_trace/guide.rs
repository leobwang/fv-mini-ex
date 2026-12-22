/* Guide for M263 (Emergency-stop latch over an input trace).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment. Verus checks saved files: keep the
  "Watch Verus" task running (or press Cmd+Shift+B) and errors show in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/) and save:
    the error that the step fixes appears. cheatsheet.md lists, for every step, the error you
    should see.
  - A line starting `// ? ` is a probe: uncomment it and save. A probe `assert(F);` asks "do you know
    F here?" (it verifies: yes; it fails: not yet).
  - When a postcondition, assertion or overflow check fails, the ✔/✘ tree under the error
    (--expand-errors) shows which part the verifier could not prove.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file verus/medium/22_robot_control_software/M263_estop_latch_trace/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus M263` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on an object that is not the exercise's (wet soil in a weather log).
Assumed: Verus basics (fn, requires/ensures, for loops with invariants, Vec and v@, structs with
bool fields, spec fn, int arithmetic in spec code).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A weather log: s[k] says whether it rained on day k and whether the sun came out (both, one or
// neither can happen on the same day).
#[derive(Clone, Copy)]
struct Day { rain: bool, sun: bool }

// It rained on some day up to and including day j.
spec fn rained(s: Seq<Day>, j: int) -> bool {
    exists|i: int| 0 <= i <= j && #[trigger] s[i].rain
}

// Days k - 1 and k were both rainy.
spec fn storm(s: Seq<Day>, k: int) -> bool {
    k >= 1 && s[k - 1].rain && s[k].rain
}

// The soil is wet on day j: it rained on some day i <= j, and the sun has not come out since.
spec fn wet(s: Seq<Day>, j: int) -> bool {
    exists|i: int| 0 <= i <= j && #[trigger] s[i].rain && forall|k: int| i < k <= j ==> !#[trigger] s[k].sun
}

// ==== Part R ==================================================================================

// R1 · a goal `exists|i| P(i)` needs a witness in the CONTEXT: the verifier does not search, it
// tries the terms that already appear and match the trigger (here s[..].rain). Naming s[j - 1]
// does two jobs: it uses the `forall` at j - 1, and it offers j - 1 as the witness.
proof fn r1_witness(s: Seq<Day>, j: int)
    requires
        3 <= j,
        forall|m: int| j - 3 <= m < j ==> #[trigger] s[m].rain,
    ensures
        rained(s, j),
{
    assert(s[j - 1].rain);  // ◀ R1
}

// R2 · naming a predicate at the index you are at changes the CONTEXT. A quantifier with trigger
// `storm(s, k)` is used only at terms `storm(.., ..)` that appear. The code reads the two days, but
// that mentions no `storm`; the assert does, and it ties the computed bool to the predicate.
fn r2_name(s: &Vec<Day>, j: usize) -> (b: bool)
    requires
        1 <= j < s.len(),
        forall|k: int| 0 <= k < j ==> !#[trigger] storm(s@, k),
    ensures
        b <==> exists|k: int| 0 <= k <= j && #[trigger] storm(s@, k),
{
    let b = s[j - 1].rain && s[j].rain;
    // ? assert(b <==> s[j - 1].rain && s[j as int].rain);
    assert(b <==> storm(s@, j as int));  // ◀ R2
    b
}

// R3 · a flag with the invariant `b <==> P(s@, j - 1)` changes the GOAL LIST: before the loop (no
// day seen, j - 1 == -1) P must be false, and one pass must take P at j - 1 to P at j, in both
// directions. After the loop it is P at the last day.
fn r3_flag(s: &Vec<Day>) -> (b: bool)
    ensures
        b <==> rained(s@, s.len() - 1),
{
    let mut b = false;
    // ? assert(!rained(s@, -1));
    for j in 0..s.len()
        invariant
            b <==> rained(s@, j - 1),  // ◀ R3
    {
        if s[j].rain {
            b = true;
        }
        // ? assert(b <==> rained(s@, j as int));
    }
    b
}

// R4 · a counter of "how many in a row, up to now" changes the GOAL LIST: the invariant must say
// what the counter means for the LAST c days, and bound it for the next `+ 1`. It is reset to 0
// when the row is broken.
fn r4_row(s: &Vec<Day>) -> (c: usize)
    ensures
        c <= s.len(),
        forall|m: int| s.len() - c <= m < s.len() ==> #[trigger] s[m].rain,
{
    let mut c: usize = 0;
    for j in 0..s.len()
        invariant
            c <= j,  // ◀ R4
            forall|m: int| j - c <= m < j ==> #[trigger] s[m].rain,  // ◀ R4
    {
        if s[j].rain {
            c = c + 1;
        } else {
            c = 0;
        }
        // ? assert(c >= 2 ==> s[j - 1].rain && s[j as int].rain);
        // ? assert(j >= 1 && s[j - 1].rain && s[j as int].rain ==> c >= 2);
    }
    c
}

// R5 · an exact output, `out[k] == if C(k) { a } else { b }` for every k, changes the GOAL LIST: the
// invariant says it for the entries pushed so far, and the length says which entry the next push is.
fn r5_exact(s: &Vec<Day>) -> (out: Vec<i32>)
    ensures
        out.len() == s.len(),
        forall|k: int| 0 <= k < s.len() ==> #[trigger] out[k] == if s[k].sun { 25i32 } else { 10i32 },
{
    let mut out: Vec<i32> = Vec::new();
    for j in 0..s.len()
        invariant
            out.len() == j,  // ◀ R5
            forall|k: int| 0 <= k < j ==> #[trigger] out[k] == if s[k].sun { 25i32 } else { 10i32 },  // ◀ R5
    {
        out.push(if s[j].sun { 25 } else { 10 });
    }
    out
}

// ==== Part W ==================================================================================

// W1 · R1 + R3 + R5: is the soil wet, for every day of the log. The spec looks back for a rainy day
// with no sun since; the code keeps one flag. Rain sets it; sun clears it, but only on a day
// without rain. The flag is updated first and pushed afterwards, so out[j] talks about day j itself.
fn w1_wet(s: &Vec<Day>) -> (out: Vec<bool>)
    ensures
        out.len() == s.len(),
        forall|k: int| 0 <= k < s.len() ==> #[trigger] out[k] == wet(s@, k),
{
    let mut out: Vec<bool> = Vec::new();
    let mut w = false;
    for j in 0..s.len()
        invariant
            out.len() == j,
            forall|k: int| 0 <= k < j ==> #[trigger] out[k] == wet(s@, k),  // ◀ W1
            w <==> wet(s@, j - 1),  // ◀ W1
    {
        if s[j].rain {
            w = true;
        } else if s[j].sun {
            w = false;
        }
        // ? assert(w == wet(s@, j as int));
        out.push(w);
    }
    out
}

} // verus!
