/* Guide for M174 (Longest-prefix match).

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
  - From a terminal: `tools/check-file verus/medium/14_packet_processing_and_networking/M174_longest_prefix_match/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M174` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (servers with a load and an
up flag: no routes, no prefixes, no shifts).
Assumed: Verus basics (fn, requires/ensures, while loops with invariants, u32/usize, Vec and v@,
Option, spec fn, proof fn, structs).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// top_zero(x, w) = the top w bits of the 32-bit x are all zero, for 0 <= w <= 32: dropping the low
// 32 - w bits (dividing by 2^(32 - w)) leaves 0. For w == 0 there are no top bits, so it is true.
pub open spec fn top_zero(x: u32, w: u32) -> bool {
    w == 0 || x as nat / vstd::arithmetic::power2::pow2((32 - w) as nat) == 0
}

// A server with a current load (at most 100 jobs) and an up/down flag (used in Part W).
#[derive(Clone, Copy)]
pub struct Srv {
    pub load: u32,
    pub up: bool,
}

// up_at(s, j) = j is a server of s that is up.
pub open spec fn up_at(s: Seq<Srv>, j: int) -> bool {
    0 <= j < s.len() && s[j].up
}

// ==== Part R ==================================================================================

// R1 · `vstd::bits::lemma_u32_shr_is_div(x, k)` (requires k < 32) changes the CONTEXT: afterwards
// `x >> k == x as nat / pow2(k as nat)` is known. Exec `>>` has no arithmetic meaning for the
// solver by itself, and a spec written with `/ pow2(..)` is about division: the lemma is the
// bridge. Call it in a `proof { }` block, once per value you shift.
fn r1_high_part(x: u32, k: u32) -> (r: u32)
    requires
        k < 32,
    ensures
        r == x as nat / vstd::arithmetic::power2::pow2(k as nat),
{
    // ? assert(x >> k == x as nat / vstd::arithmetic::power2::pow2(k as nat));
    proof { vstd::bits::lemma_u32_shr_is_div(x, k); }  // ◀ R1
    x >> k
}

// R2 · an exec shift `x >> k` adds the GOAL `k < 32` (a u32 shifted by 32 or more is an error in
// Rust), and so does the lemma's `requires`. A width w in 0 ..= 32 with shift 32 - w therefore
// needs the case w == 0 handled before the shift: there the spec is true by its first disjunct.
fn r2_top_zero(x: u32, w: u32) -> (r: bool)
    requires
        w <= 32,
    ensures
        r == top_zero(x, w),
{
    // ? let bad = x >> (32 - w);
    if w == 0 { return true; }  // ◀ R2
    let k = 32 - w;
    proof { vstd::bits::lemma_u32_shr_is_div(x, k); }
    (x >> k) == 0
}

// R3 · an `Option<usize>` loop state changes the GOAL LIST: the invariant gets one clause per
// variant. `found matches Some(k) ==> P(k)` says what a found index satisfies (P may use k only
// under the `matches`), and `found is None ==> Q` says what "nothing found yet" means. Each clause
// is proved only for the variant the code holds at that point.
fn r3_last_zero(v: &Vec<u32>) -> (r: Option<usize>)
    ensures
        r matches Some(k) ==> k < v.len() && v[k as int] == 0,
        r is None ==> forall|j: int| 0 <= j < v.len() ==> v[j] != 0,
{
    let mut found: Option<usize> = None;
    let mut i: usize = 0;
    while i < v.len()
        invariant
            i <= v.len(),
            found matches Some(k) ==> k < i && v[k as int] == 0,  // ◀ R3
            found is None ==> forall|j: int| 0 <= j < i ==> v[j] != 0,  // ◀ R3
        decreases v.len() - i,
    {
        if v[i] == 0 {
            found = Some(i);
        }
        i = i + 1;
    }
    // ? assert(found->0 < v.len());
    found
}

// R4 · an argmax with ties to the SMALLEST index changes the GOAL LIST by one invariant clause:
// every earlier entry equal to the best is at or after it, `forall|j| j < i && v[j] == v[b] ==>
// b <= j`. It is kept only if the update fires on a strictly larger value (`>`): a tie must not
// move b to the later index.
fn r4_argmax(v: &Vec<u32>) -> (b: usize)
    requires
        v.len() > 0,
    ensures
        b < v.len(),
        forall|j: int| 0 <= j < v.len() ==> v[j] <= v[b as int],
        forall|j: int| 0 <= j < v.len() && v[j] == v[b as int] ==> b <= j,
{
    let mut b: usize = 0;
    let mut i: usize = 1;
    while i < v.len()
        invariant
            0 < i <= v.len(),
            b < i,
            forall|j: int| 0 <= j < i ==> v[j] <= v[b as int],
            forall|j: int| 0 <= j < i && v[j] == v[b as int] ==> b <= j,  // ◀ R4
        decreases v.len() - i,
    {
        if v[i] > v[b] {
            b = i;
        }
        // ? if v[i] == v[b] { b = i; }
        i = i + 1;
    }
    b
}

// ==== Part W ==================================================================================

// W1 · R3 + R4 + loop isolation: among the servers that are up, the one with the most free slots
// (100 - load), ties to the smallest index; None when no server is up.
//   invariants: the load bound restated from `requires` (the exec `100 - load` needs it); one
//   clause per variant (R3); the best so far is up and before i; no up server before i has more
//   free slots; an up server before i with as many free slots is not before it (R4).
fn w1_most_free(srv: &Vec<Srv>) -> (r: Option<usize>)
    requires
        forall|j: int| 0 <= j < srv.len() ==> srv[j].load <= 100,
    ensures
        r matches Some(b) ==> up_at(srv@, b as int),
        r matches Some(b) ==> forall|j: int| up_at(srv@, j) ==> 100 - srv[j].load <= 100 - srv[b as int].load,
        r matches Some(b) ==> forall|j: int|
            up_at(srv@, j) && srv[j].load == srv[b as int].load ==> b <= j,
        r is None ==> forall|j: int| !up_at(srv@, j),
{
    let mut best: Option<usize> = None;
    let mut i: usize = 0;
    while i < srv.len()
        invariant
            forall|j: int| 0 <= j < srv.len() ==> srv[j].load <= 100,  // ◀ W1
            best matches Some(b) ==> b < i && up_at(srv@, b as int),  // ◀ W1
            best matches Some(b) ==> forall|j: int| j < i && up_at(srv@, j) ==> 100 - srv[j].load <= 100 - srv[b as int].load,  // ◀ W1
            best matches Some(b) ==> forall|j: int| j < i && up_at(srv@, j) && srv[j].load == srv[b as int].load ==> b <= j,  // ◀ W1
            best is None ==> forall|j: int| j < i ==> !up_at(srv@, j),  // ◀ W1
        decreases srv.len() - i,
    {
        let s = srv[i];
        if s.up {
            let free = 100 - s.load;
            match best {
                None => { best = Some(i); },
                Some(b) => {
                    if free > 100 - srv[b].load {
                        best = Some(i);
                    }
                },
            }
        }
        i = i + 1;
    }
    best
}

} // verus!
