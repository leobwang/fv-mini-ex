/* Guide for M250 (copy_from_user with faults).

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
  - From a terminal: `tools/check-file verus/medium/21_kernel_services/M250_copy_from_user_partial/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus M250` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no user memory, no byte copy).
Assumed: Verus basics (fn, requires/ensures, for loops with invariants, u64, Vec and v@, push,
spec fn, Option).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A table t of u32 slots, some of them empty. slot(t, a) is Some(x) when slot a holds x, and None
// when it is empty or a is outside the table. A range [lo, lo + len) is valid when
// lo + len <= LIMIT.
pub const LIMIT: u64 = 1_000_000;

pub open spec fn slot(t: Seq<Option<u32>>, a: int) -> Option<u32> {
    if 0 <= a < t.len() { t[a] } else { None }
}

// read_slot is the exec getter. A caller knows only its ensures: the result is slot(t@, a).
fn read_slot(t: &Vec<Option<u32>>, a: u64) -> (r: Option<u32>)
    ensures
        r == slot(t@, a as int),
{
    if a < t.len() as u64 {
        t[a as usize]
    } else {
        None
    }
}

// ==== Part R ==================================================================================

// R1 · an overflow-safe range check changes the GOAL LIST: exec `lo + len` adds an overflow goal
// that nothing proves for arbitrary u64s. Compare without adding: first len with LIMIT, then lo
// with LIMIT - len. The early return makes `len <= LIMIT` known on the next line, so the
// subtraction cannot underflow.
fn r1_fits(lo: u64, len: u64) -> (ok: bool)
    ensures
        ok <==> lo + len <= LIMIT,
{
    // ? let bad: bool = lo + len <= LIMIT;
    if len > LIMIT { return false; }  // ◀ R1
    lo <= LIMIT - len
}

// R2 · `match read_slot(t, a) { Some(v) => …, None => … }` changes the CONTEXT. After the call the
// verifier knows the getter's ensures, `r == slot(t@, a)`, and each arm adds its pattern: in
// `Some(v)` it knows slot(t@, a) == Some(v), in `None` it knows slot(t@, a) is None. In the None
// arm `.unwrap()` of the slot is an arbitrary value: nothing is known about it.
fn r2_read_or_zero(t: &Vec<Option<u32>>, a: u64) -> (x: u32)
    ensures
        slot(t@, a as int) is None ==> x == 0,
        slot(t@, a as int) is Some ==> slot(t@, a as int) == Some(x),
{
    match read_slot(t, a) {
        Some(v) => {
            // ? assert(slot(t@, a as int) == Some(v));
            v
        },
        None => {
            // ? assert(slot(t@, a as int) is None);
            // ? assert(slot(t@, a as int).unwrap() == 0);
            0
        },
    }
}

// R3 · a restated range bound changes the CONTEXT inside a loop. The function's `requires` (or a
// check made before the loop) is not known in the body (loop isolation), so `lo + i` could
// overflow. Restating lo + len <= LIMIT in the invariant gives lo + i < lo + len <= LIMIT.
fn r3_count_present(t: &Vec<Option<u32>>, lo: u64, len: u64) -> (c: u64)
    requires
        lo + len <= LIMIT,
    ensures
        c <= len,
{
    let mut c: u64 = 0;
    for i in 0..len
        invariant
            lo + len <= LIMIT,  // ◀ R3
            c <= i,
    {
        if read_slot(t, lo + i).is_some() {
            c = c + 1;
        }
    }
    c
}

// R4 · `return e;` inside a for loop changes the GOAL LIST: on that path the loop ends, and the
// function's ensures is a goal right there, proved from the invariant (what holds for 0..i) and
// the branch condition (what holds at i). The invariant "nothing found so far" carries the part
// below i to both returns.
fn r4_find_zero(v: &Vec<u32>) -> (r: usize)
    ensures
        r <= v.len(),
        forall|k: int| 0 <= k < r ==> v[k] != 0,
        r < v.len() ==> v[r as int] == 0,
{
    for i in 0..v.len()
        invariant
            forall|k: int| 0 <= k < i ==> v[k] != 0,  // ◀ R4
    {
        if v[i] == 0 {
            // ? assert(v[i as int] == 0);
            return i;
        }
    }
    v.len()
}

// R5 · the invariant `forall|k: int| 0 <= k < i ==> slot(t@, k) == Some(w[k])`, with w.len() == i,
// changes the GOAL LIST: "every value pushed so far is the one in the table". It is written with
// `== Some(w[k])`, not `w[k] == slot(t@, k).unwrap()`: the second form says nothing when the slot
// is empty (R2), so it would not rule out pushing garbage. In the Some(x) arm the getter gave
// slot(t@, i) == Some(x), and push(x) keeps the invariant at i + 1.
fn r5_values(t: &Vec<Option<u32>>, len: u64) -> (w: Vec<u32>)
    requires
        forall|k: int| 0 <= k < len ==> slot(t@, k) is Some,
    ensures
        w.len() == len,
        forall|k: int| 0 <= k < len ==> slot(t@, k) == Some(w[k]),
{
    let mut w: Vec<u32> = Vec::new();
    for i in 0..len
        invariant
            forall|k: int| 0 <= k < len ==> slot(t@, k) is Some,
            w.len() == i,
            forall|k: int| 0 <= k < i ==> slot(t@, k) == Some(w[k]),  // ◀ R5
    {
        match read_slot(t, i) {
            Some(x) => w.push(x),
            None => {},
        }
    }
    w
}

// R6 · a tuple result `-> (r: (A, B))` changes the GOAL LIST: each ensures about r.0 and r.1 is a
// goal at every return, and the body returns a pair expression `(a, b)`. `r` exists only in the
// ensures. Swapping the components is a postcondition failure.
fn r6_page_split(x: u64) -> (r: (u64, u64))
    ensures
        r.0 * 4096 + r.1 == x,
        r.1 < 4096,
{
    // ? return (x % 4096, x / 4096);
    (x / 4096, x % 4096)
}

// ==== Part W ==================================================================================

// W1 · R1 + R3 + R4: is every slot of [lo, lo + len) filled? Reject a bad range first (R1),
//   restate the range bound in the invariant (R3) so `lo + i` is safe, and return false at the
//   first empty slot (R4). The invariant here is stated over absolute addresses a in [lo, lo + i).
fn w1_all_present(t: &Vec<Option<u32>>, lo: u64, len: u64) -> (ok: bool)
    ensures
        ok <==> lo + len <= LIMIT && forall|a: int| lo <= a < lo + len ==> slot(t@, a) is Some,
{
    if len > LIMIT || lo > LIMIT - len { return false; }  // ◀ W1
    for i in 0..len
        invariant
            lo + len <= LIMIT,  // ◀ W1
            forall|a: int| lo <= a < lo + i ==> slot(t@, a) is Some,  // ◀ W1
    {
        if read_slot(t, lo + i).is_none() {
            // ? assert(slot(t@, lo + i) is None);
            return false;
        }
    }
    true
}

} // verus!
