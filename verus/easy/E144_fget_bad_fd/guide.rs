/* Guide for E144 (fget rejects bad descriptors).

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
  - From a terminal: `tools/check-file verus/easy/E144_fget_bad_fd/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus E144` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a process table indexed by pid,
with two error codes instead of one).
Assumed: Verus basics (fn, requires/ensures, let, if, early return, i32/u32/usize, Vec and v@,
Option).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// PidErr: the guide's own error enum (not the exercise's), two POSIX error codes for a lookup
// by process id. A comment gives each code's number.
pub enum PidErr {
    ESRCH,   // 3: no such process
    EINVAL,  // 22: invalid argument
}

// ==== Part R ==================================================================================

// R1 · a signed-to-unsigned cast `x as usize` changes the CONTEXT only where x is known to fit:
// with x >= 0 known, `x as usize == x`. For a negative x the verifier does not know the value at
// all (compiled Rust wraps -1 to usize::MAX, but Verus does not model that), so a test of the
// sign must come BEFORE the cast. After `if x < 0 { return …; }` the code knows x >= 0.
fn r1_in_range(x: i32, n: usize) -> (b: bool)
    ensures
        b <==> 0 <= x < n,
{
    // ? assert((-1i32) as usize == usize::MAX);
    // ? return (x as usize) < n;
    if x < 0 {
        return false;  // ◀ R1
    }
    // ? assert(x as usize == x);
    (x as usize) < n
}

// R2 · a `Result<T, E>` result with `ensures match r { Ok(v) => A, Err(e) => B }` changes the
// GOAL LIST: each return proves only the arm of the value it returns. An Ok(v) return proves A
// for that v; an Err(e) return proves B, and B says both WHICH error and WHEN (here: the pid is
// out of range), so a body that always returns the error fails.
fn r2_check_pid(pid: u32) -> (r: Result<u32, PidErr>)
    ensures
        match r {
            Ok(p) => p == pid && 1 <= pid < 32768,
            Err(e) => e == PidErr::EINVAL && !(1 <= pid < 32768),
        },
{
    // ? return Err(PidErr::ESRCH);
    let mut r: Result<u32, PidErr> = Err(PidErr::EINVAL);
    if 1 <= pid && pid < 32768 {
        r = Ok(pid);  // ◀ R2
    }
    r
}

// R3 · reading `v[i]` changes the GOAL, then the CONTEXT: it adds the goal i < v.len(), and a
// `match v[i] { Some(x) => …, None => … }` knows in each arm which variant the slot holds, with
// v[i] == Some(x) in the first. A length test before the read, with an early return, supplies
// the goal.
fn r3_slot_or_zero(v: &Vec<Option<u64>>, i: usize) -> (r: u64)
    ensures
        r == if i < v.len() && v[i as int] is Some { v[i as int]->Some_0 } else { 0 },
{
    if i >= v.len() {
        return 0;  // ◀ R3
    }
    match v[i] {
        Some(x) => {
            // ? assert(v[i as int] == Some(x));
            x
        },
        None => {
            // ? assert(v[i as int] is None);
            0
        },
    }
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 + R3: look up the parent of process pid in a table indexed by pid (Some(parent)
// for a live process, None for a free slot). Two errors, in a fixed order: EINVAL for a
// negative pid, then ESRCH for a pid past the table or a free slot. The sign test comes before
// the cast (R1), the length test before the read (R3), and each Err states when it happens (R2).
fn w1_parent(procs: &Vec<Option<u32>>, pid: i32) -> (r: Result<u32, PidErr>)
    ensures
        match r {
            Ok(pp) => 0 <= pid < procs.len() && procs[pid as int] == Some(pp),
            Err(e) => if pid < 0 { e == PidErr::EINVAL } else { e == PidErr::ESRCH
                && !(pid < procs.len() && procs[pid as int] is Some) },
        },
{
    if pid < 0 {
        return Err(PidErr::EINVAL);  // ◀ W1
    }
    let i = pid as usize;
    if i >= procs.len() {
        return Err(PidErr::ESRCH);  // ◀ W1
    }
    match procs[i] {
        Some(pp) => Ok(pp),
        None => Err(PidErr::ESRCH),
    }
}

} // verus!
