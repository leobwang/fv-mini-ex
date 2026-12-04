/* Guide for M251 (strncpy_from_user).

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
  - From a terminal: `tools/check-file verus/medium/21_kernel_services/M251_strncpy_from_user/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus M251` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a shelf of item slots stands in
for user memory, a divider card for the NUL, a broken slot for a fault; u32 where the exercise
uses u64).
Assumed: Verus basics (fn, requires/ensures, for loops with invariants, u32/u64, Vec and v@, push,
spec fn, Option, Result), M250's getter match, early return in a loop and restated bound.
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A shelf of SHELF_LEN slots, stored as t: Seq<Option<u32>>. shelf(t, a) is Some(c) when slot a
// holds an item with code c, and None when the slot is broken or a is off the shelf (a >= SHELF_LEN
// or past the end of t). Code 0 is a divider card: it ends a group of items.
pub const SHELF_LEN: u32 = 4096;

pub open spec fn shelf(t: Seq<Option<u32>>, a: int) -> Option<u32> {
    if 0 <= a < SHELF_LEN && a < t.len() { t[a] } else { None }
}

// read_shelf is the exec getter. A caller knows only its ensures: the result is shelf(t@, a).
fn read_shelf(t: &Vec<Option<u32>>, a: u32) -> (r: Option<u32>)
    ensures
        r == shelf(t@, a as int),
{
    if a < SHELF_LEN && (a as usize) < t.len() {
        t[a as usize]
    } else {
        None
    }
}

// ==== Part R ==================================================================================

// R1 · a literal pattern arm `Some(0) => …` placed before `Some(c) => …` changes the CONTEXT of
// the later arm: each arm knows that every earlier arm did not match, so in `Some(c)` the
// verifier knows c != 0. Without the literal arm, `Some(c)` also takes 0.
fn r1_code_or_one(t: &Vec<Option<u32>>, a: u32) -> (x: u32)
    ensures
        x != 0,
        shelf(t@, a as int) is Some && shelf(t@, a as int) != Some(0u32) ==> shelf(t@, a as int) == Some(x),
{
    match read_shelf(t, a) {
        Some(0) => 1,  // ◀ R1
        Some(c) => {
            // ? assert(c != 0);
            c
        },
        None => 1,
    }
}

// R2 · a bound that comes from the reads that succeeded changes the CONTEXT inside a loop. There
// is no requires on lo, so at i == 0 nothing bounds lo + i except the u32 range. But a read that
// returned Some was at an address below SHELF_LEN, so after it lo + i + 1 <= SHELF_LEN. The
// invariant `i == 0 || lo + i <= SHELF_LEN` holds at the start and keeps `lo + i` from
// overflowing: at i == 0 the sum is lo itself.
fn r2_run(t: &Vec<Option<u32>>, lo: u32, n: u32) -> (c: u32)
    ensures
        c <= n,
{
    for i in 0..n
        invariant
            i == 0 || lo + i <= SHELF_LEN,  // ◀ R2
            // ? lo + i <= SHELF_LEN,
    {
        match read_shelf(t, lo + i) {
            Some(_) => {},
            None => return i,
        }
    }
    n
}

// R3 · `#[trigger] e` inside a forall invariant changes the CONTEXT: the invariant is used only at
// terms that match its trigger. With `shelf(t@, lo + k) == Some(w[k])` Verus picks w[k] by itself
// (it avoids terms with `+` inside), so a goal that mentions shelf(t@, lo + j) and not w[j] cannot
// use the invariant. Marking the shelf term makes the goal's own term fire it.
fn r3_codes(t: &Vec<Option<u32>>, lo: u32, n: u32) -> (w: Vec<u32>)
    requires
        lo + n <= SHELF_LEN,
    ensures
        w.len() <= n,
        forall|j: int| 0 <= j < w.len() ==> #[trigger] shelf(t@, lo + j) is Some,
{
    let mut w: Vec<u32> = Vec::new();
    for i in 0..n
        invariant
            lo + n <= SHELF_LEN,
            w.len() == i,
            forall|k: int| 0 <= k < i ==>
                #[trigger]  // ◀ R3
                shelf(t@, lo + k) == Some(w[k]),
    {
        match read_shelf(t, lo + i) {
            Some(c) => w.push(c),
            None => return w,
        }
    }
    w
}

// R4 · a goal `exists|k| P(k)` changes the GOAL: the verifier does not search for a witness. It
// proves the goal when a term matching the trigger at some w with P(w) is already known. Inside
// the loop the getter's result mentions shelf(t@, lo + i), so `return true` finds k = i by itself.
// Before the loop no such term exists: assert P at the witness, written in the trigger's own shape
// (`lo + 0`; `lo as int` is a different term and does not fire it).
fn r4_has_broken(t: &Vec<Option<u32>>, lo: u32, n: u32) -> (b: bool)
    ensures
        b ==> exists|k: int| 0 <= k < n && #[trigger] shelf(t@, lo + k) is None,
{
    if n > 0 && lo >= SHELF_LEN {
        assert(shelf(t@, lo + 0) is None);  // ◀ R4
        return true;
    }
    for i in 0..n
        invariant
            i == 0 || lo + i <= SHELF_LEN,
    {
        if read_shelf(t, lo + i).is_none() {
            // ? assert(exists|k: int| 0 <= k < n && #[trigger] shelf(t@, lo + k) is None);
            return true;
        }
    }
    false
}

// ==== Part W ==================================================================================

// W1 · R1 + R2: the size c of the first group on the shelf from slot lo, looking at most n slots:
//   the scan stops at a divider (R1's literal arm) or at a broken slot, and the group's last slot
//   is not a divider. Carry R2's bound for `lo + i`, and the one-slot invariant "the slot just read
//   is not a divider" (no forall, so no trigger).
fn w1_group_size(t: &Vec<Option<u32>>, lo: u32, n: u32) -> (c: u32)
    ensures
        c <= n,
        c > 0 ==> shelf(t@, lo + c - 1) != Some(0u32),
        c < n ==> shelf(t@, lo + c) is None || shelf(t@, lo + c) == Some(0u32),
{
    for i in 0..n
        invariant
            i == 0 || lo + i <= SHELF_LEN,  // ◀ W1
            i > 0 ==> shelf(t@, lo + i - 1) != Some(0u32),  // ◀ W1
    {
        match read_shelf(t, lo + i) {
            Some(0) => return i,  // ◀ W1
            Some(_) => {},
            None => return i,
        }
    }
    n
}

} // verus!
