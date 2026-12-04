/* Guide for E122 (Bounds-checked big-endian read).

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
  - From a terminal: `tools/check-file verus/easy/E122_bounds_checked_read_u16/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus E122` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects (the last byte of
a buffer, a 4-byte field such as an IPv4 address, a 12-bit VLAN ID), never a 16-bit field.
Assumed: Verus basics (fn, requires/ensures, let, if, u8/u16/usize, bool, spec fn).
*/
use vstd::prelude::*;

verus! {

// ==== Part R ==================================================================================

// R1 · `s[i]` on a slice `s: &[u8]` adds a GOAL: i < s.len(). Without it Verus reports "precondition
// not met: index in bounds for this access". Afterwards the byte read is s@[i]: `s@` is the slice's
// view, a Seq<u8>, and specs talk about s@, never about s itself.
fn r1_index(s: &[u8], i: usize) -> (x: u8)
    requires
        i < s.len(),  // ◀ R1
    ensures
        x == s@[i as int],
{
    // ? let y = s[i + 1];
    s[i]
}

// R2 · a result `-> (r: Option<u8>)` specified by `r is Some <==> P` and `r is Some ==> r->Some_0 == e`
// adds GOALS at every return: a `None` return must prove !P, and a `Some(x)` return must prove P
// and x == e. `r->Some_0` reads the payload. On a None its value is unknown, which is why the
// payload clause sits under `r is Some ==>`.
fn r2_last(s: &[u8]) -> (r: Option<u8>)
    ensures
        r is Some <==> s.len() >= 1,
        r is Some ==> r->Some_0 == s@[s.len() - 1],
{
    if s.len() >= 1 {
        // ? return None;
        // ? return Some(s[0]);
        Some(s[s.len() - 1])
    } else {
        None
    }
}

// R3 · a bounds test on an offset the sender chose. `off + 4 <= s.len()` computed in exec code adds
// an OVERFLOW goal: off + 4 may pass usize::MAX (in C it wraps to a small number and the test
// passes, the classic out-of-bounds read). Moving the 4 across, `off <= s.len() - 4`, means the
// same over the integers, and its subtraction is safe once `s.len() >= 4` is tested first, on the
// left of `&&`: the right side is evaluated, and checked, only when the left one holds.
fn r3_fits4(s: &[u8], off: usize) -> (r: bool)
    ensures
        r <==> off + 4 <= s.len(),
{
    // ? return off + 4 <= s.len();
    s.len() >= 4 &&  // ◀ R3
    off <= s.len() - 4
}

// R4 · exec `hi * 256 + lo` adds an OVERFLOW goal, met only with a bound on each part. An 802.1Q VLAN
// ID is 12 bits: the low 4 bits of the tag's first byte (hi < 16, already masked here) times 256,
// plus the second byte. A widened byte `lo as u16` keeps the byte's range, so lo <= 255 is known
// with no step; hi's bound has to come from the `requires`. In u8 itself the arithmetic
// overflows: compute in the wider type.
fn r4_vlan_id(hi: u16, lo: u8) -> (r: u16)
    requires
        hi < 16,  // ◀ R4
    ensures
        r == hi * 256 + lo,
        r < 4096,
{
    // ? assert((lo as u16) <= 255);
    // ? let bad: u8 = lo * 2;
    hi * 256 + lo as u16
}

} // verus!
