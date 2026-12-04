/* Guide for M185 (Canonical DER length).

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
  - From a terminal: `tools/check-file verus/medium/15_security_sandboxing_crypto_arithmetic/M185_der_length_canonical/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M185` runs every experiment and prints what it says.
  - To try a SKELETON checkpoint, edit problem.rs in place and restore it (tools/check-file runs
    only the problem, solution, guide and cheatsheet paths, not a scratch copy).
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (an escape code, not a length).
Assumed: Verus basics (fn, requires/ensures, if/else and early return, u8/usize, slices and s@,
Seq and subrange, spec fn, proof fn).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// q(c): a toy escape code for one byte value c < 256, in the style of C-string escapes. Every
// value stands for itself, except 0x00 and 0x5C (the backslash), which are written as two bytes:
// 0x5C, then c + 0x30. So q(0x41) == [0x41], q(0) == [0x5C, 0x30], q(0x5C) == [0x5C, 0x8C]. One
// value, one spelling: a raw 0x00 is invalid, and so is a backslash followed by any other byte.
pub open spec fn q(c: nat) -> Seq<u8> {
    if c == 0 || c == 0x5C {
        seq![0x5Cu8, (c + 0x30) as u8]
    } else {
        seq![c as u8]
    }
}

// q_at(s, p, c): the bytes of s from position p on start with q(c).
pub open spec fn q_at(s: Seq<u8>, p: int, c: nat) -> bool {
    p + q(c).len() <= s.len() && s.subrange(p, p + q(c).len()) == q(c)
}

// ==== Part R ==================================================================================

// R1 · a room test on an attacker-controlled position, `s.len() - p >= 4`, changes the GOAL LIST:
// exec `p + 4` adds an overflow goal that nothing can prove (p may be any usize), while
// `s.len() - p` adds only the underflow goal p <= s.len(). So test (or know) p <= s.len() first,
// then subtract. Spec code (the ensures) may write p + 4: it is an int there.
fn r1_room(s: &[u8], p: usize) -> (b: bool)
    ensures
        b <==> p + 4 <= s.len(),
{
    if p > s.len() { return false; }  // ◀ R1
    // ? let bad = p + 4 <= s.len();
    s.len() - p >= 4
}

// R2 · `A && B` in exec code changes the CONTEXT of B: B is evaluated, and its goals checked,
// knowing A. So the room test goes left of the read it protects; the other order fails on the
// index, even though the whole condition means the same thing.
fn r2_guarded(s: &[u8], p: usize) -> (b: bool)
    requires
        p < s.len(),
    ensures
        b <==> p + 1 < s.len() && s[p + 1] == 0,
{
    // ? let bad = s[p + 1] == 0 && s.len() - p >= 2;
    s.len() - p >= 2 && s[p + 1] == 0
}

// R3 · `ensures r matches Some((x, k)) ==> P(x, k)` on an `Option<(A, B)>` result changes the
// GOAL LIST: each `return Some((e1, e2))` must prove P(e1, e2), and a `None` proves nothing here.
// An equality between a subrange and a literal sequence (`== seq![x]`) is proved entry by entry,
// with no step, once every entry is known. A wrong length or a wrong entry fails, with
// `… =~= seq![x] ✘` in the tree.
fn r3_plain(s: &[u8], p: usize) -> (r: Option<(u8, usize)>)
    ensures
        r matches Some((x, k)) ==> p + k <= s.len() && s@.subrange(p as int, p + k) == seq![x],
{
    if p < s.len() {
        // ? return Some((s[p], 2));
        // ? return Some((0, 1));
        return Some((s[p], 1));
    }
    None
}

// R4 · refuting a sequence equality, `!(s.subrange(a, b) == t)`, changes the CONTEXT once an
// entry of t is mentioned: equal sequences have equal entries, but the verifier looks only at
// entries some line names. Naming t[0] (here q(7)[0]) makes it compare s[p] with it, and s[p] == 0
// differs from 7. Without the mention it never looks inside the equality.
proof fn r4_refute(s: Seq<u8>, p: int)
    requires
        0 <= p < s.len(),
        s[p] == 0,
    ensures
        !q_at(s, p, 7),
{
    // ? assert(!q_at(s, p, 7));
    assert(q(7)[0] == 7);  // ◀ R4
}

// R5 · `assert forall|c: nat| R(c) implies Q(c) by { … }` changes the CONTEXT: the block proves
// Q(c) for an arbitrary c with R(c) known, and afterwards `forall|c| R(c) ==> Q(c)` is known.
// It is how a "no value works" ensures is proved: here no c < 256 has q_at(s, p, c), because the
// first byte would have to be q(c)[0], which is never 0 (R4 inside the block). With ==> instead
// of implies, R(c) is not known in the block, and the body fails for c >= 256.
proof fn r5_none(s: Seq<u8>, p: int)
    requires
        0 <= p < s.len(),
        s[p] == 0,
    ensures
        forall|c: nat| c < 256 ==> !q_at(s, p, c),
{
    // ? assert forall|c: nat| c < 256 ==> !q_at(s, p, c) by { assert(q(c)[0] != 0); }
    assert forall|c: nat| c < 256 implies !q_at(s, p, c) by {
        assert(q(c)[0] != 0);  // ◀ R5
    }
    // ? assert(!q_at(s, p, 3));
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 + R3 + R4 + R5: parse one q-coded value at an attacker-controlled position p.
//   Some((c, k)) only when the k bytes at p are q(c); None only when no c < 256 is at p.
//   Plan: the accepted spellings return Some early; every rejection falls through to one None,
//   and the None ensures is proved once just before it. Its body names the first byte q(c)[0]
//   under the condition "if q(c) were at p": that one mention lets the verifier split q's cases
//   against the tests that failed on the way here.
fn w1_parse(s: &[u8], p: usize) -> (r: Option<(usize, usize)>)
    ensures
        r matches Some((c, k)) ==> c < 256,
        r matches Some((c, k)) ==> p + k <= s.len() && s@.subrange(p as int, p + k) == q(c as nat),
        r is None ==> forall|c: nat| c < 256 ==> !q_at(s@, p as int, c),
{
    if p < s.len() {
        let b0 = s[p];
        if b0 != 0 && b0 != 0x5C {
            return Some((b0 as usize, 1));
        }
        if b0 == 0x5C && s.len() - p >= 2
            && (s[p + 1] == 0x30 || s[p + 1] == 0x8C)  // ◀ W1
        {
            return Some((s[p + 1] as usize - 0x30, 2));
        }
    }
    assert forall|c: nat| c < 256 implies !q_at(s@, p as int, c) by {
        if q_at(s@, p as int, c) {
            assert(s@[p as int] == q(c)[0]);  // ◀ W1
        }
    }
    None
}

} // verus!
