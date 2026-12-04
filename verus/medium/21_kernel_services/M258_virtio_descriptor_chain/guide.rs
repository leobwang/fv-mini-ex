/* Guide for M258 (virtio descriptor chain validation).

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
  - From a terminal: `tools/check-file verus/medium/21_kernel_services/M258_virtio_descriptor_chain/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus M258` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (guests passing a parcel stand
for the descriptor chain, coat pegs for guest memory, the VIP bit for the WRITE flag).
Assumed: Verus basics (fn, requires/ensures, for loops with invariants, loop isolation, u32,
Vec and v@, spec fn, proof fn, Option, exists).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A party of SEATS guests passes a parcel. Guest x hands it to guest t[x].to. pos(t, s, i) is
// the guest holding the parcel after i passes, starting from guest s, and holder(t, s, i) is that
// guest's record. Bit 2 of a guest's tag (VIP = 4) marks a VIP. A guest's coat takes the pegs
// [peg, peg + width), which must lie below PEGS.
pub const SEATS: u32 = 6;

pub const VIP: u32 = 4;

pub const PEGS: u32 = 1_000_000;

pub struct Guest {
    pub peg: u32,
    pub width: u16,
    pub tag: u32,
    pub to: u32,
}

pub open spec fn pos(t: Seq<Guest>, s: u32, i: nat) -> u32
    decreases i,
{
    if i == 0 { s } else { t[pos(t, s, (i - 1) as nat) as int].to }
}

pub open spec fn holder(t: Seq<Guest>, s: u32, i: nat) -> Guest {
    t[pos(t, s, i) as int]
}

pub open spec fn is_vip(g: Guest) -> bool {
    g.tag & VIP != 0
}

pub open spec fn coat_fits(g: Guest) -> bool {
    g.peg + g.width <= PEGS
}

// the coats of the first k holders all fit
pub open spec fn all_fit(t: Seq<Guest>, s: u32, k: nat) -> bool {
    forall|j: nat| j < k ==> coat_fits(#[trigger] holder(t, s, j))
}

// ==== Part R ==================================================================================

// R1 · the invariant `cur == pos(t@, s, i as nat)` changes the GOAL LIST: it ties the exec index
// cur to the recursive spec fn. After `cur = t[cur].to`, the invariant at i + 1 mentions
// pos(t@, s, i + 1), which the verifier unfolds one level by itself: t[pos(t@, s, i)].to.
fn r1_follow(t: &Vec<Guest>, s: u32, n: u32) -> (cur: u32)
    requires
        s < SEATS,
        t.len() == SEATS,
        forall|x: int| 0 <= x < SEATS ==> t[x].to < SEATS,
    ensures
        cur == pos(t@, s, n as nat),
{
    let mut cur = s;
    for i in 0..n
        invariant
            t.len() == SEATS,
            forall|x: int| 0 <= x < SEATS ==> t[x].to < SEATS,
            cur < SEATS,
            cur == pos(t@, s, i as nat),  // ◀ R1
    {
        // ? assert(pos(t@, s, (i + 1) as nat) == t[cur as int].to);
        cur = t[cur as usize].to;
    }
    cur
}

// R2 · a flag test written in exec code exactly as the spec fn writes it, `g.tag & VIP != 0`,
// changes the GOAL: the verifier treats `&` as an unknown function, so the exec result is the spec
// term itself and the ensures holds. Any other form of the same test (`== VIP`, `/ 4 % 2`) is a
// different term, and the ordinary solver cannot show the two agree.
fn r2_vip(g: &Guest) -> (b: bool)
    ensures
        b == is_vip(*g),
{
    // ? assert((g.tag & VIP != 0) == (g.tag / 4 % 2 == 1));
    // ? return g.tag & VIP == VIP;
    g.tag & VIP != 0
}

// R3 · an overflow-safe range test changes the GOAL LIST: exec `g.peg + g.width as u32` adds an
// overflow goal that nothing proves for an arbitrary peg. Test g.peg > PEGS first: after that
// return, g.peg <= PEGS is known, and PEGS + 65535 fits in u32.
fn r3_coat(g: &Guest) -> (ok: bool)
    ensures
        ok == coat_fits(*g),
{
    // ? let bad: bool = g.peg + g.width as u32 <= PEGS;
    if g.peg > PEGS { return false; }  // ◀ R3
    g.peg + g.width as u32 <= PEGS
}

// R4 · `assert(*g == holder(t@, s, i as nat));` changes the CONTEXT: it puts the term holder(.., i)
// into the proof. The exec read `t[cur]` mentions only t@[cur], and a forall whose trigger is
// holder(t, s, j) (here inside all_fit) fires only at holders that some line mentions. So the
// goal "no k > i has all coats fitting" has no instance at i until the assert names it.
fn r4_name(t: &Vec<Guest>, s: u32, cur: u32, i: u32) -> (ok: bool)
    requires
        cur < t.len(),
        cur == pos(t@, s, i as nat),
    ensures
        !ok ==> forall|k: nat| k > i ==> !all_fit(t@, s, k),
{
    let g = &t[cur as usize];
    assert(*g == holder(t@, s, i as nat));  // ◀ R4
    if g.peg > PEGS || g.peg + g.width as u32 > PEGS {
        return false;
    }
    true
}

// R5 · a flag with an exists invariant, `seen <==> exists|j: int| 0 <= j < i && is_vip(v[j])`,
// changes the GOAL LIST: the flag records whether some entry so far passed the test. Both
// directions matter: seen ==> exists gives a witness when seen is used, and exists ==> seen says a
// false flag means "none so far". `seen = seen || b` keeps it at i + 1 (the witness is j = i).
fn r5_any_vip(v: &Vec<Guest>) -> (seen: bool)
    ensures
        seen <==> exists|j: int| 0 <= j < v.len() && is_vip(v[j]),
{
    let mut seen = false;
    for i in 0..v.len()
        invariant
            seen <==> exists|j: int| 0 <= j < i && is_vip(v[j]),  // ◀ R5
    {
        let b = v[i].tag & VIP != 0;
        // ? assert(b == is_vip(v[i as int]));
        seen = seen || b;
    }
    seen
}

// R6 · an order rule over pairs, `forall|j1, j2| j1 < j2 < i && P(s[j1]) ==> P(s[j2])`, changes
// the GOAL LIST when it grows from i to i + 1: the only new pairs are (j1, i). One fact covers
// them all: "if some entry before i has P, then s[i] has P". That is what a flag (R5) checks.
proof fn r6_pairs(s: Seq<bool>, i: int)
    requires
        0 <= i < s.len(),
        forall|j1: int, j2: int| 0 <= j1 < j2 < i && s[j1] ==> s[j2],
        (exists|j: int| 0 <= j < i && s[j]) ==> s[i],  // ◀ R6
    ensures
        forall|j1: int, j2: int| 0 <= j1 < j2 < i + 1 && s[j1] ==> s[j2],
{
}

// R7 · a bounded search with `-> (r: Option<usize>)`, `Some(k) ==> ok(k)` and
// `None ==> forall|k| !ok(k)`, where ok(k) says "the k-th entry is the first zero" (k counts from
// 1, at most N). The invariant "no zero before i" proves both: ok(k) for k <= i would need a zero
// before i, and after N passes with no zero no k <= N is left. None is right only then.
pub open spec fn first_zero(v: Seq<u32>, k: nat) -> bool {
    &&& 1 <= k <= 8
    &&& forall|j: int| 0 <= j < k - 1 ==> v[j] != 0
    &&& v[k - 1] == 0
}

fn r7_find(v: &Vec<u32>) -> (r: Option<usize>)
    requires
        v.len() == 8,
    ensures
        r matches Some(k) ==> first_zero(v@, k as nat),
        r is None ==> forall|k: nat| !first_zero(v@, k),
{
    for i in 0..8
        invariant
            v.len() == 8,
            forall|j: int| 0 <= j < i ==> v[j] != 0,  // ◀ R7
    {
        if v[i] == 0 {
            return Some(i + 1);
        }
    }
    // ? return Some(8);
    None
}

// ==== Part W ==================================================================================

// W1 · R1 + R3 + R4: do the coats of the first n holders all fit? Follow the parcel (R1), test
//   each coat without overflow (R3), and name the holder right after the read (R4), so the early
//   `return false` finds its witness and the invariant "all fit so far" is kept.
fn w1_coats(t: &Vec<Guest>, s: u32, n: u32) -> (ok: bool)
    requires
        s < SEATS,
        t.len() == SEATS,
        forall|x: int| 0 <= x < SEATS ==> t[x].to < SEATS,
    ensures
        ok <==> all_fit(t@, s, n as nat),
{
    let mut cur = s;
    for i in 0..n
        invariant
            t.len() == SEATS,
            forall|x: int| 0 <= x < SEATS ==> t[x].to < SEATS,
            cur < SEATS,
            cur == pos(t@, s, i as nat),  // ◀ W1
            all_fit(t@, s, i as nat),  // ◀ W1
    {
        let g = &t[cur as usize];
        assert(*g == holder(t@, s, i as nat));  // ◀ W1
        if g.peg > PEGS || g.peg + g.width as u32 > PEGS {
            return false;
        }
        cur = g.to;
    }
    true
}

// W2 · R2 + R5 + R6: do the VIPs sit last (no non-VIP after a VIP)? A flag seen records a VIP so
//   far (R5); the pair rule holds for the first i (R6); a non-VIP while seen is set ends the scan.
//   The VIP test is written as is_vip writes it (R2).
fn w2_vips_last(v: &Vec<Guest>) -> (ok: bool)
    ensures
        ok <==> forall|j1: int, j2: int|
            0 <= j1 < j2 < v.len() && is_vip(v[j1]) ==> is_vip(v[j2]),
{
    let mut seen = false;
    for i in 0..v.len()
        invariant
            forall|j1: int, j2: int| 0 <= j1 < j2 < i && is_vip(v[j1]) ==> is_vip(v[j2]),  // ◀ W2
            seen <==> exists|j: int| 0 <= j < i && is_vip(v[j]),  // ◀ W2
    {
        let b = v[i].tag & VIP != 0;
        if seen && !b {
            return false;
        }
        seen = seen || b;
    }
    true
}

} // verus!
