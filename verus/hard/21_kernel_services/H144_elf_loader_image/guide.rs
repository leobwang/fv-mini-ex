/* Guide for H144 (ELF loader: copy segments and zero bss).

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
  - From a terminal: `tools/check-file verus/hard/21_kernel_services/H144_elf_loader_image/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus H144` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a row of 100 parking bays and
a list of bay reservations stand in for the image and the segments; no file, no bss).
Assumed: Verus basics (fn, requires/ensures, loops with invariants, u32/u64, Vec and v@, spec fn,
proof fn), for loops and loop isolation, `=~=` on a prefix (M037), `&mut` parameters with old()
and final(), proof { } blocks, assert forall.
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A car park has BAYS = 100 bays, numbered 0 .. 99. A reservation r books the bays
// [r.start, r.start + r.len) for the car with number plate r.plate (plates are nonzero; 0 means
// "free"). A list rs of reservations is applied in order, so a later one wins: owner(rs, b) is
// the plate of the LAST reservation in rs that covers bay b, and 0 when none does. Like most
// recursive spec fns on sequences it peels off the last element.
pub const BAYS: u32 = 100;

#[derive(Clone, Copy)]
pub struct Res {
    pub start: u32,
    pub len: u32,
    pub plate: u32,
}

pub open spec fn covers(r: Res, b: int) -> bool {
    r.start <= b < r.start + r.len
}

pub open spec fn owner(rs: Seq<Res>, b: int) -> u32
    decreases rs.len(),
{
    if rs.len() == 0 {
        0
    } else if covers(rs.last(), b) {
        rs.last().plate
    } else {
        owner(rs.drop_last(), b)
    }
}

// in_order(rs): every reservation ends before any later one starts.
pub open spec fn in_order(rs: Seq<Res>) -> bool {
    forall|i: int, j: int| #![trigger rs[i], rs[j]]
        0 <= i < j < rs.len() ==> rs[i].start + rs[i].len <= rs[j].start
}

// ==== Part R ==================================================================================

// R1 · `vec![x; n]` and `w.set(i, y)` change the CONTEXT: vec![x; n] has length n and every
// entry x; after set, entry i is y and every other entry (and the length) is unchanged.
fn r1_vec_set() -> (w: Vec<u32>)
    ensures
        w.len() == 10,
        w[3] == 7,
        w[5] == 0,
{
    let mut w: Vec<u32> = vec![0u32; 10];
    w.set(3, 7);  // ◀ R1
    // ? assert(w[5] == 0);
    w
}

// R2 · loop isolation applies to an exec `lo + j` and to the index a `set` needs: inside the loop
// the `requires` `lo + n <= BAYS` is not known, so `lo + j` may overflow and `(lo + j) as usize`
// may be past the end. Restating the bound in the invariant gives both: j < n, so
// lo + j < lo + n <= BAYS == v.len().
fn r2_restate(v: &mut Vec<u32>, lo: u32, n: u32)
    requires
        old(v).len() == BAYS,
        lo + n <= BAYS,
{
    for j in 0..n
        invariant
            lo + n <= BAYS,  // ◀ R2
            v.len() == BAYS,
    {
        v.set((lo + j) as usize, 1);
    }
}

// R3 · `old(v)` in a loop invariant changes the GOAL LIST: `old(v)` is v at the start of the
// FUNCTION, so a two-zone invariant "the part done so far holds the new value, everything else
// is still old(v)" carries the untouched entries to an `ensures` about final(v). The length
// needs its own clause: the loop changes v, so only the invariant describes it.
fn r3_frame(v: &mut Vec<u32>, lo: u32, n: u32, x: u32)
    requires
        old(v).len() == BAYS,
        lo + n <= BAYS,
    ensures
        final(v).len() == BAYS,
        forall|b: int| 0 <= b < BAYS ==> #[trigger] final(v)[b] == if lo <= b < lo + n {
            x
        } else {
            old(v)[b]
        },
{
    for j in 0..n
        invariant
            lo + n <= BAYS,
            v.len() == BAYS,  // ◀ R3
            forall|b: int| 0 <= b < BAYS ==> #[trigger] v[b] == if lo <= b < lo + j { x } else { old(v)[b] },  // ◀ R3
    {
        v.set((lo + j) as usize, x);
    }
}

// R4 · `assert(s.subrange(0, i + 1).drop_last() =~= s.subrange(0, i));` changes the CONTEXT: it
// is what unfolding owner on a prefix one longer needs (M037's step, here over a Seq of
// structs). Afterwards owner(s.subrange(0, i + 1), b) is known by its last reservation, s[i].
proof fn r4_unfold(s: Seq<Res>, i: int, b: int)
    requires
        0 <= i < s.len(),
    ensures
        owner(s.subrange(0, i + 1), b) == if covers(s[i], b) { s[i].plate } else { owner(s.subrange(0, i), b) },
{
    assert(s.subrange(0, i + 1).drop_last() =~= s.subrange(0, i));  // ◀ R4
}

// R5 · a recursive proof fn (`decreases m`, a call on m - 1) is induction, and it changes the
// CONTEXT: the call's ensures at m - 1 is the induction hypothesis. The induction runs over a
// prefix LENGTH m, a parameter of its own, and the requires quantifies over that prefix, so the
// call at m - 1 gets its requires for free. Here: if no reservation among the first m has a
// plate above cap, owner of that prefix is at most cap, at every bay.
proof fn r5_induct(s: Seq<Res>, m: int, b: int, cap: u32)
    requires
        0 <= m <= s.len(),
        forall|k: int| 0 <= k < m ==> (#[trigger] s[k]).plate <= cap,
    ensures
        owner(s.subrange(0, m), b) <= cap,
    decreases m,
{
    if m > 0 {
        assert(s.subrange(0, m).drop_last() =~= s.subrange(0, m - 1));  // ◀ R5
        r5_induct(s, m - 1, b, cap);  // ◀ R5
    }
}

// R6 · a pairwise fact `forall|i, j| #![trigger rs[i], rs[j]] …` in the CONTEXT fires by itself
// once both rs[k] and rs[j] are mentioned. So "reservation j covers b, k < j" gives "k does not
// cover b" with no step: covers(rs[k], b) would put b below rs[k].start + rs[k].len <=
// rs[j].start. Probes only: nothing to toggle.
proof fn r6_pairs(rs: Seq<Res>, k: int, j: int, b: int)
    requires
        in_order(rs),
        0 <= j < rs.len(),
        covers(rs[j], b),
{
    // ? assert(0 <= k < j ==> !covers(rs[k], b));
    // ? assert(0 <= k < rs.len() ==> !covers(rs[k], b));
}

// R7 · `assert forall|b| R(b) implies Q(b) by { lemma(b); }` changes the CONTEXT: a lemma about
// ONE bay becomes a fact about every bay. Inside the block b is arbitrary with R(b) known; the
// lemma call proves Q(b) there.
proof fn r7_forall(s: Seq<Res>, cap: u32)
    requires
        forall|k: int| 0 <= k < s.len() ==> (#[trigger] s[k]).plate <= cap,
    ensures
        forall|b: int| 0 <= b < BAYS ==> #[trigger] owner(s.subrange(0, s.len() as int), b) <= cap,
{
    assert forall|b: int| 0 <= b < BAYS implies #[trigger] owner(s.subrange(0, s.len() as int), b) <= cap by {
        r5_induct(s, s.len() as int, b, cap);  // ◀ R7
    }
}

// ==== Part W ==================================================================================

// W1 · R2 + R3: copy n plates from a waiting list q (at most BAYS long, starting at q[from]) into
// the bays [lo, lo + n), leaving every other bay as it was. The restated bounds make both
// `lo + j` and `from + j` safe and both indices legal (R2); the two-zone invariant is the frame
// (R3). `from + n <= q.len() <= BAYS` is needed whole: q.len() alone is only below usize's
// range, which does not keep a u32 `from + j` from overflowing.
fn w1_copy(v: &mut Vec<u32>, q: &Vec<u32>, lo: u32, from: u32, n: u32)
    requires
        old(v).len() == BAYS,
        lo + n <= BAYS,
        from + n <= q.len() <= BAYS,
    ensures
        final(v).len() == BAYS,
        forall|b: int| 0 <= b < BAYS ==> #[trigger] final(v)[b] == if lo <= b < lo + n {
            q[from + (b - lo)]
        } else {
            old(v)[b]
        },
{
    for j in 0..n
        invariant
            lo + n <= BAYS,
            from + n <= q.len() <= BAYS,  // ◀ W1
            v.len() == BAYS,
            forall|b: int| 0 <= b < BAYS ==> #[trigger] v[b] == if lo <= b < lo + j {
                q[from + (b - lo)]
            } else {
                old(v)[b]
            },
    {
        v.set((lo + j) as usize, q[(from + j) as usize]);
    }
}

// W2 · R4 + R7: one more reservation applied. If v holds owner of the first i reservations at
// every bay, and w is v with reservation i's bays set to its plate, then w holds owner of the
// first i + 1. The proof is one assert forall (R7) whose body unfolds owner at bay b (R4).
proof fn w2_one_more(rs: Seq<Res>, i: int, v: Seq<u32>, w: Seq<u32>)
    requires
        0 <= i < rs.len(),
        forall|b: int| 0 <= b < BAYS ==> #[trigger] v[b] == owner(rs.subrange(0, i), b),
        forall|b: int| 0 <= b < BAYS ==> #[trigger] w[b] == if covers(rs[i], b) { rs[i].plate } else { v[b] },
    ensures
        forall|b: int| 0 <= b < BAYS ==> #[trigger] w[b] == owner(rs.subrange(0, i + 1), b),
{
    assert forall|b: int| 0 <= b < BAYS implies #[trigger] w[b] == owner(rs.subrange(0, i + 1), b) by {
        r4_unfold(rs, i, b);  // ◀ W2
    }
}

} // verus!
