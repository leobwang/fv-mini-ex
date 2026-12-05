/* Guide for H085 (Slotted page delete and compaction).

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
  - From a terminal: `tools/check-file verus/hard/13_storage_engines/H085_slotted_page_delete_and_compact/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus H085` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a coat rack of one-byte
tickets, no slotted page).
Assumed: Verus basics (fn, requires/ensures, for loops with invariants, u8/usize, Vec and v@,
v.set, spec fn, proof fn, forall, assert forall … implies … by), `&mut` parameters with
old(v) / final(v), and M158's frame clauses.
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A coat rack r is a byte sequence. taken(r, m) counts the nonzero bytes among r[0 .. m): like
// most recursive spec fns on a prefix, it peels off the LAST position, m - 1.
spec fn taken(r: Seq<u8>, m: int) -> int
    decreases m,
{
    if m <= 0 {
        0
    } else {
        taken(r, m - 1) + if r[m - 1] != 0 { 1int } else { 0int }
    }
}

// A rack of 17 bytes with hooks: r[0] = how many hooks are in use (at most 16), and hook k
// (k < r[0]) holds the ticket tag(r, k) = r[1 + k]; ticket 0 means the hook is free.
// neat(r): every hook in use that holds a ticket holds one numbered 10 or more.
spec fn tag(r: Seq<u8>, h: int) -> int {
    r[1 + h] as int
}

spec fn neat(r: Seq<u8>) -> bool {
    &&& r.len() == 17
    &&& r[0] <= 16
    &&& forall|k: int| 0 <= k < r[0] && #[trigger] tag(r, k) != 0 ==> tag(r, k) >= 10
}

// ==== Part R ==================================================================================

// R1 · a recursive call inside a `proof fn` (with `decreases`) changes the CONTEXT: it is the
// induction hypothesis. Here: taken(r, k) <= taken(r, n - 1). The verifier unfolds taken(r, n)
// one level by itself when n > 0 (the probe), and the two facts give the ensures at n.
proof fn r1_taken_le(r: Seq<u8>, k: int, n: int)
    requires
        0 <= k <= n,
    ensures
        taken(r, k) <= taken(r, n),
    decreases n,
{
    if k < n {
        // ? assert(taken(r, n) == taken(r, n - 1) + if r[n - 1] != 0 { 1int } else { 0int });
        r1_taken_le(r, k, n - 1);  // ◀ R1
    }
}

// R2 · the same induction over TWO sequences, with a `forall` in the requires: at most as many
// nonzero bytes in s as in r when every nonzero byte of s is nonzero in r too. The recursive
// call's requires (the forall up to n - 1) follows from the caller's with no step.
proof fn r2_fewer(r: Seq<u8>, s: Seq<u8>, n: int)
    requires
        0 <= n,
        forall|j: int| 0 <= j < n && #[trigger] s[j] != 0 ==> r[j] != 0,
    ensures
        taken(s, n) <= taken(r, n),
    decreases n,
{
    if n > 0 {
        r2_fewer(r, s, n - 1);  // ◀ R2
    }
}

// R3 · a `forall` whose trigger sits in its GUARD (`#[trigger] tag(r, k) != 0 ==> …`) is used
// at a term tag(s0, k) only once a line mentions that term. Asserting the guard at the OLD rack,
// `assert(tag(s0, k) != 0);`, is enough: the old forall fires at k and gives tag(s0, k) >= 10.
// Here s keeps s0's count and every byte, except that some bytes became 0 (stated byte by byte,
// like a frame clause, so no line mentions tag(s0, k) until the step does).
proof fn r3_freed_keeps_neat(s0: Seq<u8>, s: Seq<u8>)
    requires
        neat(s0),
        s.len() == 17,
        s[0] == s0[0],
        forall|k: int| 1 <= k < 17 ==> s[k] == s0[k] || s[k] == 0,
    ensures
        neat(s),
{
    // ? assert(neat(s));
    assert forall|k: int| 0 <= k < s[0] && #[trigger] tag(s, k) != 0 implies tag(s, k) >= 10 by {
        assert(tag(s0, k) != 0);  // ◀ R3
    }
}

// R4 · `assert(s =~= t);` changes the CONTEXT where a sequence `==` sits inside a spec fn body:
// there the verifier does NOT compare element by element (in an ensures or assert written
// directly it does). same(…) below hides one, so the write outside [a, a + n) needs the step.
spec fn same(s: Seq<u8>, t: Seq<u8>, a: int, n: int) -> bool {
    s.subrange(a, a + n) == t.subrange(a, a + n)
}

fn r4_write_outside(v: &mut Vec<u8>, a: usize, n: usize)
    requires
        1 <= a,
        a + n <= old(v).len(),
    ensures
        same(final(v)@, old(v)@, a as int, n as int),
{
    v.set(0, 7);
    // ? assert(same(v@, old(v)@, a as int, n as int));
    assert(v@.subrange(a as int, a + n) =~= old(v)@.subrange(a as int, a + n));  // ◀ R4
}

// R5 · `v.clone()` and a ghost snapshot change the CONTEXT. After `let mut w = r.clone();` the
// verifier knows w@ == r@ (the probe). `let ghost w0 = w@;` names w's value at that line, so a
// lemma about "before" and "after" can be called once w has changed: a local Vec has no old().
fn r5_free_first(r: &Vec<u8>) -> (w: Vec<u8>)
    requires
        neat(r@),
    ensures
        neat(w@),
{
    let mut w = r.clone();
    // ? assert(w@ == r@);
    let ghost w0 = w@;
    w.set(1, 0);
    proof { r3_freed_keeps_neat(w0, w@); }  // ◀ R5
    w
}

// R6 · a loop invariant packed into ONE spec fn, and the loop body as its own fn whose requires
// is the invariant at i and whose ensures is the invariant at i + 1, change the GOAL LIST: the
// loop only checks `inv(i)` on entry and the call; the body's proof is a separate, smaller query.
spec fn count_inv(r: Seq<u8>, i: int, c: int) -> bool {
    &&& 0 <= c <= i
    &&& c == taken(r, i)
}

fn r6_bump(r: &Vec<u8>, i: usize, c: usize) -> (c2: usize)
    requires
        count_inv(r@, i as int, c as int),
        i < r.len(),
    ensures
        count_inv(r@, i + 1, c2 as int),
{
    if r[i] != 0 {
        c + 1
    } else {
        c
    }
}

fn r6_count(r: &Vec<u8>) -> (c: usize)
    ensures
        c == taken(r@, r.len() as int),
{
    let mut c: usize = 0;
    for i in 0..r.len()
        invariant
            count_inv(r@, i as int, c as int),  // ◀ R6
    {
        c = r6_bump(r, i, c);
    }
    c
}

// R7 · a `forall` over PAIRS of indices, `forall|j: int, k: int| …`, needs a trigger that
// mentions both j and k. Here the guard holds two terms, tag(r, j) and tag(r, k); marking both
// makes them one trigger of two terms (marking only one is an error before verification:
// "trigger does not cover variable k"). distinct(r): two hooks in use that hold tickets hold
// different ones. To prove it, an `assert forall` over the same pair, and in the block fire the
// pair fact you have at (j, k): up(r, j, k) is the trigger of the requires' forall.
spec fn distinct(r: Seq<u8>) -> bool {
    forall|j: int, k: int| 0 <= j < k < r[0] && #[trigger] tag(r, j) != 0
        && #[trigger] tag(r, k) != 0 ==> tag(r, j) != tag(r, k)
}

spec fn up(r: Seq<u8>, j: int, k: int) -> bool {
    tag(r, j) < tag(r, k)
}

proof fn r7_distinct(r: Seq<u8>)
    requires
        r.len() == 17,
        r[0] <= 16,
        forall|j: int, k: int| 0 <= j < k < r[0] ==> #[trigger] up(r, j, k),
    ensures
        distinct(r),
{
    // ? assert(distinct(r));
    assert forall|j: int, k: int| 0 <= j < k < r[0] && #[trigger] tag(r, j) != 0
        && #[trigger] tag(r, k) != 0 implies tag(r, j) != tag(r, k) by {
        assert(up(r, j, k));  // ◀ R7
    }
}

// ==== Part W ==================================================================================

// W1 · R3 + R4 in a frame lemma: a predicate that is a forall over per-index facts survives a
// change to bytes it does not read. kept(t, s, j): hook j of rack t holds s's ticket, and t's
// two-byte label for hook j, t[20 + 2j .. 22 + 2j), equals s's. all_kept(t, s, n): hooks 0 .. n-1.
//   in the block: fire the OLD fact at j (R3's move, with the predicate as the trigger), then one
//   `=~=` for the label, which sits inside a spec fn (R4).
spec fn kept(t: Seq<u8>, s: Seq<u8>, j: int) -> bool {
    &&& tag(t, j) == tag(s, j)
    &&& t.subrange(20 + 2 * j, 22 + 2 * j) == s.subrange(20 + 2 * j, 22 + 2 * j)
}

spec fn all_kept(t: Seq<u8>, s: Seq<u8>, n: int) -> bool {
    forall|j: int| 0 <= j < n ==> #[trigger] kept(t, s, j)
}

proof fn w1_frame(s: Seq<u8>, t0: Seq<u8>, t: Seq<u8>, n: int)
    requires
        t0.len() == 64,
        t.len() == 64,
        0 <= n <= 16,
        all_kept(t0, s, n),
        forall|k: int| (1 <= k < 1 + n || 20 <= k < 20 + 2 * n) ==> t[k] == t0[k],
    ensures
        all_kept(t, s, n),
{
    assert forall|j: int| 0 <= j < n implies #[trigger] kept(t, s, j) by {
        assert(kept(t0, s, j));  // ◀ W1
        assert(t.subrange(20 + 2 * j, 22 + 2 * j) =~= t0.subrange(20 + 2 * j, 22 + 2 * j));  // ◀ W1
    }
}

// W2 · R1 + R6: hand out cloakroom numbers from the top. A cursor cur starts at cap and goes
//   down by one at each taken position, so cur == cap - taken(r, i) (walk_inv). The body fn
//   calls R1's lemma at i + 1: with taken(r, r.len()) <= cap it gives the room for `cur - 1`,
//   and mentioning taken(r@, i + 1) unfolds it one level.
spec fn walk_inv(r: Seq<u8>, cap: int, i: int, cur: int) -> bool {
    &&& taken(r, r.len() as int) <= cap
    &&& cur == cap - taken(r, i)
}

fn w2_step(r: &Vec<u8>, cap: usize, i: usize, cur: usize) -> (nc: usize)
    requires
        walk_inv(r@, cap as int, i as int, cur as int),
        i < r.len(),
    ensures
        walk_inv(r@, cap as int, i + 1, nc as int),
{
    proof { r1_taken_le(r@, i + 1, r.len() as int); }  // ◀ W2
    if r[i] != 0 {
        cur - 1
    } else {
        cur
    }
}

fn w2_walk(r: &Vec<u8>, cap: usize) -> (cur: usize)
    requires
        taken(r@, r.len() as int) <= cap,
    ensures
        cur == cap - taken(r@, r.len() as int),
{
    let mut cur = cap;
    for i in 0..r.len()
        invariant
            walk_inv(r@, cap as int, i as int, cur as int),  // ◀ W2
    {
        cur = w2_step(r, cap, i, cur);
    }
    cur
}

} // verus!
