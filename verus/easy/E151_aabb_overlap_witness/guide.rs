/* Guide for E151 (AABB overlap needs a witness).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment. Verus checks saved files: keep the
  "Watch Verus" task running (or press Cmd+Shift+B) and errors show in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/) and save:
    the error that the step fixes appears. cheatsheet.md lists, for every step, the error you
    should see.
  - A line starting `// ? ` is a probe: uncomment it and save. A probe `assert(F);` asks "do you know
    F here?" (it verifies: yes; it fails: not yet).
  - When a postcondition or assertion fails, the ✔/✘ tree under the error (--expand-errors)
    shows which part the verifier could not prove.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file verus/easy/E151_aabb_overlap_witness/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus E151` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: the entries combined, on objects that are not the exercise's (opening hours, not boxes).
Assumed: Verus basics (fn, requires/ensures, let, if, bool, i32, spec fn, proof fn, assert).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// seat(rows, cols, i, j): a hall with rows 1 .. rows and columns 1 .. cols has a seat (i, j).
pub open spec fn seat(rows: int, cols: int, i: int, j: int) -> bool {
    1 <= i <= rows && 1 <= j <= cols
}

// is_open(from, close, t): a shop open from time `from` to time `close`, both included, is open
// at time t.
pub open spec fn is_open(from: i32, close: i32, t: int) -> bool {
    from <= t <= close
}

// ==== Part R ==================================================================================

// R1 · a witness for a GOAL `exists|i: int, j: int| P(i, j)` changes the CONTEXT. The verifier
// never invents values for i and j: it tries only values for which a term P(_, _) already appears
// in the proof. `assert(P(c, d));` proves P at the concrete pair (c, d) and puts that term in;
// then the exists follows with i = c, j = d. One assert names both values.
proof fn r1_witness(rows: int, cols: int)
    requires
        1 <= rows,
        1 <= cols,
    ensures
        exists|i: int, j: int| seat(rows, cols, i, j),
{
    // ? assert(exists|i: int, j: int| seat(rows, cols, i, j));
    assert(seat(rows, cols, 1, 1));  // ◀ R1
}

// R2 · `ensures r <==> E` changes the GOAL LIST: it is two goals, r ==> E and E ==> r. When E is an
// `exists`, only one of them needs help. In E ==> r the exists is known, so the verifier has a t to
// work with. In r ==> E the exists is the goal, and needs a witness (R1). The witness is right only
// when r holds, so its assert goes inside `if r { … }`, where r is known.
fn r2_iff(from: i32, close: i32) -> (r: bool)
    ensures
        r <==> exists|t: int| is_open(from, close, t),
{
    let r = from <= close;
    // ? assert((exists|t: int| is_open(from, close, t)) ==> r);
    // ? assert(r ==> exists|t: int| is_open(from, close, t));
    // ? assert(is_open(from, close, from as int));
    if r {
        assert(is_open(from, close, from as int));  // ◀ R2
    }
    r
}

// R3 · `proof { … }` inside a fn holds ghost code: it is not compiled, and it may use int. `let` and
// the expression `if c { e1 } else { e2 }` work there as usual, and change the CONTEXT: afterwards
// m == e1 is known if c holds, and m == e2 if not. With c comparing the two values, m is the larger
// one. Spec fns that take int need the cast `p as int` of an i32 p.
fn r3_larger(p: i32, q: i32) {
    proof {
        let m =
            if q > p { q as int } else  // ◀ R3
            { p as int };
        // ? assert(m == p || m == q);
        // ? assert(m == q);
        assert(p <= m && q <= m);
    }
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 + R3: a meeting. One person is free from time p, another from time q, and the
// building closes at `close`. r says whether some time t suits both. The first time that suits
// both is the later of the two starts: compute it in a proof block (R3) where r is known (R2),
// then assert that it suits both (R1).
fn w1_meeting(p: i32, q: i32, close: i32) -> (r: bool)
    ensures
        r <==> exists|t: int| is_open(p, close, t) && is_open(q, close, t),
{
    let r = p <= close && q <= close;
    if r {
        proof {
            // ? assert(is_open(q, close, p as int));
            let t =
                if q > p { q as int } else  // ◀ W1
                { p as int };
            // ? assert(p <= t <= close && q <= t <= close);
            // ? assert(exists|t: int| is_open(p, close, t) && is_open(q, close, t));
            assert(is_open(p, close, t) && is_open(q, close, t));  // ◀ W1
        }
    }
    r
}

} // verus!
